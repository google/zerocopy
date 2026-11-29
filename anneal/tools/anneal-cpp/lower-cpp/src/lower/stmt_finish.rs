// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Switch/return statement lowering, CFG finalization, and block pruning.

use super::{
    cxx_analysis::collect_case_labels,
    policy::{expect_same, int_fits},
    *,
};
use crate::{
    error::{malformed, unsupported, Result},
    ir::{BinOp, Block, Body, Expr, Place, Signature, Stmt, Terminator, Ty},
    raw::{RawExpr, RawStmt},
};

impl<'s, 'a> FnLower<'s, 'a> {
    pub(super) fn switch_stmt(&mut self, cond: &RawExpr, body: &RawStmt) -> Result<()> {
        self.begin_full_expr(cond)?;
        let cty = self.ty(&cond.ty)?;
        let (w, sg, ch) = match cty.int_parts() {
            Some(p) => p,
            None => return malformed("switch on a non-integer"),
        };
        self.in_cond = true;
        let v = self.rvalue(cond);
        self.in_cond = false;
        let v = v?;
        self.no_cond_temps()?;
        let t = self.materialize(cty.clone(), v);
        let mut labels = Vec::new();
        collect_case_labels(body, &mut labels);
        let blocks: Vec<usize> = labels.iter().map(|_| self.new_block()).collect();
        let exit = self.new_block();
        let mut default = None;
        for (i, lab) in labels.iter().enumerate() {
            match lab {
                None => {
                    if default.replace(blocks[i]).is_some() {
                        return malformed("switch with two default labels");
                    }
                }
                Some(val) => {
                    if !int_fits(*val, w, sg) {
                        return malformed(format!("case value {val} does not fit {cty:?}"));
                    }
                    let test = Expr::Binary(
                        BinOp::Eq,
                        Ty::Bool,
                        Box::new(Expr::ReadPlace(Place::local(t), cty.clone())),
                        Box::new(Expr::ConstInt(w, sg, ch, *val)),
                    );
                    let next = self.new_block();
                    self.terminate(Terminator::Branch(test, blocks[i], next))?;
                    self.cur = next;
                }
            }
        }
        self.jump(Terminator::Goto(default.unwrap_or(exit)))?;
        let depth = self.scopes.len();
        self.targets.push(Targets { brk: exit, cont: None, depth });
        self.switches.push(SwitchCtx { blocks, labels, next: 0, depth });
        self.scoped_stmt(body)?;
        let ctx = self.switches.pop().expect("pushed above");
        self.targets.pop();
        if ctx.next != ctx.labels.len() {
            return malformed("switch case labels visited out of order");
        }
        self.terminate(Terminator::Goto(exit))?;
        self.cur = exit;
        Ok(())
    }

    pub(super) fn return_stmt(&mut self, e: Option<&RawExpr>) -> Result<()> {
        if self.shared.cxx {
            // Return-slot normalization: initialize `_0` while every
            // local is still alive, destroy the full-expression's
            // temporaries, then end every open scope innermost first
            // (destructor, then storage), and only then return.
            if let Some(e) = e {
                self.begin_full_expr(e)?;
                let rt = self.ret_ty.clone();
                if rt == Ty::Void {
                    self.discard(e)?;
                } else if self.ret_is_ref {
                    let (p, pty) = self.place(e)?;
                    if rt.pointee() != Some(&pty) {
                        return malformed(format!("returned reference to {pty:?}"));
                    }
                    self.emit(Stmt::Assign(Place::local(0), rt.clone(), Expr::AddrOf(p, rt)));
                } else if matches!(rt, Ty::Record(_)) {
                    self.init_into(Place::local(0), &rt, e)?;
                } else {
                    let v = self.rvalue(e)?;
                    expect_same("return value", &self.ty(&e.ty)?, &rt)?;
                    self.emit(Stmt::Assign(Place::local(0), rt, v));
                }
                self.end_full_expr()?;
            }
            self.cleanup_scopes_from(0)?;
            self.epilogue()?;
            self.jump(Terminator::Ret)
        } else {
            if let Some(e) = e {
                self.begin_full_expr(e)?;
                if self.ret_ty == Ty::Void {
                    self.discard(e)?;
                } else {
                    let v = self.rvalue(e)?;
                    expect_same("return value", &self.ty(&e.ty)?, &self.ret_ty.clone())?;
                    let rt = self.ret_ty.clone();
                    self.emit(Stmt::Assign(Place::local(0), rt, v));
                }
                self.end_full_expr()?;
            }
            self.cleanup_scopes_from(0)?;
            self.jump(Terminator::Ret)
        }
    }

    pub(super) fn case_label(&mut self, value: Option<i128>, sub: &RawStmt) -> Result<()> {
        let depth = match self.switches.last() {
            Some(c) => c.depth,
            None => return malformed("case label outside a switch"),
        };
        // Jumping to the label would skip the `storageLive` of a local
        // declared earlier in the `switch` body.
        if self.scopes[depth..].iter().any(|s| !s.is_empty()) {
            return unsupported("`case` or `default` label after a declaration in its `switch`");
        }
        let ctx = self.switches.last_mut().expect("checked above");
        if ctx.next >= ctx.labels.len() || ctx.labels[ctx.next] != value {
            return malformed("switch case labels visited out of order");
        }
        let b = ctx.blocks[ctx.next];
        ctx.next += 1;
        self.terminate(Terminator::Goto(b))?;
        self.cur = b;
        self.stmt(sub)
    }

    pub(super) fn finish(mut self) -> Result<Body> {
        let fall_off =
            if self.ret_ty == Ty::Void { Terminator::Ret } else { Terminator::Unreachable };
        if self.blocks[self.cur].1.is_none() {
            self.blocks[self.cur].1 = Some(fall_off);
        }
        for l in self.labels.keys() {
            if !self.defined_labels.contains(l) {
                return malformed(format!("`goto {l}` without a matching label"));
            }
        }
        for g in std::mem::take(&mut self.pending_gotos) {
            let Some(at) = self.label_scopes.get(&g.label) else {
                return malformed(format!("`goto {}` without a matching label", g.label));
            };
            let common = g.scopes.iter().zip(at).take_while(|(s, l)| s.0 == l.0).count();
            // A jump into a block past one of its declarations, or across a
            // declaration in the innermost block it stays in, would skip a
            // `storageLive` or repeat one on a live local.
            if at[common..].iter().any(|(_, n)| *n > 0) {
                return unsupported(format!("`goto {}` into a block past a declaration", g.label));
            }
            if common == 0 || g.scopes[common - 1].1.len() != at[common - 1].1 {
                return unsupported(format!("`goto {}` across a declaration", g.label));
            }
            // Leaving a block ends the lifetimes of its live locals.
            let mut stmts = Vec::new();
            for (_, locals) in g.scopes[common..].iter().rev() {
                stmts.extend(locals.iter().rev().map(|l| Stmt::StorageDead(*l)));
            }
            self.blocks[g.block] = (stmts, Some(Terminator::Goto(self.labels[&g.label])));
        }
        let blocks: Vec<Block> = self
            .blocks
            .into_iter()
            .map(|(stmts, term)| Block { stmts, term: term.unwrap_or(Terminator::Unreachable) })
            .collect();
        let blocks = prune(blocks);
        let params = self.locals[1..=self.num_params].iter().map(|l| l.ty.clone()).collect();
        Ok(Body {
            identity: self.symbol,
            is_external: false,
            sig: Signature {
                params,
                ret: self.ret_ty,
                abi_cxx: self.abi_cxx,
                param_non_null: self.param_non_null,
            },
            locals: self.locals,
            blocks,
            entry_block: 0,
        })
    }
}

fn successors(t: &Terminator) -> Vec<usize> {
    match t {
        Terminator::Goto(b) => vec![*b],
        Terminator::Branch(_, a, b) => vec![*a, *b],
        Terminator::Call(_, _, _, n) => vec![*n],
        Terminator::Ret | Terminator::Unreachable => vec![],
    }
}

/// Drops blocks unreachable from `bb0`, renumbering the rest in their
/// original relative order.
pub(super) fn prune(blocks: Vec<Block>) -> Vec<Block> {
    let mut live = vec![false; blocks.len()];
    let mut work = vec![0usize];
    while let Some(b) = work.pop() {
        if live[b] {
            continue;
        }
        live[b] = true;
        work.extend(successors(&blocks[b].term));
    }
    let mut remap = vec![usize::MAX; blocks.len()];
    let mut n = 0;
    for (i, l) in live.iter().enumerate() {
        if *l {
            remap[i] = n;
            n += 1;
        }
    }
    let r = |b: usize| remap[b];
    blocks
        .into_iter()
        .enumerate()
        .filter(|(i, _)| live[*i])
        .map(|(_, b)| Block {
            stmts: b.stmts,
            term: match b.term {
                Terminator::Goto(t) => Terminator::Goto(r(t)),
                Terminator::Branch(c, t, f) => Terminator::Branch(c, r(t), r(f)),
                Terminator::Call(s, a, d, nx) => Terminator::Call(s, a, d, r(nx)),
                other => other,
            },
        })
        .collect()
}
