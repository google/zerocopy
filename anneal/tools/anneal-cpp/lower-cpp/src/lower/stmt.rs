// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Statement lowering on [`FnLower`].

use super::{policy::checked_dtor, *};
use crate::{
    error::{malformed, unsupported, Result},
    ir::{Expr, LocalDecl, Place, Stmt, Terminator, Ty},
    raw::RawStmt,
};

impl<'s, 'a> FnLower<'s, 'a> {
    pub(super) fn stmt(&mut self, s: &RawStmt) -> Result<()> {
        match s {
            RawStmt::Compound(v) => {
                // Leaving a block ends the lifetimes of its locals (C11
                // 6.2.4p6), so a block re-entered on every loop iteration
                // reuses rather than accumulates their storage.
                self.push_scope();
                for s in v {
                    self.stmt(s)?;
                }
                let scope = self.pop_scope();
                self.cleanup(scope)
            }
            RawStmt::DeclGroup(v) => {
                for s in v {
                    self.stmt(s)?;
                }
                Ok(())
            }
            RawStmt::Decl { var_id, is_static_const: true, .. } => {
                // Hoisted to the start of the body by `hoist_static_const`.
                if self.var_map.contains_key(var_id) {
                    Ok(())
                } else {
                    malformed(format!("static local #{var_id} was not hoisted"))
                }
            }
            RawStmt::Decl { var_id, name, ty, init, is_ref, dtor_symbol, is_nrvo, .. }
                if self.shared.cxx =>
            {
                let lt = self.ty(ty)?;
                if lt == Ty::Void {
                    return malformed(format!("local `{name}` of void type"));
                }
                let ty_dtor = if *is_ref { None } else { self.ty_dtor(&lt)? };
                let dtor = match dtor_symbol {
                    Some(d) => Some(checked_dtor(d)?),
                    None => ty_dtor,
                };
                if *is_nrvo && dtor.is_some() {
                    return unsupported(format!(
                        "named-return-value local `{name}` with a non-trivial destructor"
                    ));
                }
                self.locals.push(LocalDecl {
                    ty: lt.clone(),
                    is_param: false,
                    debug_name: name.clone(),
                });
                let l = self.locals.len() - 1;
                if self.var_map.insert(*var_id, l).is_some() {
                    return malformed(format!("local #{var_id} declared twice"));
                }
                self.emit(Stmt::StorageLive(l));
                match init {
                    Some(init) => {
                        self.begin_full_expr(init)?;
                        if *is_ref {
                            let (p, pty) = self.place(init)?;
                            if lt.pointee() != Some(&pty) {
                                return malformed(format!("reference `{name}` bound to {pty:?}"));
                            }
                            self.emit(Stmt::Assign(
                                Place::local(l),
                                lt.clone(),
                                Expr::AddrOf(p, lt),
                            ));
                        } else {
                            self.init_into(Place::local(l), &lt, init)?;
                        }
                        self.end_full_expr()?;
                    }
                    None if *is_ref => {
                        return malformed(format!("reference `{name}` without initializer"))
                    }
                    None => {}
                }
                // The object's lifetime (and destructor obligation) starts
                // once it is initialized.
                self.register(l, dtor);
                Ok(())
            }
            RawStmt::Decl { var_id, name, ty, init, .. } => {
                let lt = self.ty(ty)?;
                if lt == Ty::Void {
                    return malformed(format!("local `{name}` of void type"));
                }
                if self.escaped.contains(var_id) && !self.top_level_vars.contains(var_id) {
                    return unsupported(format!(
                        "address-taken local `{name}` declared in a nested scope"
                    ));
                }
                self.locals.push(LocalDecl {
                    ty: lt.clone(),
                    is_param: false,
                    debug_name: name.clone(),
                });
                let l = self.locals.len() - 1;
                if self.var_map.insert(*var_id, l).is_some() {
                    return malformed(format!("local #{var_id} declared twice"));
                }
                self.emit(Stmt::StorageLive(l));
                if let Some(init) = init {
                    self.begin_full_expr(init)?;
                    self.init_into(Place::local(l), &lt, init)?;
                    self.end_full_expr()?;
                }
                self.register(l, None);
                Ok(())
            }
            RawStmt::Expr(e) => {
                self.begin_full_expr(e)?;
                self.discard(e)?;
                self.end_full_expr()
            }
            RawStmt::If { cond, then_branch, else_branch } => {
                let tb = self.new_block();
                let join = self.new_block();
                let fb = if else_branch.is_some() { self.new_block() } else { join };
                self.lower_cond_branch(cond, tb, fb)?;
                self.cur = tb;
                self.scoped_stmt(then_branch)?;
                self.terminate(Terminator::Goto(join))?;
                if let Some(e) = else_branch {
                    self.cur = fb;
                    self.scoped_stmt(e)?;
                    self.terminate(Terminator::Goto(join))?;
                }
                self.cur = join;
                Ok(())
            }
            RawStmt::While { cond, body } => {
                let (header, body_bb, exit) =
                    (self.new_block(), self.new_block(), self.new_block());
                self.terminate(Terminator::Goto(header))?;
                self.cur = header;
                self.lower_cond_branch(cond, body_bb, exit)?;
                self.cur = body_bb;
                let depth = self.scopes.len();
                self.targets.push(Targets { brk: exit, cont: Some(header), depth });
                self.scoped_stmt(body)?;
                self.targets.pop();
                self.terminate(Terminator::Goto(header))?;
                self.cur = exit;
                Ok(())
            }
            RawStmt::DoWhile { body, cond } => {
                let (body_bb, cond_bb, exit) =
                    (self.new_block(), self.new_block(), self.new_block());
                self.terminate(Terminator::Goto(body_bb))?;
                self.cur = body_bb;
                let depth = self.scopes.len();
                self.targets.push(Targets { brk: exit, cont: Some(cond_bb), depth });
                self.scoped_stmt(body)?;
                self.targets.pop();
                self.terminate(Terminator::Goto(cond_bb))?;
                self.cur = cond_bb;
                self.lower_cond_branch(cond, body_bb, exit)?;
                self.cur = exit;
                Ok(())
            }
            RawStmt::For { init, cond, inc, body } => {
                // The init-statement's variables live until the loop ends.
                self.push_scope();
                if let Some(i) = init {
                    self.stmt(i)?;
                }
                let (header, body_bb, inc_bb, exit) =
                    (self.new_block(), self.new_block(), self.new_block(), self.new_block());
                self.terminate(Terminator::Goto(header))?;
                self.cur = header;
                match cond {
                    Some(c) => self.lower_cond_branch(c, body_bb, exit)?,
                    None => self.terminate(Terminator::Goto(body_bb))?,
                }
                self.cur = body_bb;
                let depth = self.scopes.len();
                self.targets.push(Targets { brk: exit, cont: Some(inc_bb), depth });
                self.scoped_stmt(body)?;
                self.targets.pop();
                self.terminate(Terminator::Goto(inc_bb))?;
                self.cur = inc_bb;
                if let Some(i) = inc {
                    self.push_scope();
                    self.begin_full_expr(i)?;
                    self.discard(i)?;
                    self.end_full_expr()?;
                    let inc_scope = self.pop_scope();
                    self.cleanup(inc_scope)?;
                }
                self.terminate(Terminator::Goto(header))?;
                self.cur = exit;
                let scope = self.pop_scope();
                self.cleanup(scope)
            }
            RawStmt::Switch { cond, body } => self.switch_stmt(cond, body),
            RawStmt::Case { value, sub } => self.case_label(Some(*value), sub),
            RawStmt::Default { sub } => self.case_label(None, sub),
            RawStmt::Break => match self.targets.last() {
                Some(t) => {
                    let (b, depth) = (t.brk, t.depth);
                    self.cleanup_scopes_from(depth)?;
                    self.jump(Terminator::Goto(b))
                }
                None => malformed("`break` outside a loop or switch"),
            },
            RawStmt::Continue => {
                match self.targets.iter().rev().find_map(|t| t.cont.map(|c| (c, t.depth))) {
                    Some((c, depth)) => {
                        self.cleanup_scopes_from(depth)?;
                        self.jump(Terminator::Goto(c))
                    }
                    None => malformed("`continue` outside a loop"),
                }
            }
            RawStmt::Goto { .. }
                if self.scopes.iter().flatten().any(|(_, dtor)| dtor.is_some()) =>
            {
                unsupported("`goto` while an object with a non-trivial destructor is live")
            }
            RawStmt::Goto { label } => {
                let block = self.new_block();
                let scopes = self
                    .scope_ids
                    .iter()
                    .zip(&self.scopes)
                    .map(|(id, s)| (*id, s.iter().map(|(l, _)| *l).collect()))
                    .collect();
                self.pending_gotos.push(PendingGoto { block, label: label.clone(), scopes });
                self.jump(Terminator::Goto(block))
            }
            RawStmt::Label { label, sub } => {
                if !self.defined_labels.insert(label.clone()) {
                    return malformed(format!("label `{label}` defined twice"));
                }
                let at = self.scope_ids.iter().zip(&self.scopes).map(|(id, s)| (*id, s.len()));
                self.label_scopes.insert(label.clone(), at.collect());
                let b = self.label_block(label);
                self.terminate(Terminator::Goto(b))?;
                self.cur = b;
                self.stmt(sub)
            }
            RawStmt::Return(e) => self.return_stmt(e.as_ref()),
            RawStmt::Null => Ok(()),
            RawStmt::Unsupported { desc } => unsupported(desc.clone()),
        }
    }
}
