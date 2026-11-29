// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Call lowering, global-load stubs, and discarded-expression evaluation.

use super::{
    helpers::is_pure_int_const,
    policy::{expect_same, ptr_to},
    *,
};
use crate::{
    error::{malformed, unsupported, Result},
    ir::{Expr, Place, Stmt, Terminator, Ty},
    raw::{BinaryOp, CastKind, RawExpr, RawExprKind, RawType, UnaryOp},
};

impl<'s, 'a> FnLower<'s, 'a> {
    /// `Trusted.CppAst` has no global objects, so a read of a scalar global
    /// is lowered to a call of a synthesized, bodiless external callee
    /// `anneal.global_load.<symbol>` returning the global's type. This is a
    /// disclosed over-approximation: the program becomes `isPartial`, the
    /// semantics cannot execute the stub until a contract (any value of the
    /// type, no memory effects) is linked, and two reads are not assumed
    /// equal. Writes to, and addresses of, globals remain unsupported.
    pub(super) fn global_load(&mut self, symbol: &str, ty: &Ty) -> Result<Expr> {
        if !matches!(ty, Ty::Int(..) | Ty::Bool | Ty::Ptr(..)) {
            return unsupported(format!("read of non-scalar global `{symbol}`"));
        }
        let stub = format!("{GLOBAL_LOAD_STUB_PREFIX}{symbol}");
        match self.shared.global_stubs.get(&stub) {
            Some(prev) if prev != ty => {
                return malformed(format!("global `{symbol}` read at two types"))
            }
            Some(_) => {}
            None => {
                self.shared.global_stubs.insert(stub.clone(), ty.clone());
            }
        }
        let t = self.new_temp(ty.clone());
        let next = self.new_block();
        self.terminate(Terminator::Call(stub, vec![], Some((Place::local(t), ty.clone())), next))?;
        self.cur = next;
        Ok(Expr::ReadPlace(Place::local(t), ty.clone()))
    }

    pub(super) fn call(&mut self, e: &RawExpr, want_value: bool) -> Result<Option<Expr>> {
        let RawExprKind::Call {
            callee_symbol: callee,
            args,
            is_indirect,
            is_builtin,
            implicit_object,
            implicit_object_is_ptr,
            is_virtual,
            param_is_ref,
            returns_ref,
            trivial_assign,
        } = &e.kind
        else {
            return malformed("internal: call() on non-call");
        };
        let (is_indirect, is_builtin) = (*is_indirect, *is_builtin);
        let sym = match (callee, is_indirect) {
            (Some(s), false) => s.clone(),
            _ => return unsupported("indirect call through a function pointer"),
        };
        if *is_virtual {
            return unsupported(format!("virtual call to `{sym}` (Rung 2)"));
        }
        if *trivial_assign {
            // A trivial copy/move assignment operator copies the object
            // representation.
            let obj = match (implicit_object, args.as_slice()) {
                (Some(o), [_]) if !*implicit_object_is_ptr => o,
                _ => return malformed(format!("trivial assignment `{sym}` without an object")),
            };
            let (op, oty) = self.place(obj)?;
            let (sp, sty) = self.place(&args[0])?;
            expect_same("trivial assignment", &sty, &oty)?;
            self.emit(Stmt::Assign(op.clone(), oty.clone(), Expr::ReadPlace(sp, sty)));
            return Ok((want_value && *returns_ref).then(|| Expr::AddrOf(op, ptr_to(&oty))));
        }
        if is_builtin {
            if sym == "__builtin_expect" && args.len() == 2 && is_pure_int_const(&args[1]) {
                // `__builtin_expect(e, c)` evaluates to `e`; `c` is a pure
                // hint.
                return Ok(Some(self.rvalue(&args[0])?));
            }
            return unsupported(format!("compiler builtin `{sym}`"));
        }
        let (this_ty, ret) = {
            let s = self.shared.sig(&sym)?;
            (s.params.first().cloned(), s.ret.clone())
        };
        let mut vals = Vec::with_capacity(args.len() + 1);
        if let Some(obj) = implicit_object {
            let this_ty = match this_ty {
                Some(t) => t,
                None => return malformed(format!("member call to `{sym}` without `this`")),
            };
            vals.push(if *implicit_object_is_ptr {
                self.rvalue(obj)?
            } else {
                let (p, _) = self.place(obj)?;
                Expr::AddrOf(p, this_ty)
            });
        }
        let offset = usize::from(implicit_object.is_some());
        vals.extend(self.call_args(&sym, args, param_is_ref, offset)?);
        let next = self.new_block();
        let (dst, result) = if ret != Ty::Void && want_value {
            let t = self.new_temp(ret.clone());
            (Some((Place::local(t), ret.clone())), Some(Expr::ReadPlace(Place::local(t), ret)))
        } else {
            (None, None)
        };
        self.terminate(Terminator::Call(sym, vals, dst, next))?;
        self.cur = next;
        Ok(result)
    }

    /// Evaluates `e` for its side effects only.
    pub(super) fn discard(&mut self, e: &RawExpr) -> Result<()> {
        match &e.kind {
            RawExprKind::Paren { sub } | RawExprKind::Cast { kind: CastKind::ToVoid, sub } => {
                self.discard(sub)
            }
            RawExprKind::Binary { op: BinaryOp::Assign, lhs, rhs, .. } => {
                self.assign(lhs, rhs, false).map(|_| ())
            }
            RawExprKind::Binary { op: BinaryOp::CompoundAssign(a), lhs, rhs, compute_tys } => {
                self.compound_assign(*a, lhs, rhs, compute_tys.as_ref(), false).map(|_| ())
            }
            RawExprKind::Binary { op: BinaryOp::Comma, lhs, rhs, .. } => {
                self.discard(lhs)?;
                self.discard(rhs)
            }
            RawExprKind::Binary {
                op: op @ (BinaryOp::LogAnd | BinaryOp::LogOr), lhs, rhs, ..
            } => {
                let (rhs_bb, join) = (self.new_block(), self.new_block());
                if *op == BinaryOp::LogAnd {
                    self.lower_branch(lhs, rhs_bb, join)?;
                } else {
                    self.lower_branch(lhs, join, rhs_bb)?;
                }
                self.cur = rhs_bb;
                self.cond_depth += 1;
                self.discard(rhs)?;
                self.cond_depth -= 1;
                self.terminate(Terminator::Goto(join))?;
                self.cur = join;
                Ok(())
            }
            RawExprKind::Unary {
                op: op @ (UnaryOp::PreInc | UnaryOp::PreDec | UnaryOp::PostInc | UnaryOp::PostDec),
                sub,
            } => self.incdec(*op, sub, false).map(|_| ()),
            RawExprKind::Call { .. } => self.call(e, false).map(|_| ()),
            RawExprKind::ExprWithCleanups { sub } => self.discard(sub),
            // `void()` (for example, what a disabled assertion macro expands
            // to) does nothing.
            RawExprKind::ImplicitValueInit if e.ty == RawType::Void => Ok(()),
            RawExprKind::BindTemporary { .. }
            | RawExprKind::Construct { .. }
            | RawExprKind::InitList { .. }
            | RawExprKind::CompoundLiteral { is_file_scope: false, .. }
                if self.shared.cxx && !e.is_lvalue =>
            {
                self.materialize_temp(e, false, None).map(|_| ())
            }
            RawExprKind::Conditional { cond, then_expr, else_expr } => {
                let (tb, fb, join) = (self.new_block(), self.new_block(), self.new_block());
                self.lower_branch(cond, tb, fb)?;
                for (bb, arm) in [(tb, then_expr), (fb, else_expr)] {
                    self.cur = bb;
                    self.cond_depth += 1;
                    self.discard(arm)?;
                    self.cond_depth -= 1;
                    self.terminate(Terminator::Goto(join))?;
                }
                self.cur = join;
                Ok(())
            }
            _ if e.is_lvalue => self.place(e).map(|_| ()),
            _ => {
                // Keep the evaluation (and any undefined behavior it has).
                let ty = self.ty(&e.ty)?;
                if ty == Ty::Void {
                    return malformed("discarded void expression without effects");
                }
                let v = self.rvalue(e)?;
                self.materialize(ty, v);
                Ok(())
            }
        }
    }
}
