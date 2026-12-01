// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Cast lowering, boolean conditions, and CFG branches on [`FnLower`].

use super::{
    helpers::{comparison_op, is_null_pointer_constant, strip_parens},
    policy::{convert, expect_same},
    *,
};
use crate::{
    error::{malformed, unsupported, Result},
    ir::{BinOp, Expr, Terminator, Ty},
    raw::{BinaryOp, CastKind, RawExpr, RawExprKind, RawStmt, RawType, UnaryOp},
};

impl<'s, 'a> FnLower<'s, 'a> {
    pub(super) fn cast(&mut self, kind: CastKind, sub: &RawExpr, ty: &Ty) -> Result<Expr> {
        match kind {
            CastKind::LvalueToRvalue => {
                if let RawExprKind::GlobalRef { symbol } = &strip_parens(sub).kind {
                    let gty = self.ty(&strip_parens(sub).ty)?;
                    expect_same("global load", &gty, ty)?;
                    return self.global_load(symbol, ty);
                }
                if sub.ty == RawType::NullPtrT {
                    // C++ [conv.lval]p3.1: converting a `std::nullptr_t`
                    // glvalue yields a null pointer constant without
                    // accessing the object.
                    if !matches!(
                        strip_parens(sub).kind,
                        RawExprKind::VarRef { is_ref_binding: false, .. }
                    ) {
                        return unsupported("read of a `std::nullptr_t` that is not a variable");
                    }
                    self.place(sub)?;
                    return Ok(Expr::NullPtr(ty.clone()));
                }
                let (p, pty) = self.place(sub)?;
                if matches!(pty, Ty::Array(..) | Ty::Void) {
                    return malformed(format!("lvalue-to-rvalue of {pty:?}"));
                }
                self.require_copyable_value(&pty)?;
                expect_same("lvalue-to-rvalue", &pty, ty)?;
                Ok(Expr::ReadPlace(p, pty))
            }
            CastKind::IntegralCast | CastKind::IntToBool | CastKind::BoolToInt => {
                let st = self.ty(&sub.ty)?;
                let v = self.rvalue(sub)?;
                match (&st, ty) {
                    (Ty::Int(..) | Ty::Bool, Ty::Int(..) | Ty::Bool) => convert(v, &st, ty),
                    _ => unsupported(format!("integral cast from {st:?} to {ty:?}")),
                }
            }
            CastKind::PointerCast | CastKind::BitCast | CastKind::Noop => {
                let st = self.ty(&sub.ty)?;
                let v = self.rvalue(sub)?;
                if &st == ty {
                    Ok(v)
                } else if st.pointee().is_some() && ty.pointee().is_some() {
                    Ok(Expr::PtrCast(ty.clone(), Box::new(v)))
                } else {
                    unsupported(format!("{kind:?} cast from {st:?} to {ty:?}"))
                }
            }
            CastKind::NullToPointer => {
                let s = strip_parens(sub);
                if s.ty == RawType::NullPtrT
                    && matches!(s.kind, RawExprKind::VarRef { is_ref_binding: false, .. })
                {
                    // Converting a `std::nullptr_t` variable reads nothing
                    // (C++ [conv.ptr]p1, [conv.lval]p3.1).
                    self.place(sub)?;
                } else if !is_null_pointer_constant(sub) {
                    return unsupported("null pointer constant with side effects");
                }
                if ty.pointee().is_none() {
                    return malformed("null-to-pointer cast to non-pointer type");
                }
                Ok(Expr::NullPtr(ty.clone()))
            }
            CastKind::ArrayToPointerDecay => {
                let (p, aty) = self.place(sub)?;
                let is_const = matches!(ty, Ty::Ptr(_, true, ..));
                match &aty {
                    Ty::Array(elem, _) if ty.pointee() == Some(&**elem) => {}
                    _ => return malformed(format!("array decay of {aty:?} to {ty:?}")),
                }
                let arr_ptr = Ty::Ptr(Box::new(aty), is_const, false, false);
                Ok(Expr::PtrCast(ty.clone(), Box::new(Expr::AddrOf(p, arr_ptr))))
            }
            CastKind::PtrToBool => {
                let st = self.ty(&sub.ty)?;
                let v = self.rvalue(sub)?;
                if st.pointee().is_none() || ty != &Ty::Bool {
                    return malformed("pointer-to-bool cast on non-pointer");
                }
                Ok(Expr::Binary(BinOp::Ne, Ty::Bool, Box::new(v), Box::new(Expr::NullPtr(st))))
            }
            CastKind::ToVoid => malformed("cast to void used as a value"),
            CastKind::DerivedToBase { offset_bytes } => {
                if offset_bytes != 0 {
                    return unsupported("base subobject at a non-zero offset");
                }
                let v = self.rvalue(sub)?;
                if ty.pointee().is_none() {
                    return malformed("derived-to-base prvalue cast of a non-pointer");
                }
                Ok(Expr::PtrCast(ty.clone(), Box::new(v)))
            }
            CastKind::ConstructorConversion | CastKind::UserDefinedConversion => {
                let st = self.ty(&sub.ty)?;
                expect_same("conversion", &st, ty)?;
                self.rvalue(sub)
            }
        }
    }

    /// Converts a scalar expression to a `CppTy.bool`-valued branch condition
    /// (C11 6.8.4.1p2: compares unequal to 0).
    pub(super) fn cond_bool(&mut self, e: &RawExpr) -> Result<Expr> {
        // A comparison already is a truth value; skip the C `int` round trip.
        if let RawExprKind::Binary { op, lhs, rhs, .. } = &strip_parens(e).kind {
            if let Some(bop) = comparison_op(*op) {
                return self.compare(bop, lhs, rhs);
            }
        }
        let t = self.ty(&e.ty)?;
        let v = self.rvalue(e)?;
        match &t {
            Ty::Bool => Ok(v),
            Ty::Int(..) => Ok(Expr::IntToBool(Box::new(v))),
            Ty::Ptr(..) => Ok(Expr::Binary(
                BinOp::Ne,
                Ty::Bool,
                Box::new(v),
                Box::new(Expr::NullPtr(t.clone())),
            )),
            other => unsupported(format!("condition of type {other:?}")),
        }
    }

    /// Lowers `e` as a branch condition, terminating the current block with
    /// edges to `t` (nonzero) and `f` (zero); short-circuits `&&`, `||`, `!`.
    pub(super) fn lower_branch(&mut self, e: &RawExpr, t: usize, f: usize) -> Result<()> {
        match &e.kind {
            RawExprKind::Paren { sub } => self.lower_branch(sub, t, f),
            RawExprKind::Binary { op: BinaryOp::LogAnd, lhs, rhs, .. } => {
                let mid = self.new_block();
                self.lower_branch(lhs, mid, f)?;
                self.cur = mid;
                self.cond_depth += 1;
                self.lower_branch(rhs, t, f)?;
                self.cond_depth -= 1;
                Ok(())
            }
            RawExprKind::Binary { op: BinaryOp::LogOr, lhs, rhs, .. } => {
                let mid = self.new_block();
                self.lower_branch(lhs, t, mid)?;
                self.cur = mid;
                self.cond_depth += 1;
                self.lower_branch(rhs, t, f)?;
                self.cond_depth -= 1;
                Ok(())
            }
            RawExprKind::Unary { op: UnaryOp::LogNot, sub } => self.lower_branch(sub, f, t),
            _ => {
                let c = self.cond_bool(e)?;
                self.terminate(Terminator::Branch(c, t, f))
            }
        }
    }

    pub(super) fn label_block(&mut self, label: &str) -> usize {
        if let Some(b) = self.labels.get(label) {
            return *b;
        }
        let b = self.new_block();
        self.labels.insert(label.to_owned(), b);
        b
    }

    pub(super) fn lower_cond_branch(&mut self, cond: &RawExpr, t: usize, f: usize) -> Result<()> {
        self.begin_full_expr(cond)?;
        self.in_cond = true;
        let res = self.lower_branch(cond, t, f);
        self.in_cond = false;
        res?;
        self.no_cond_temps()
    }

    /// Lowers a selection or iteration substatement, which forms its own block
    /// scope even without `{ ... }` braces (C11 6.8.4p3, 6.8.5p5; C++20
    /// [stmt.select]p1, [stmt.iter]p1).
    pub(super) fn scoped_stmt(&mut self, s: &RawStmt) -> Result<()> {
        if matches!(s, RawStmt::Compound(_)) {
            self.stmt(s)
        } else {
            self.push_scope();
            self.stmt(s)?;
            let scope = self.pop_scope();
            self.cleanup(scope)
        }
    }
}
