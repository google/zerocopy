// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Rvalue, comparison, and arithmetic expression lowering on [`FnLower`].

use super::{
    helpers::{comparison_op, negated_offset},
    policy::{expect_same, int_fits},
    *,
};
use crate::{
    error::{malformed, unsupported, Result},
    ir::{BinOp, Expr, Place, Stmt, Terminator, Ty, UnOp},
    raw::{BinaryOp, RawExpr, RawExprKind, RawType, UnaryOp},
};

impl<'s, 'a> FnLower<'s, 'a> {
    pub(super) fn rvalue(&mut self, e: &RawExpr) -> Result<Expr> {
        if let RawExprKind::Unsupported { desc } = &e.kind {
            return unsupported(desc.clone());
        }
        if e.is_lvalue {
            return malformed("lvalue used as a value without lvalue-to-rvalue conversion");
        }
        let ty = self.ty(&e.ty)?;
        match &e.kind {
            RawExprKind::IntLit { value } => match ty {
                Ty::Int(w, s, c) if int_fits(*value, w, s) => Ok(Expr::ConstInt(w, s, c, *value)),
                _ => malformed(format!("integer literal {value} does not fit {ty:?}")),
            },
            RawExprKind::BoolLit { value } => Ok(Expr::ConstBool(*value)),
            RawExprKind::SizeofOrAlignof { value_bytes } => match ty {
                Ty::Int(w, s, c) if int_fits(i128::from(*value_bytes), w, s) => {
                    Ok(Expr::ConstInt(w, s, c, i128::from(*value_bytes)))
                }
                _ => malformed("sizeof/alignof of non-integer type"),
            },
            RawExprKind::Paren { sub } => self.rvalue(sub),
            RawExprKind::Cast { kind, sub } => self.cast(*kind, sub, &ty),
            RawExprKind::Unary { op, sub } => match op {
                UnaryOp::Plus => {
                    let v = self.rvalue(sub)?;
                    expect_same("unary +", &self.ty(&sub.ty)?, &ty)?;
                    Ok(v)
                }
                UnaryOp::Minus | UnaryOp::BitNot => {
                    if ty.int_parts().is_none() {
                        return unsupported(format!("unary arithmetic on {ty:?}"));
                    }
                    let v = self.rvalue(sub)?;
                    expect_same("unary operator", &self.ty(&sub.ty)?, &ty)?;
                    let op = if *op == UnaryOp::Minus { UnOp::Neg } else { UnOp::BitNot };
                    Ok(Expr::Unary(op, ty, Box::new(v)))
                }
                UnaryOp::LogNot if ty == Ty::Bool => {
                    // C++: `!` yields `bool`.
                    let b = self.cond_bool(sub)?;
                    Ok(Expr::Unary(UnOp::LogNot, Ty::Bool, Box::new(b)))
                }
                UnaryOp::LogNot => {
                    let (w, s, _) = match ty.int_parts() {
                        Some(p) => p,
                        None => return malformed("`!` result is not an integer"),
                    };
                    let b = self.cond_bool(sub)?;
                    Ok(Expr::BoolToInt(
                        w,
                        s,
                        Box::new(Expr::Unary(UnOp::LogNot, Ty::Bool, Box::new(b))),
                    ))
                }
                UnaryOp::AddrOf => {
                    let (p, _) = self.place(sub)?;
                    Ok(Expr::AddrOf(p, ty))
                }
                UnaryOp::Deref => malformed("dereference used as a prvalue"),
                UnaryOp::PreInc | UnaryOp::PreDec | UnaryOp::PostInc | UnaryOp::PostDec => {
                    Ok(self.incdec(*op, sub, true)?.expect("value requested"))
                }
            },
            RawExprKind::Binary { op, lhs, rhs, compute_tys } => match op {
                BinaryOp::LogAnd | BinaryOp::LogOr => {
                    // C11 yields `int`; C++ yields `bool`.
                    let (one, zero) = match ty.int_parts() {
                        Some((w, s, c)) => (Expr::ConstInt(w, s, c, 1), Expr::ConstInt(w, s, c, 0)),
                        None if ty == Ty::Bool => (Expr::ConstBool(true), Expr::ConstBool(false)),
                        None => return malformed("`&&`/`||` result is not an integer"),
                    };
                    let t = self.new_temp(ty.clone());
                    let (tb, fb, join) = (self.new_block(), self.new_block(), self.new_block());
                    self.lower_branch(e, tb, fb)?;
                    self.cur = tb;
                    self.emit(Stmt::Assign(Place::local(t), ty.clone(), one));
                    self.terminate(Terminator::Goto(join))?;
                    self.cur = fb;
                    self.emit(Stmt::Assign(Place::local(t), ty.clone(), zero));
                    self.terminate(Terminator::Goto(join))?;
                    self.cur = join;
                    Ok(Expr::ReadPlace(Place::local(t), ty))
                }
                BinaryOp::Comma => {
                    self.discard(lhs)?;
                    self.rvalue(rhs)
                }
                BinaryOp::Assign => Ok(self.assign(lhs, rhs, true)?.expect("value requested")),
                BinaryOp::CompoundAssign(a) => Ok(self
                    .compound_assign(*a, lhs, rhs, compute_tys.as_ref(), true)?
                    .expect("value requested")),
                _ => self.arith(*op, lhs, rhs, ty),
            },
            RawExprKind::Conditional { cond, then_expr, else_expr } => {
                if ty == Ty::Void {
                    return malformed("void conditional used as a value");
                }
                self.require_copyable_value(&ty)?;
                let t = self.new_temp(ty.clone());
                let (tb, fb, join) = (self.new_block(), self.new_block(), self.new_block());
                self.lower_branch(cond, tb, fb)?;
                for (bb, arm) in [(tb, then_expr), (fb, else_expr)] {
                    self.cur = bb;
                    self.cond_depth += 1;
                    let v = self.rvalue(arm)?;
                    self.cond_depth -= 1;
                    expect_same("conditional arm", &self.ty(&arm.ty)?, &ty)?;
                    self.emit(Stmt::Assign(Place::local(t), ty.clone(), v));
                    self.terminate(Terminator::Goto(join))?;
                }
                self.cur = join;
                Ok(Expr::ReadPlace(Place::local(t), ty))
            }
            RawExprKind::Call { .. } => match self.call(e, true)? {
                Some(v) => Ok(v),
                None => malformed("void call used as a value"),
            },
            RawExprKind::InitList { .. } | RawExprKind::CompoundLiteral { .. }
                if self.shared.cxx && matches!(ty, Ty::Record(_)) =>
            {
                self.temp_value(e, &ty)
            }
            RawExprKind::InitList { .. } => unsupported("initializer list used as a value"),
            RawExprKind::CompoundLiteral { .. } => unsupported("compound literal used as a value"),
            RawExprKind::CxxThis => Ok(Expr::ReadPlace(Place::local(1), self.this_ty()?)),
            RawExprKind::NullptrLit => match &e.ty {
                RawType::NullPtrT => Ok(Expr::NullPtr(ty)),
                _ => malformed("`nullptr` literal whose type is not `std::nullptr_t`"),
            },
            RawExprKind::ImplicitValueInit => match &ty {
                Ty::Int(w, s, c) => Ok(Expr::ConstInt(*w, *s, *c, 0)),
                Ty::Bool => Ok(Expr::ConstBool(false)),
                Ty::Ptr(..) => Ok(Expr::NullPtr(ty.clone())),
                Ty::Record(_) => self.temp_value(e, &ty),
                other => unsupported(format!("value-initialization of {other:?}")),
            },
            RawExprKind::ExprWithCleanups { sub } => self.rvalue(sub),
            RawExprKind::BindTemporary { .. } | RawExprKind::Construct { .. } => {
                self.temp_value(e, &ty)
            }
            RawExprKind::BuiltinBitCast { sub, from_ty } => {
                let from = self.ty(from_ty)?;
                let (p, pty) = self.place(sub)?;
                expect_same("bit_cast operand", &pty, &from)?;
                Ok(Expr::BitCast(from.clone(), ty, Box::new(Expr::ReadPlace(p, from))))
            }
            RawExprKind::MaterializeTemporary { .. } => {
                malformed("materialized temporary with prvalue category")
            }
            RawExprKind::VarRef { .. }
            | RawExprKind::GlobalRef { .. }
            | RawExprKind::ArraySubscript { .. }
            | RawExprKind::Member { .. } => malformed("lvalue node with prvalue category"),
            RawExprKind::Unsupported { .. } => unreachable!("handled above"),
        }
    }

    /// A relational or equality comparison as a `CppTy.bool`-valued
    /// expression (`Trusted.CppAst` comparisons always produce `bool`).
    pub(super) fn compare(&mut self, bop: BinOp, lhs: &RawExpr, rhs: &RawExpr) -> Result<Expr> {
        let lt = self.ty(&lhs.ty)?;
        let rt = self.ty(&rhs.ty)?;
        let l = self.rvalue(lhs)?;
        let r = self.rvalue(rhs)?;
        match (&lt, &rt) {
            (Ty::Ptr(..), Ty::Ptr(..)) => {}
            (Ty::Int(..), Ty::Int(..)) => expect_same("comparison", &rt, &lt)?,
            _ => return unsupported(format!("comparison {bop:?} of {lt:?} and {rt:?}")),
        }
        Ok(Expr::Binary(bop, Ty::Bool, Box::new(l), Box::new(r)))
    }

    pub(super) fn arith(
        &mut self,
        op: BinaryOp,
        lhs: &RawExpr,
        rhs: &RawExpr,
        ty: Ty,
    ) -> Result<Expr> {
        if let Some(bop) = comparison_op(op) {
            let c = self.compare(bop, lhs, rhs)?;
            // C11 6.5.8p6 / 6.5.9p3: the result has type `int` (0 or 1); in
            // C++ it is `bool`.
            return match ty {
                Ty::Bool => Ok(c),
                Ty::Int(w, s, _) => Ok(Expr::BoolToInt(w, s, Box::new(c))),
                _ => malformed("comparison result is neither an integer nor bool"),
            };
        }
        let lt = self.ty(&lhs.ty)?;
        let rt = self.ty(&rhs.ty)?;
        let l = self.rvalue(lhs)?;
        let r = self.rvalue(rhs)?;
        let bop = match op {
            BinaryOp::Add => BinOp::Add,
            BinaryOp::Sub => BinOp::Sub,
            BinaryOp::Mul => BinOp::Mul,
            BinaryOp::Div => BinOp::Div,
            BinaryOp::Rem => BinOp::Rem,
            BinaryOp::Shl => BinOp::Shl,
            BinaryOp::Shr => BinOp::Shr,
            BinaryOp::BitAnd => BinOp::BitAnd,
            BinaryOp::BitOr => BinOp::BitOr,
            BinaryOp::BitXor => BinOp::BitXor,
            _ => return malformed(format!("unexpected operator {op:?}")),
        };
        match (&lt, &rt) {
            (Ty::Ptr(..), Ty::Ptr(..)) => unsupported("pointer difference"),
            (Ty::Ptr(..), Ty::Int(..)) | (Ty::Int(..), Ty::Ptr(..)) => {
                let (p, pt, n, nt) =
                    if lt.pointee().is_some() { (l, &lt, r, &rt) } else { (r, &rt, l, &lt) };
                let elem = match pt.pointee() {
                    Some(Ty::Void) | None => return unsupported("arithmetic on `void *`"),
                    Some(e) => e.clone(),
                };
                expect_same("pointer arithmetic", pt, &ty)?;
                match bop {
                    BinOp::Add => Ok(Expr::PtrAdd(elem, ty, Box::new(p), Box::new(n))),
                    BinOp::Sub if lt.pointee().is_some() => {
                        let neg = negated_offset(n, nt)?;
                        Ok(Expr::PtrAdd(elem, ty, Box::new(p), Box::new(neg)))
                    }
                    _ => unsupported(format!("pointer operator {bop:?}")),
                }
            }
            (Ty::Int(..), Ty::Int(..)) => {
                if matches!(bop, BinOp::Shl | BinOp::Shr) {
                    expect_same("shift", &lt, &ty)?;
                } else {
                    expect_same("arithmetic lhs", &lt, &ty)?;
                    expect_same("arithmetic rhs", &rt, &ty)?;
                }
                Ok(Expr::Binary(bop, ty, Box::new(l), Box::new(r)))
            }
            _ => unsupported(format!("operator {bop:?} on {lt:?} and {rt:?}")),
        }
    }
}
