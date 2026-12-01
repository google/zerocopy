// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Assignment, compound assignment, and increment/decrement lowering.

use super::{
    helpers::{arith_binop, negated_offset},
    policy::{convert, expect_same},
    *,
};
use crate::{
    error::{malformed, unsupported, Result},
    ir::{BinOp, Expr, Place, Proj, Sign, Stmt, Ty, Width},
    raw::{ArithOp, RawExpr, RawType, UnaryOp},
};

impl<'s, 'a> FnLower<'s, 'a> {
    pub(super) fn store(&mut self, p: Place, ty: Ty, v: Expr, want_value: bool) -> Option<Expr> {
        if want_value {
            if matches!(p.projs.last(), Some(Proj::Bitfield(..))) {
                self.emit(Stmt::Assign(p.clone(), ty.clone(), v));
                let t = self.materialize(ty.clone(), Expr::ReadPlace(p, ty.clone()));
                Some(Expr::ReadPlace(Place::local(t), ty))
            } else {
                let t = self.materialize(ty.clone(), v);
                self.emit(Stmt::Assign(
                    p,
                    ty.clone(),
                    Expr::ReadPlace(Place::local(t), ty.clone()),
                ));
                Some(Expr::ReadPlace(Place::local(t), ty))
            }
        } else {
            self.emit(Stmt::Assign(p, ty, v));
            None
        }
    }

    pub(super) fn assign(
        &mut self,
        lhs: &RawExpr,
        rhs: &RawExpr,
        want_value: bool,
    ) -> Result<Option<Expr>> {
        let (p, pty) = self.place(lhs)?;
        if matches!(pty, Ty::Array(..) | Ty::Void) {
            return unsupported(format!("assignment to {pty:?}"));
        }
        self.require_copyable_value(&pty)?;
        let v = self.rvalue(rhs)?;
        expect_same("assignment", &self.ty(&rhs.ty)?, &pty)?;
        Ok(self.store(p, pty, v, want_value))
    }

    pub(super) fn compound_assign(
        &mut self,
        a: ArithOp,
        lhs: &RawExpr,
        rhs: &RawExpr,
        compute: Option<&(RawType, RawType)>,
        want_value: bool,
    ) -> Result<Option<Expr>> {
        let (p, pty) = self.place(lhs)?;
        let rty = self.ty(&rhs.ty)?;
        let r = self.rvalue(rhs)?;
        let old = Expr::ReadPlace(p.clone(), pty.clone());
        let new = match &pty {
            Ty::Ptr(elem, ..) => {
                if matches!(**elem, Ty::Void) || rty.int_parts().is_none() {
                    return unsupported(
                        "compound assignment on `void *` or with non-integer offset",
                    );
                }
                let off = match a {
                    ArithOp::Add => r,
                    ArithOp::Sub => negated_offset(r, &rty)?,
                    _ => return unsupported(format!("pointer compound assignment {a:?}")),
                };
                Expr::PtrAdd((**elem).clone(), pty.clone(), Box::new(old), Box::new(off))
            }
            Ty::Int(..) => {
                let (cl, cr) = match compute {
                    Some((cl, cr)) => (self.ty(cl)?, self.ty(cr)?),
                    None => return malformed("compound assignment without computation types"),
                };
                if cl != cr {
                    return unsupported(format!("compound assignment computing {cl:?} in {cr:?}"));
                }
                let lv = convert(old, &pty, &cl)?;
                let rv = if matches!(a, ArithOp::Shl | ArithOp::Shr) {
                    if rty.int_parts().is_none() {
                        return malformed("shift count is not an integer");
                    }
                    r
                } else {
                    expect_same("compound assignment rhs", &rty, &cr)?;
                    r
                };
                let res = Expr::Binary(arith_binop(a), cr.clone(), Box::new(lv), Box::new(rv));
                convert(res, &cr, &pty)?
            }
            other => return unsupported(format!("compound assignment to {other:?}")),
        };
        Ok(self.store(p, pty, new, want_value))
    }

    pub(super) fn incdec(
        &mut self,
        op: UnaryOp,
        sub: &RawExpr,
        want_value: bool,
    ) -> Result<Option<Expr>> {
        let (p, pty) = self.place(sub)?;
        let is_inc = matches!(op, UnaryOp::PreInc | UnaryOp::PostInc);
        let is_post = matches!(op, UnaryOp::PostInc | UnaryOp::PostDec);
        let bf_proj = match p.projs.last() {
            Some(&Proj::Bitfield(_, _, _, bf_w, bf_signed)) => Some((bf_w, bf_signed)),
            _ => None,
        };
        let step = |old: Expr| -> Result<Expr> {
            match &pty {
                Ty::Int(w, s, c) => {
                    let bop = if is_inc { BinOp::Add } else { BinOp::Sub };
                    let prom_ty = match bf_proj {
                        Some((bf_w, bf_signed)) => {
                            if bf_w < 32 || (bf_w == 32 && bf_signed) {
                                Some(Ty::I32)
                            } else if bf_w == 32 && !bf_signed {
                                Some(Ty::U32)
                            } else {
                                None
                            }
                        }
                        None if w.bits() < 32 => Some(Ty::I32),
                        None => None,
                    };
                    if let Some(prom) = prom_ty {
                        // C11 6.3.1.1p2, 6.5.2.4p2 / 6.5.3.1p2: `E++` is
                        // `E += 1`, computed after integer promotion (using
                        // the bit-field width when `E` is a bit-field).
                        let (pw, ps, pc) = prom.int_parts().expect("integer promotion type");
                        let sum = Expr::Binary(
                            bop,
                            prom.clone(),
                            Box::new(convert(old, &pty, &prom)?),
                            Box::new(Expr::ConstInt(pw, ps, pc, 1)),
                        );
                        convert(sum, &prom, &pty)
                    } else {
                        Ok(Expr::Binary(
                            bop,
                            pty.clone(),
                            Box::new(old),
                            Box::new(Expr::ConstInt(*w, *s, *c, 1)),
                        ))
                    }
                }
                Ty::Ptr(elem, ..) if !matches!(**elem, Ty::Void) => Ok(Expr::PtrAdd(
                    (**elem).clone(),
                    pty.clone(),
                    Box::new(old),
                    Box::new(Expr::ConstInt(
                        Width::W64,
                        Sign::Signed,
                        false,
                        if is_inc { 1 } else { -1 },
                    )),
                )),
                other => unsupported(format!("increment/decrement of {other:?}")),
            }
        };
        if !want_value {
            let new = step(Expr::ReadPlace(p.clone(), pty.clone()))?;
            self.emit(Stmt::Assign(p, pty, new));
            return Ok(None);
        }
        if is_post {
            let t = self.materialize(pty.clone(), Expr::ReadPlace(p.clone(), pty.clone()));
            let new = step(Expr::ReadPlace(Place::local(t), pty.clone()))?;
            self.emit(Stmt::Assign(p, pty.clone(), new));
            Ok(Some(Expr::ReadPlace(Place::local(t), pty)))
        } else {
            let new = step(Expr::ReadPlace(p.clone(), pty.clone()))?;
            Ok(self.store(p, pty, new, true))
        }
    }
}
