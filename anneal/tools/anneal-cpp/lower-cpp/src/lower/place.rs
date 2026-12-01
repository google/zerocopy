// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Lvalue place resolution and local variable mapping on [`FnLower`].

use super::{
    helpers::strip_parens,
    policy::{expect_same, ptr_to},
    *,
};
use crate::{
    error::{malformed, unsupported, Result},
    ir::{Expr, Place, Proj, Stmt, Ty},
    raw::{BinaryOp, CastKind, RawExpr, RawExprKind, UnaryOp},
};

impl<'s, 'a> FnLower<'s, 'a> {
    /// Assignment used as an lvalue (C++): performs the store and designates
    /// the assigned object.
    pub(super) fn assign_place(&mut self, lhs: &RawExpr, rhs: &RawExpr) -> Result<(Place, Ty)> {
        let (p, pty) = self.place(lhs)?;
        if matches!(pty, Ty::Array(..) | Ty::Void) {
            return unsupported(format!("assignment to {pty:?}"));
        }
        let v = self.rvalue(rhs)?;
        expect_same("assignment", &self.ty(&rhs.ty)?, &pty)?;
        self.emit(Stmt::Assign(p.clone(), pty.clone(), v));
        Ok((p, pty))
    }

    // ----------------------------- places -----------------------------

    pub(super) fn place_of_ptr(&mut self, pv: Expr, pty: &Ty) -> Result<(Place, Ty)> {
        let pointee = match pty.pointee() {
            Some(Ty::Void) | None => {
                return unsupported(format!("dereference of non-object pointer {pty:?}"))
            }
            Some(p) => p.clone(),
        };
        let place = match pv {
            Expr::ReadPlace(p, _) => p.with(Proj::Deref),
            other => Place::local(self.materialize(pty.clone(), other)).with(Proj::Deref),
        };
        Ok((place, pointee))
    }

    pub(super) fn local_of(&mut self, v: Expr, ty: &Ty) -> usize {
        match v {
            Expr::ReadPlace(Place { base, projs }, _) if projs.is_empty() => base,
            other => self.materialize(ty.clone(), other),
        }
    }

    pub(super) fn var_local(
        &mut self,
        var_id: u32,
        is_param: bool,
        param_idx: Option<u32>,
    ) -> Result<usize> {
        if is_param {
            let idx = match param_idx {
                Some(i) if (i as usize) < self.num_params => i as usize,
                _ => {
                    return malformed(format!("parameter reference #{var_id} without valid index"))
                }
            };
            let local = idx + 1;
            match self.var_map.insert(var_id, local) {
                Some(prev) if prev != local => {
                    malformed(format!("variable #{var_id} maps to two parameters"))
                }
                _ => Ok(local),
            }
        } else {
            match self.var_map.get(&var_id) {
                Some(l) => Ok(*l),
                None => malformed(format!("reference to undeclared local #{var_id}")),
            }
        }
    }

    pub(super) fn place(&mut self, e: &RawExpr) -> Result<(Place, Ty)> {
        match &e.kind {
            RawExprKind::VarRef { var_id, is_param, param_idx, is_ref_binding: false } => {
                let l = self.var_local(*var_id, *is_param, *param_idx)?;
                Ok((Place::local(l), self.locals[l].ty.clone()))
            }
            RawExprKind::VarRef { var_id, is_param, param_idx, is_ref_binding: true } => {
                let l = self.var_local(*var_id, *is_param, *param_idx)?;
                let rty = self.locals[l].ty.clone();
                match rty.pointee() {
                    Some(p) => Ok((Place::local(l).with(Proj::Deref), p.clone())),
                    None => malformed(format!("reference variable #{var_id} of type {rty:?}")),
                }
            }
            RawExprKind::Paren { sub } => self.place(sub),
            RawExprKind::Cast { kind: CastKind::Noop, sub } if e.is_lvalue => self.place(sub),
            RawExprKind::Cast { kind: CastKind::DerivedToBase { offset_bytes }, sub }
                if e.is_lvalue =>
            {
                if *offset_bytes != 0 {
                    return unsupported("base subobject at a non-zero offset");
                }
                let (p, dty) = self.place(sub)?;
                let bty = self.ty(&e.ty)?;
                let addr = Expr::PtrCast(ptr_to(&bty), Box::new(Expr::AddrOf(p, ptr_to(&dty))));
                self.place_of_ptr(addr, &ptr_to(&bty))
            }
            RawExprKind::ExprWithCleanups { sub } => self.place(sub),
            RawExprKind::MaterializeTemporary { sub, lifetime_extended, dtor_symbol } => {
                self.materialize_temp(sub, *lifetime_extended, dtor_symbol.as_deref())
            }
            RawExprKind::Call {
                callee_symbol: Some(sym),
                returns_ref: true,
                trivial_assign,
                ..
            } => {
                let rty = if *trivial_assign {
                    ptr_to(&self.ty(&e.ty)?)
                } else {
                    self.shared.sig(sym)?.ret.clone()
                };
                match self.call(e, true)? {
                    Some(v) => self.place_of_ptr(v, &rty),
                    None => malformed("reference-returning call without a result"),
                }
            }
            RawExprKind::Binary { op: BinaryOp::Assign, lhs, rhs, .. } if self.shared.cxx => {
                self.assign_place(lhs, rhs)
            }
            RawExprKind::Unary { op: UnaryOp::Deref, sub } => {
                let pty = self.ty(&sub.ty)?;
                let pv = self.rvalue(sub)?;
                self.place_of_ptr(pv, &pty)
            }
            RawExprKind::ArraySubscript { base, idx } => {
                let ity = self.ty(&idx.ty)?;
                if ity.int_parts().is_none() {
                    return unsupported(format!("array index of type {ity:?}"));
                }
                if let RawExprKind::Cast { kind: CastKind::ArrayToPointerDecay, sub } =
                    &strip_parens(base).kind
                {
                    let (ap, aty) = self.place(sub)?;
                    let elem = match aty {
                        Ty::Array(elem, _) => *elem,
                        other => return malformed(format!("array decay of {other:?}")),
                    };
                    let iv = self.rvalue(idx)?;
                    let il = self.local_of(iv, &ity);
                    return Ok((ap.with(Proj::Index(elem.clone(), il)), elem));
                }
                let bty = self.ty(&base.ty)?;
                let elem = match bty.pointee() {
                    Some(Ty::Void) | None => return unsupported(format!("subscript of {bty:?}")),
                    Some(p) => p.clone(),
                };
                let bv = self.rvalue(base)?;
                let iv = self.rvalue(idx)?;
                let addr = match iv {
                    Expr::ConstInt(_, _, _, 0) => bv,
                    iv => Expr::PtrAdd(elem, bty.clone(), Box::new(bv), Box::new(iv)),
                };
                self.place_of_ptr(addr, &bty)
            }
            RawExprKind::Member {
                base,
                is_arrow,
                field_name,
                record_id,
                field_idx,
                is_bitfield,
            } => {
                let fty = if *is_bitfield {
                    match self.record_def(record_id)?.fields.get(*field_idx as usize) {
                        Some(f) if &f.name == field_name => f.ty.clone(),
                        _ => {
                            return malformed(format!(
                                "record `{record_id}` has no bit-field `{field_name}`"
                            ))
                        }
                    }
                } else {
                    self.record_field(record_id, *field_idx, field_name)?
                };
                let bp = if *is_arrow {
                    let pty = self.ty(&base.ty)?;
                    match pty.pointee() {
                        Some(Ty::Record(r)) if r == record_id => {}
                        _ => return malformed(format!("`->{field_name}` on {pty:?}")),
                    }
                    let pv = self.rvalue(base)?;
                    self.place_of_ptr(pv, &pty)?.0
                } else {
                    let (bp, bty) = self.place(base)?;
                    if bty != Ty::Record(record_id.clone()) {
                        return malformed(format!("`.{field_name}` on {bty:?}"));
                    }
                    bp
                };
                if *is_bitfield {
                    return self.field_place(bp, record_id, *field_idx);
                }
                Ok((bp.with(Proj::Field(record_id.clone(), *field_idx, fty.clone())), fty))
            }
            RawExprKind::GlobalRef { symbol } => {
                unsupported(format!("address of, or store to, global `{symbol}`"))
            }
            RawExprKind::CompoundLiteral { init, is_file_scope } if e.is_lvalue => {
                if *is_file_scope {
                    return unsupported("file-scope compound literal");
                }
                if self.cond_depth > 0 {
                    return unsupported("conditionally evaluated compound literal");
                }
                if self.in_cond {
                    return unsupported("compound literal in a condition");
                }
                let ty = self.ty(&e.ty)?;
                if self.ty_dtor(&ty)?.is_some() {
                    return unsupported("compound literal with a non-trivial destructor");
                }
                // C11 6.5.2.5p5: an unnamed object whose lifetime is the
                // enclosing block.
                let t = self.new_temp(ty.clone());
                self.emit(Stmt::StorageLive(t));
                self.init_into(Place::local(t), &ty, init)?;
                self.register(t, None);
                Ok((Place::local(t), ty))
            }
            RawExprKind::Unsupported { desc } => unsupported(desc.clone()),
            _ => unsupported(format!("lvalue form {:?}", std::mem::discriminant(&e.kind))),
        }
    }
}
