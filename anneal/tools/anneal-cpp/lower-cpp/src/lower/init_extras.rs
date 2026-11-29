// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Array zero-fill, static-local hoisting, call arguments, and ctor inits.

use super::{
    cxx_analysis::raw_type_has_mutable,
    helpers::is_constant_init,
    policy::{expect_same, ptr_to},
    *,
};
use crate::{
    error::{malformed, unsupported, Result},
    ir::{Expr, LocalDecl, Place, Proj, Sign, Stmt, Ty, Width},
    raw::{RawCtorInit, RawExpr, RawExprKind, RawStmt},
};

impl<'s, 'a> FnLower<'s, 'a> {
    pub(super) fn this_ty(&self) -> Result<Ty> {
        if self.has_this {
            Ok(self.locals[1].ty.clone())
        } else {
            malformed("`this` outside a non-static member function")
        }
    }

    /// Initializes the array at `place` element by element in index order
    /// (any order is equivalent: the SSENF gate rejects initializer lists
    /// whose elements conflict). Elements after `inits` are
    /// value-initialized (C11 6.7.9p21, C++ [dcl.init.aggr]p5), which zeroes
    /// their padding too.
    pub(super) fn array_init_into(
        &mut self,
        place: Place,
        ty: &Ty,
        elem: &Ty,
        len: u64,
        inits: &[RawExpr],
        filler: Option<&RawExpr>,
    ) -> Result<()> {
        let explicit = inits.len() as u64;
        if explicit > len {
            return malformed(format!("{explicit} initializers for an array of {len}"));
        }
        let fill = explicit < len;
        match filler {
            Some(f) if fill && matches!(f.kind, RawExprKind::ImplicitValueInit) => {}
            Some(_) if fill => return unsupported("array filler other than value-initialization"),
            None if fill => return malformed("short array initializer list without a filler"),
            _ => {}
        }
        // Without padding or potential self-reads, zero-filling first and then
        // storing each explicit element is the required initialization.
        let aliased = self.can_aliased_read_occur(&place, inits);
        let dense = fill && !aliased && self.dense_bits(ty).is_some();
        if dense {
            self.emit(Stmt::ZeroInit(place.clone(), ty.clone()));
        }
        let idx = self.new_temp(Ty::I64);
        let at = |fl: &mut Self, i: u64| {
            let k = i128::from(i);
            fl.emit(Stmt::Assign(
                Place::local(idx),
                Ty::I64,
                Expr::ConstInt(Width::W64, Sign::Signed, false, k),
            ));
            place.clone().with(Proj::Index(elem.clone(), idx))
        };
        for (i, init) in (0u64..).zip(inits) {
            if dense && matches!(init.kind, RawExprKind::ImplicitValueInit) {
                continue;
            }
            let ep = at(self, i);
            self.init_into(ep, elem, init)?;
        }
        if fill && !dense {
            for i in explicit..len {
                let ep = at(self, i);
                self.emit(Stmt::ZeroInit(ep, elem.clone()));
            }
        }
        Ok(())
    }

    /// Hoists a function-local `static const` object to the start of the
    /// body. It is constant-initialized and never written (const, and its
    /// address never escapes), so a per-call copy initialized on entry is
    /// observationally equivalent to the single static object.
    pub(super) fn hoist_static_const(&mut self, s: &RawStmt) -> Result<()> {
        let RawStmt::Decl { var_id, name, ty, init, is_ref, .. } = s else {
            return malformed("internal: hoist_static_const on a non-declaration");
        };
        if *is_ref {
            return unsupported(format!("static local reference `{name}`"));
        }
        if raw_type_has_mutable(ty, self.shared.mutable_records) {
            return unsupported(format!("static local `{name}` has a `mutable` subobject"));
        }
        if self.written_vars.contains(var_id) {
            return unsupported(format!("static local `{name}` is modified"));
        }
        if self.escaped.contains(var_id) {
            return unsupported(format!("address of static local `{name}` escapes"));
        }
        let init = match init {
            Some(i) if is_constant_init(i) => i,
            _ => {
                return unsupported(format!("static local `{name}` without a constant initializer"))
            }
        };
        let lt = self.ty(ty)?;
        if lt == Ty::Void {
            return malformed(format!("local `{name}` of void type"));
        }
        self.locals.push(LocalDecl { ty: lt.clone(), is_param: false, debug_name: name.clone() });
        let l = self.locals.len() - 1;
        if self.var_map.insert(*var_id, l).is_some() {
            return malformed(format!("local #{var_id} declared twice"));
        }
        self.emit(Stmt::StorageLive(l));
        self.begin_full_expr(init)?;
        self.init_into(Place::local(l), &lt, init)?;
        self.end_full_expr()
    }

    /// Lowers call arguments for parameters `offset..` of `sym`, binding
    /// reference parameters to the addresses of their glvalue arguments.
    pub(super) fn call_args(
        &mut self,
        sym: &str,
        args: &[RawExpr],
        param_is_ref: &[bool],
        offset: usize,
    ) -> Result<Vec<Expr>> {
        let (params, is_variadic) = {
            let s = self.shared.sig(sym)?;
            (s.params.clone(), s.is_variadic)
        };
        if is_variadic {
            return unsupported(format!("call to variadic function `{sym}`"));
        }
        if params.len() != args.len() + offset {
            return malformed(format!(
                "call to `{sym}` with {} arguments, expected {}",
                args.len() + offset,
                params.len()
            ));
        }
        let mut vals = Vec::with_capacity(args.len());
        for (i, (a, pt)) in args.iter().zip(&params[offset..]).enumerate() {
            if param_is_ref.get(i).copied().unwrap_or(false) {
                let (p, aty) = self.place(a)?;
                if pt.pointee() != Some(&aty) {
                    return malformed(format!(
                        "reference argument of type {aty:?} bound to parameter {pt:?}"
                    ));
                }
                vals.push(Expr::AddrOf(p, pt.clone()));
            } else {
                let v = self.rvalue(a)?;
                expect_same("call argument", &self.ty(&a.ty)?, pt)?;
                vals.push(v);
            }
        }
        Ok(vals)
    }

    pub(super) fn ctor_inits(&mut self, inits: &[RawCtorInit]) -> Result<()> {
        let this_ty = self.this_ty()?;
        for ci in inits {
            match ci {
                RawCtorInit::Field { record_id, field_idx, init } => {
                    self.begin_full_expr(init)?;
                    let base = Place::local(1).with(Proj::Deref);
                    let (fp, fty) = self.field_place(base, record_id, *field_idx)?;
                    if matches!(fp.projs.last(), Some(Proj::Bitfield(..))) {
                        let v = self.rvalue(init)?;
                        expect_same("bit-field initializer", &self.ty(&init.ty)?, &fty)?;
                        self.emit(Stmt::Assign(fp, fty, v));
                    } else {
                        self.init_into(fp, &fty, init)?;
                    }
                    self.end_full_expr()?;
                }
                RawCtorInit::Base { record_id, offset_bytes, init } => {
                    if *offset_bytes != 0 {
                        return unsupported(format!("base `{record_id}` at a non-zero offset"));
                    }
                    self.begin_full_expr(init)?;
                    let bty = Ty::Record(record_id.clone());
                    let addr = Expr::PtrCast(
                        ptr_to(&bty),
                        Box::new(Expr::ReadPlace(Place::local(1), this_ty.clone())),
                    );
                    let (bp, _) = self.place_of_ptr(addr, &ptr_to(&bty))?;
                    self.init_into(bp, &bty, init)?;
                    self.end_full_expr()?;
                }
                RawCtorInit::Unsupported { desc } => {
                    return unsupported(format!("constructor initializer: {desc}"))
                }
            }
        }
        Ok(())
    }
}
