// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Temporary materialization, aggregate init, and initializer-list lowering.

use super::{
    policy::{bound_dtor, checked_dtor, expect_same},
    *,
};
use crate::{
    error::{malformed, unsupported, LowerError, Result},
    ir::{Expr, Place, Proj, Stmt, Terminator, Ty},
    raw::{BinaryOp, CastKind, RawExpr, RawExprKind},
    ssenf::{children, Ssenf},
};

impl<'s, 'a> FnLower<'s, 'a> {
    /// Creates a temporary initialized by the prvalue `sub`. Unless its
    /// lifetime is extended to the enclosing scope, it dies at the end of the
    /// full-expression.
    pub(super) fn materialize_temp(
        &mut self,
        sub: &RawExpr,
        lifetime_extended: bool,
        mt_dtor: Option<&str>,
    ) -> Result<(Place, Ty)> {
        let ty = self.ty(&sub.ty)?;
        let ty_dtor = self.ty_dtor(&ty)?;
        let dtor = match mt_dtor.or_else(|| bound_dtor(sub)) {
            Some(d) => Some(checked_dtor(d)?),
            None => ty_dtor,
        };
        if self.cond_depth > 0 && (dtor.is_some() || lifetime_extended) {
            return unsupported(if lifetime_extended {
                "conditionally evaluated lifetime-extended C++ temporary"
            } else {
                "conditionally evaluated C++ temporary with a destructor"
            });
        }
        let t = self.new_temp(ty.clone());
        if self.cond_depth > 0 {
            let entry_bb = self.fe_entry_bb.ok_or_else(|| LowerError::Malformed {
                detail: "internal: conditional temporary outside a full-expression".into(),
            })?;
            self.blocks[entry_bb].0.push(Stmt::StorageLive(t));
        } else {
            self.emit(Stmt::StorageLive(t));
        }
        self.init_into(Place::local(t), &ty, sub)?;
        if lifetime_extended {
            self.register(t, dtor);
        } else {
            self.fe_temps.push((t, dtor));
        }
        Ok((Place::local(t), ty))
    }

    /// A prvalue of class type used as a value: a temporary that dies at the
    /// end of the full-expression.
    pub(super) fn temp_value(&mut self, e: &RawExpr, ty: &Ty) -> Result<Expr> {
        self.require_copyable_value(ty)?;
        let (p, _) = self.materialize_temp(e, false, None)?;
        Ok(Expr::ReadPlace(p, ty.clone()))
    }

    /// Initializes the object at `place` (of type `ty`) from `e`.
    pub(super) fn init_into(&mut self, place: Place, ty: &Ty, e: &RawExpr) -> Result<()> {
        match &e.kind {
            // A bound temporary that directly initializes an object is elided
            // into it (C++17 guaranteed copy elision); the object's own
            // lifetime owns the destructor.
            RawExprKind::Paren { sub }
            | RawExprKind::ExprWithCleanups { sub }
            | RawExprKind::BindTemporary { sub, .. } => self.init_into(place, ty, sub),
            RawExprKind::Cast { kind: CastKind::Noop | CastKind::ConstructorConversion, sub }
                if !e.is_lvalue && matches!(ty, Ty::Record(_)) =>
            {
                self.init_into(place, ty, sub)
            }
            RawExprKind::Binary { op: BinaryOp::Comma, lhs, rhs, .. }
                if self.shared.cxx
                    && !e.is_lvalue
                    && matches!(ty, Ty::Record(_) | Ty::Array(..)) =>
            {
                self.discard(lhs)?;
                self.init_into(place, ty, rhs)
            }
            RawExprKind::Conditional { cond, then_expr, else_expr }
                if self.shared.cxx
                    && !e.is_lvalue
                    && matches!(ty, Ty::Record(_) | Ty::Array(..)) =>
            {
                let (tb, fb, join) = (self.new_block(), self.new_block(), self.new_block());
                self.lower_branch(cond, tb, fb)?;
                for (bb, arm) in [(tb, then_expr), (fb, else_expr)] {
                    self.cur = bb;
                    self.cond_depth += 1;
                    expect_same("conditional initializer arm", &self.ty(&arm.ty)?, ty)?;
                    self.init_into(place.clone(), ty, arm)?;
                    self.cond_depth -= 1;
                    self.terminate(Terminator::Goto(join))?;
                }
                self.cur = join;
                Ok(())
            }
            RawExprKind::Construct { .. } => self.construct_into(place, ty, e),
            RawExprKind::InitList { .. } => self.init_list_into(place, ty, e),
            RawExprKind::CompoundLiteral { init, is_file_scope: false } if !e.is_lvalue => {
                self.init_into(place, ty, init)
            }
            RawExprKind::ImplicitValueInit => {
                self.emit(Stmt::ZeroInit(place, ty.clone()));
                Ok(())
            }
            _ => {
                self.require_copyable_value(ty)?;
                let v = self.rvalue(e)?;
                expect_same("initializer", &self.ty(&e.ty)?, ty)?;
                self.emit(Stmt::Assign(place, ty.clone(), v));
                Ok(())
            }
        }
    }

    pub(super) fn construct_into(&mut self, place: Place, ty: &Ty, e: &RawExpr) -> Result<()> {
        let RawExprKind::Construct {
            ctor_symbol,
            args,
            param_is_ref,
            is_trivial,
            is_copy_or_move,
            is_default,
            zero_init,
            is_array_construct,
            is_complete,
            ..
        } = &e.kind
        else {
            return malformed("internal: construct_into on a non-construct");
        };
        if *is_array_construct || !*is_complete {
            return unsupported(format!(
                "constructor `{ctor_symbol}` for an array element, base, or delegation"
            ));
        }
        if *is_trivial {
            if args.is_empty() || *is_default {
                if *zero_init {
                    self.emit(Stmt::ZeroInit(place, ty.clone()));
                }
                return Ok(());
            }
            if *is_copy_or_move && args.len() == 1 {
                let (sp, sty) = self.place(&args[0])?;
                expect_same("trivial copy", &sty, ty)?;
                self.emit(Stmt::Assign(place, ty.clone(), Expr::ReadPlace(sp, sty)));
                return Ok(());
            }
            return unsupported(format!("trivial constructor `{ctor_symbol}` with arguments"));
        }
        if *zero_init {
            // Value-initialization zero-fills before the constructor runs.
            self.emit(Stmt::ZeroInit(place.clone(), ty.clone()));
        }
        let this_ty = match self.shared.sig(ctor_symbol)?.params.first() {
            Some(t) => t.clone(),
            None => return malformed(format!("constructor `{ctor_symbol}` without `this`")),
        };
        let mut vals = vec![Expr::AddrOf(place, this_ty)];
        vals.extend(self.call_args(ctor_symbol, args, param_is_ref, 1)?);
        let next = self.new_block();
        self.terminate(Terminator::Call(ctor_symbol.clone(), vals, None, next))?;
        self.cur = next;
        Ok(())
    }

    fn is_escaped_local(&self, local: usize) -> bool {
        self.var_map.iter().any(|(vid, &lid)| lid == local && self.escaped.contains(vid))
    }

    fn expr_mentions_local(&self, e: &RawExpr, local: usize) -> bool {
        if let RawExprKind::VarRef { var_id, is_param, param_idx, .. } = &e.kind {
            let mapped = if *is_param {
                param_idx.map(|i| (i as usize) + 1)
            } else {
                self.var_map.get(var_id).copied()
            };
            if mapped == Some(local) {
                return true;
            }
        }
        children(e).into_iter().any(|c| self.expr_mentions_local(c, local))
    }

    /// True if evaluating `inits` might read `place` before `place` is
    /// initialized (e.g. `struct S s = { s.y };` or `int a[3] = { 1, a[2] };`).
    pub(super) fn can_aliased_read_occur(&self, place: &Place, inits: &[RawExpr]) -> bool {
        if inits.iter().all(|i| matches!(i.kind, RawExprKind::ImplicitValueInit)) {
            return false;
        }
        if inits.iter().any(|i| self.expr_mentions_local(i, place.base)) {
            return true;
        }
        if !place.projs.is_empty() || self.is_escaped_local(place.base) {
            return inits.iter().any(|i| {
                Ssenf::new(&self.escaped)
                    .check_full_expr(i)
                    .map_or(true, |fp| fp.mem_reads || fp.calls > 0)
            });
        }
        false
    }

    pub(super) fn init_list_into(&mut self, place: Place, ty: &Ty, e: &RawExpr) -> Result<()> {
        let RawExprKind::InitList { inits, is_transparent, has_union_field, array_filler } =
            &e.kind
        else {
            return malformed("internal: init_list_into on a non-initializer-list");
        };
        if *is_transparent && inits.len() == 1 {
            return self.init_into(place, ty, &inits[0]);
        }
        let rid = match ty {
            Ty::Record(r) => r.clone(),
            Ty::Array(elem, len) if !*has_union_field => {
                return self.array_init_into(place, ty, elem, *len, inits, array_filler.as_deref())
            }
            _ => return unsupported(format!("initializer list for {ty:?}")),
        };
        if *has_union_field || array_filler.is_some() {
            return unsupported(format!("initializer list for `{rid}` (union or array filler)"));
        };
        let rec = self.record_def(&rid)?;
        if rec.is_union {
            return unsupported(format!("initializer list for union `{rid}`"));
        }
        // Unnamed bit-fields are padding and take no initializer.
        let named: Vec<u32> = (0..rec.fields.len() as u32)
            .filter(|i| {
                let f = &rec.fields[*i as usize];
                !(f.name.is_empty() && f.bit_width.is_some())
            })
            .collect();
        if named.len() != inits.len() {
            return malformed(format!(
                "initializer list for `{rid}` has {} elements for {} members",
                inits.len(),
                named.len()
            ));
        }
        let any_implicit = inits.iter().any(|i| matches!(i.kind, RawExprKind::ImplicitValueInit));
        let aliased = self.can_aliased_read_occur(&place, inits);
        let is_dense = self.dense_bits(ty) == Some(rec.size_bytes * 8);
        if any_implicit && aliased {
            if !is_dense {
                return unsupported("self-referential partial initializer on padded record");
            }
            if rec.fields.iter().any(|f| f.bit_width.is_some()) {
                return unsupported("self-referential partial initializer on bit-field record");
            }
        }
        let dense = any_implicit && !aliased && is_dense;
        if dense {
            self.emit(Stmt::ZeroInit(place.clone(), ty.clone()));
        }
        for (idx, init) in named.into_iter().zip(inits) {
            if dense && matches!(init.kind, RawExprKind::ImplicitValueInit) {
                continue;
            }
            let (fp, fty) = self.field_place(place.clone(), &rid, idx)?;
            if matches!(fp.projs.last(), Some(Proj::Bitfield(..))) {
                let v = self.rvalue(init)?;
                expect_same("bit-field initializer", &self.ty(&init.ty)?, &fty)?;
                self.emit(Stmt::Assign(fp, fty, v));
            } else {
                self.init_into(fp, &fty, init)?;
            }
        }
        Ok(())
    }
}
