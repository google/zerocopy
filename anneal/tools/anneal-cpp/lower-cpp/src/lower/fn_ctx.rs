// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Core CFG builder, scope stack, cleanup, and record helpers on [`FnLower`].

use super::{
    policy::{checked_dtor, lower_ty, ptr_to},
    *,
};
use crate::{
    error::{malformed, unsupported, Result},
    ir::{Expr, Place, Proj, RecordDef, Sign, Stmt, Terminator, Ty},
    raw::{RawExpr, RawType},
    ssenf::Ssenf,
};

impl<'s, 'a> FnLower<'s, 'a> {
    pub(super) fn ty(&mut self, t: &RawType) -> Result<Ty> {
        lower_ty(t, &mut self.shared.used_records)
    }

    pub(super) fn new_block(&mut self) -> usize {
        self.blocks.push((Vec::new(), None));
        self.blocks.len() - 1
    }

    pub(super) fn emit(&mut self, s: Stmt) {
        self.blocks[self.cur].0.push(s);
    }

    pub(super) fn terminate(&mut self, t: Terminator) -> Result<()> {
        let slot = &mut self.blocks[self.cur].1;
        if slot.is_some() {
            return malformed(format!("internal: block bb{} terminated twice", self.cur));
        }
        *slot = Some(t);
        Ok(())
    }

    /// Terminates the current block with a jump and continues in a fresh,
    /// unreachable block (pruned later).
    pub(super) fn jump(&mut self, t: Terminator) -> Result<()> {
        self.terminate(t)?;
        self.cur = self.new_block();
        Ok(())
    }

    pub(super) fn new_temp(&mut self, ty: Ty) -> usize {
        self.temp_counter += 1;
        self.locals.push(LocalDecl {
            ty,
            is_param: false,
            debug_name: format!("tmp{}", self.temp_counter),
        });
        self.locals.len() - 1
    }

    pub(super) fn materialize(&mut self, ty: Ty, e: Expr) -> usize {
        let t = self.new_temp(ty.clone());
        self.emit(Stmt::Assign(Place::local(t), ty, e));
        t
    }

    pub(super) fn record_field(&mut self, rid: &str, idx: u32, name: &str) -> Result<Ty> {
        let rec = match self.shared.records.get(rid) {
            None => return malformed(format!("unknown record `{rid}`")),
            Some(Err(e)) => return Err(e.clone()),
            Some(Ok((r, _))) => r,
        };
        let f = match rec.fields.get(idx as usize) {
            None => return malformed(format!("record `{rid}` has no field #{idx}")),
            Some(f) => f,
        };
        if f.name != name {
            return malformed(format!("record `{rid}` field #{idx} is `{}`, not `{name}`", f.name));
        }
        if f.bit_width.is_some() {
            return unsupported(format!("bit-field access `{rid}.{name}`"));
        }
        self.shared.used_records.insert(rid.to_owned());
        Ok(f.ty.clone())
    }

    pub(super) fn ssenf(&self, e: &RawExpr) -> Result<()> {
        Ssenf::new(&self.escaped).check_full_expr(e).map(|_| ())
    }

    // --------------------- C++ objects and lifetimes ---------------------

    pub(super) fn record_def(&mut self, rid: &str) -> Result<RecordDef> {
        match self.shared.records.get(rid) {
            None => malformed(format!("unknown record `{rid}`")),
            Some(Err(e)) => Err(e.clone()),
            Some(Ok((r, _))) => {
                self.shared.used_records.insert(rid.to_owned());
                Ok(r.clone())
            }
        }
    }

    pub(super) fn record_dtor(&self, rid: &str) -> Result<Option<String>> {
        match self.shared.record_dtors.get(rid) {
            Some(Some(d)) => Ok(Some(checked_dtor(d)?)),
            _ => Ok(None),
        }
    }

    /// Returns the non-trivial destructor symbol for `ty` if `ty` is a record,
    /// or fails closed if `ty` is an array (possibly nested) whose elements
    /// require non-trivial destruction.
    pub(super) fn ty_dtor(&self, ty: &Ty) -> Result<Option<String>> {
        match ty {
            Ty::Record(rid) => self.record_dtor(rid),
            Ty::Array(elem, _) => {
                if self.ty_dtor(elem)?.is_some() {
                    return unsupported("array of non-trivially-destructible class");
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    /// Rejects bitwise value copies (`Stmt::Assign`) of records (or arrays of
    /// records) that are non-trivially copyable, have non-trivial destructors,
    /// or have address-dependent constructors.
    pub(super) fn require_copyable_value(&self, ty: &Ty) -> Result<()> {
        match ty {
            Ty::Record(rid) if self.shared.not_copyable.contains(rid) => unsupported(format!(
                "by-value copy of record `{rid}` that is not trivially copyable or has an address-dependent constructor"
            )),
            Ty::Array(elem, _) => self.require_copyable_value(elem),
            _ => Ok(()),
        }
    }

    /// The place of field `idx` of the record object at `base`; bit-fields
    /// become a final `Bitfield` projection.
    pub(super) fn field_place(&mut self, base: Place, rid: &str, idx: u32) -> Result<(Place, Ty)> {
        let rec = self.record_def(rid)?;
        let f = match rec.fields.get(idx as usize) {
            Some(f) => f.clone(),
            None => return malformed(format!("record `{rid}` has no field #{idx}")),
        };
        match f.bit_width {
            None => Ok((base.with(Proj::Field(rid.to_owned(), idx, f.ty.clone())), f.ty)),
            Some(w) => match f.ty {
                Ty::Int(_, sign, _) => Ok((
                    base.with(Proj::Bitfield(
                        rid.to_owned(),
                        idx,
                        f.offset_bits,
                        w,
                        sign == Sign::Signed,
                    )),
                    f.ty,
                )),
                _ => unsupported(format!("non-integer bit-field `{rid}.{}`", f.name)),
            },
        }
    }

    /// Size in bits of `ty` if every bit belongs to some scalar value (no
    /// padding), so zero-filling it first and then initializing each member
    /// is exactly C++ aggregate initialization.
    pub(super) fn dense_bits(&mut self, ty: &Ty) -> Option<u64> {
        match ty {
            Ty::Void => None,
            Ty::Bool => Some(8),
            Ty::Int(w, ..) => Some(u64::from(w.bits())),
            Ty::Ptr(..) => Some(64),
            Ty::Array(e, n) => self.dense_bits(e).map(|b| b * n),
            Ty::Record(rid) => {
                let rec = self.record_def(rid).ok()?;
                if rec.is_union {
                    return None;
                }
                let mut spans = Vec::with_capacity(rec.fields.len());
                for f in &rec.fields {
                    let len = match f.bit_width {
                        Some(_) if f.name.is_empty() => continue,
                        Some(w) => w,
                        None => self.dense_bits(&f.ty)?,
                    };
                    spans.push((f.offset_bits, f.offset_bits + len));
                }
                spans.sort_unstable();
                let mut end = 0;
                for (start, stop) in spans {
                    if start != end {
                        return None;
                    }
                    end = stop;
                }
                (end == rec.size_bytes * 8).then_some(end)
            }
        }
    }

    pub(super) fn emit_dtor_call(&mut self, this_arg: Expr, dtor: &str) -> Result<()> {
        let next = self.new_block();
        self.terminate(Terminator::Call(dtor.to_owned(), vec![this_arg], None, next))?;
        self.cur = next;
        Ok(())
    }

    /// Ends the lifetimes of `entries` in reverse declaration order: each
    /// object's destructor (if any) runs, then its storage dies.
    pub(super) fn cleanup(&mut self, entries: Vec<(usize, Option<String>)>) -> Result<()> {
        for (l, dtor) in entries.into_iter().rev() {
            if let Some(d) = dtor {
                let ty = self.locals[l].ty.clone();
                self.emit_dtor_call(Expr::AddrOf(Place::local(l), ptr_to(&ty)), &d)?;
            }
            self.emit(Stmt::StorageDead(l));
        }
        Ok(())
    }

    /// Cleans up (without closing) every open scope at index `depth` or
    /// deeper, innermost first.
    pub(super) fn cleanup_scopes_from(&mut self, depth: usize) -> Result<()> {
        let scopes: Vec<_> = self.scopes[depth..].iter().rev().cloned().collect();
        for s in scopes {
            self.cleanup(s)?;
        }
        Ok(())
    }

    /// Starts lowering a full-expression, recording its dominating entry block
    /// and running the SSENF gate.
    pub(super) fn begin_full_expr(&mut self, e: &RawExpr) -> Result<()> {
        self.fe_entry_bb = Some(self.cur);
        self.ssenf(e)
    }

    /// End of a full-expression: its temporaries are destroyed in reverse
    /// order of construction.
    pub(super) fn end_full_expr(&mut self) -> Result<()> {
        self.fe_entry_bb = None;
        let temps = std::mem::take(&mut self.fe_temps);
        self.cleanup(temps)
    }

    /// A condition ends in a branch, so its temporaries could not be cleaned
    /// up on a single path; Rung 1 rejects them.
    pub(super) fn no_cond_temps(&mut self) -> Result<()> {
        self.fe_entry_bb = None;
        if self.fe_temps.is_empty() {
            Ok(())
        } else {
            unsupported("C++ temporary in a condition")
        }
    }

    pub(super) fn push_scope(&mut self) {
        self.scopes.push(Vec::new());
        self.scope_ids.push(self.next_scope_id);
        self.next_scope_id += 1;
    }

    pub(super) fn pop_scope(&mut self) -> Vec<(usize, Option<String>)> {
        self.scope_ids.pop();
        self.scopes.pop().expect("scope pushed by push_scope")
    }

    pub(super) fn register(&mut self, l: usize, dtor: Option<String>) {
        if let Some(s) = self.scopes.last_mut() {
            s.push((l, dtor));
        }
    }

    pub(super) fn epilogue(&mut self) -> Result<()> {
        for (arg, d) in self.dtor_epilogue.clone() {
            self.emit_dtor_call(arg, &d)?;
        }
        Ok(())
    }
}
