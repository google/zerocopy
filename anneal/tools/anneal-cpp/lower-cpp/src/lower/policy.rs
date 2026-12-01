// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Admission policy, type lowering, and ABI witness verification.

use std::collections::{BTreeSet, HashSet};

use crate::{
    error::{malformed, unsupported, LowerError, Result},
    ir::{Expr, FieldDecl, LangPolicy, RecordDef, Sign, SignedOverflowMode, Ty, Width},
    raw::{CastKind, RawExpr, RawExprKind, RawFunction, RawLangPolicy, RawPassing, RawType},
};

/// Enforces the admission policy on the sealed `LangOptions`: Rung-0 C11, or
/// Rung-1 C++ (`-std=c++17`/`c++20`) without exceptions.
pub fn check_policy(lp: &RawLangPolicy) -> Result<LangPolicy> {
    let reject = |detail: String| Err(LowerError::UnsupportedLangPolicy { detail });
    if lp.exceptions_enabled {
        return reject(
            "exceptions are enabled (-fexceptions); Rungs 0 and 1 require -fno-exceptions".into(),
        );
    }
    if lp.fast_math {
        return reject("fast-math is enabled".into());
    }
    if lp.is_cplusplus {
        if !matches!(lp.lang_standard.as_str(), "c++17" | "c++20" | "gnu++17" | "gnu++20") {
            return reject(format!(
                "C++ dialect `{}` (Rung 1 admits C++17 and C++20)",
                lp.lang_standard
            ));
        }
    } else if !matches!(lp.lang_standard.as_str(), "c11" | "gnu11") {
        return reject(format!(
            "C dialect `{}` (Rung 0 admits C11: c11 or gnu11)",
            lp.lang_standard
        ));
    }
    if lp.pointer_width_bits != 64 {
        return reject(format!("pointer width {} (Rung 0 requires 64)", lp.pointer_width_bits));
    }
    let signed_overflow = match lp.signed_overflow.as_str() {
        "iso_ub" => SignedOverflowMode::IsoUB,
        "wrapv" => SignedOverflowMode::Wrapv,
        other => return reject(format!("signed overflow behavior `{other}`")),
    };
    Ok(LangPolicy {
        pointer_width_bits: lp.pointer_width_bits,
        char_is_signed: lp.char_is_signed,
        strict_aliasing: lp.strict_aliasing,
        signed_overflow,
        exceptions_off: true,
    })
}

pub fn lower_ty(t: &RawType, used: &mut BTreeSet<String>) -> Result<Ty> {
    Ok(match t {
        RawType::Void => Ty::Void,
        RawType::Bool => Ty::Bool,
        RawType::Int { bits, signed, is_char_like } => match Width::from_bits(*bits) {
            Some(w) => {
                Ty::Int(w, if *signed { Sign::Signed } else { Sign::Unsigned }, *is_char_like)
            }
            None => return unsupported(format!("{bits}-bit integer type")),
        },
        RawType::Ptr { pointee, is_const, is_restrict, may_alias } => {
            Ty::Ptr(Box::new(lower_ty(pointee, used)?), *is_const, *is_restrict, *may_alias)
        }
        RawType::Array { elem, len } => Ty::Array(Box::new(lower_ty(elem, used)?), *len),
        RawType::Record { id } => {
            used.insert(id.clone());
            Ty::Record(id.clone())
        }
        // C++ references are non-null pointers; every use dereferences them.
        RawType::Ref { pointee, is_const, may_alias, .. } => {
            Ty::Ptr(Box::new(lower_ty(pointee, used)?), *is_const, false, *may_alias)
        }
        // `std::nullptr_t` has the size and alignment of `void *`; reads of
        // it never access memory (see `FnLower::cast`).
        RawType::NullPtrT => Ty::Ptr(Box::new(Ty::Void), false, false, false),
        RawType::Unsupported { desc } => return unsupported(format!("type `{desc}`")),
    })
}

pub(super) fn ptr_to(ty: &Ty) -> Ty {
    Ty::Ptr(Box::new(ty.clone()), false, false, false)
}

/// The extractor marks destructors it cannot name with `<...>`.
pub(super) fn checked_dtor(sym: &str) -> Result<String> {
    if sym.starts_with('<') {
        return unsupported(format!("non-trivial destructor `{sym}` cannot be called"));
    }
    Ok(sym.to_owned())
}

/// The destructor of the temporary that `e` initializes, if it is bound.
pub(super) fn bound_dtor(e: &RawExpr) -> Option<&str> {
    match &e.kind {
        RawExprKind::Paren { sub } | RawExprKind::ExprWithCleanups { sub } => bound_dtor(sub),
        RawExprKind::Cast { kind: CastKind::Noop | CastKind::ConstructorConversion, sub }
            if !e.is_lvalue =>
        {
            bound_dtor(sub)
        }
        RawExprKind::BindTemporary { dtor_symbol, .. } => Some(dtor_symbol),
        _ => None,
    }
}

pub(super) fn passing_matches(ty: &Ty, p: &RawPassing) -> bool {
    match (ty, p) {
        (Ty::Void, RawPassing::Ignore) => true,
        (Ty::Int(w, ..), RawPassing::DirectInt { bits }) => u64::from(w.bits()) == *bits,
        (Ty::Int(w, ..), RawPassing::ExtendInt { bits }) => {
            u64::from(w.bits()) == *bits && w.bits() < 32
        }
        (Ty::Bool, RawPassing::ExtendInt { bits: 1 } | RawPassing::DirectInt { bits: 1 }) => true,
        (Ty::Ptr(..), RawPassing::DirectPtr) => true,
        _ => false,
    }
}

/// Cross-checks Clang CodeGen's ABI classification against the declared
/// signature: scalars must be passed directly in registers. C admits no
/// by-value aggregates; C++ admits by-value records only if they are
/// trivially copyable (`not_copyable` lists the others), because a call
/// copies the callee's `_0` into the caller's destination instead of
/// constructing the result in place.
pub fn check_abi(
    f: &RawFunction,
    params: &[Ty],
    ret: &Ty,
    cxx: bool,
    not_copyable: &HashSet<String>,
) -> Result<()> {
    let mismatch = |detail: String| Err(LowerError::AbiMismatch { detail });
    let w = &f.abi_witness;
    if w.cc != "c" {
        return mismatch(format!("`{}`: calling convention `{}`", f.symbol, w.cc));
    }
    for (i, t) in params.iter().chain(std::iter::once(ret)).enumerate() {
        // C++ passes trivially copyable records (spans, views, PODs) by value;
        // their CodeGen classification (coerced registers or memory) does not
        // change the by-value semantics, so it is not cross-checked.
        if let (true, Ty::Record(id)) = (cxx, t) {
            if not_copyable.contains(id) {
                return unsupported(format!(
                    "`{}`: by-value record `{id}` that is not trivially copyable or has an address-dependent constructor",
                    f.symbol
                ));
            }
            continue;
        }
        if matches!(t, Ty::Record(_) | Ty::Array(..)) {
            return unsupported(format!(
                "`{}`: by-value aggregate in signature position {i}",
                f.symbol
            ));
        }
    }
    if w.param_passing.len() != params.len() {
        return mismatch(format!(
            "`{}`: {} parameters but {} ABI classifications",
            f.symbol,
            params.len(),
            w.param_passing.len()
        ));
    }
    for (i, (t, p)) in params.iter().zip(&w.param_passing).enumerate() {
        if !passing_matches(t, p) && !(cxx && matches!(t, Ty::Record(_))) {
            return mismatch(format!(
                "`{}`: parameter {i} of type {t:?} classified as {p:?}",
                f.symbol
            ));
        }
    }
    if !passing_matches(ret, &w.return_passing) && !(cxx && matches!(ret, Ty::Record(_))) {
        return mismatch(format!(
            "`{}`: return type {ret:?} classified as {:?}",
            f.symbol, w.return_passing
        ));
    }
    Ok(())
}

pub(super) fn int_fits(v: i128, w: Width, s: Sign) -> bool {
    let bits = w.bits();
    match (s, bits) {
        (_, 128) => s == Sign::Signed || v >= 0,
        (Sign::Signed, b) => {
            let lim = 1i128 << (b - 1);
            v >= -lim && v < lim
        }
        (Sign::Unsigned, b) => v >= 0 && v < (1i128 << b),
    }
}

/// Inserts the C conversion from `from` to `to` (integer, bool, or identity).
pub(super) fn convert(e: Expr, from: &Ty, to: &Ty) -> Result<Expr> {
    if from == to {
        return Ok(e);
    }
    match (from, to) {
        (Ty::Int(fw, fs, _), Ty::Int(tw, ts, tc)) => {
            Ok(Expr::IntCast(*fw, *fs, *tw, *ts, *tc, Box::new(e)))
        }
        (Ty::Int(..), Ty::Bool) => Ok(Expr::IntToBool(Box::new(e))),
        (Ty::Bool, Ty::Int(w, s, _)) => Ok(Expr::BoolToInt(*w, *s, Box::new(e))),
        _ => unsupported(format!("implicit conversion from {from:?} to {to:?}")),
    }
}

pub(super) fn expect_same(what: &str, got: &Ty, want: &Ty) -> Result<()> {
    if got == want {
        Ok(())
    } else {
        malformed(format!("{what}: operand type {got:?} differs from expected {want:?}"))
    }
}

pub(super) fn lower_record(r: &crate::raw::RawRecord) -> Result<(RecordDef, BTreeSet<String>)> {
    if r.is_polymorphic {
        return unsupported(format!("polymorphic record `{}` (virtual dispatch is Rung 2)", r.id));
    }
    let mut used = BTreeSet::new();
    let mut fields = Vec::with_capacity(r.fields.len());
    for f in &r.fields {
        let ty = match lower_ty(&f.ty, &mut used) {
            Ok(t) => t,
            Err(e) => return unsupported(format!("record `{}` field `{}`: {e}", r.id, f.name)),
        };
        fields.push(FieldDecl {
            name: f.name.clone(),
            offset_bits: f.offset_bits,
            bit_width: f.bit_width,
            ty,
        });
    }
    Ok((
        RecordDef {
            record_id: r.id.clone(),
            is_union: r.is_union,
            size_bytes: r.size_bytes,
            align_bytes: r.align_bytes,
            fields,
        },
        used,
    ))
}
