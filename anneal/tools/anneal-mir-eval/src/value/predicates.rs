// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Enum discriminant helpers and MIR type predicates.

use alloc::collections::BTreeSet;

use super::Val;
use crate::ir::{EnumTagRepr, EnumTy, IntTy, IntWidth, Mutability, Ty};

/// Recover discriminant bits from raw tag bits following `rustc`'s
/// `TagEncoding::Direct` sign/zero-extension rule.
pub const fn tag_bits_to_discr_bits(tag: IntTy, discr_width: IntWidth, raw_tag: u128) -> u128 {
    let masked_tag = raw_tag & tag.width.mask();
    let extended = if tag.signed {
        let shift = 128 - tag.width.bits();
        (((masked_tag << shift) as i128) >> shift) as u128
    } else {
        masked_tag
    };
    extended & discr_width.mask()
}

/// Check `Trusted.MirSemantics.enumAdmitted` invariants on a fieldless enum
/// descriptor.
pub fn enum_admitted(ety: &EnumTy) -> bool {
    if ety.discriminants.is_empty() {
        return false;
    }
    if u64::try_from(ety.discriminants.len()).unwrap_or(u64::MAX) >= (1u64 << 32) {
        return false;
    }
    let discr_mask = ety.discr_width.mask();
    let mut seen = BTreeSet::new();
    for &d in &ety.discriminants {
        if d > discr_mask || !seen.insert(d) {
            return false;
        }
    }
    match ety.tag_repr {
        EnumTagRepr::ZeroSized => ety.discriminants.len() == 1,
        EnumTagRepr::Scalar(tag) => ety
            .discriminants
            .iter()
            .all(|&d| tag_bits_to_discr_bits(tag, ety.discr_width, d & tag.width.mask()) == d),
    }
}

/// Whether `ety` is an admitted 1-variant 0-byte ZST enum.
pub fn is_zst_enum_ty(ety: &EnumTy) -> bool {
    matches!(ety.tag_repr, EnumTagRepr::ZeroSized) && enum_admitted(ety)
}

/// Resolve a discriminant bit pattern to its 0-based declaration variant index.
pub fn find_discr_variant(discr_bits: u128, discriminants: &[u128]) -> Option<usize> {
    discriminants.iter().position(|&d| d == discr_bits)
}

/// Whether `bits` is a valid Unicode scalar value (`0x0000..=0xD7FF` or
/// `0xE000..=0x10FFFF`).
pub const fn is_unicode_scalar(bits: u128) -> bool {
    bits <= 0x10_FFFF && !(0xD800 <= bits && bits <= 0xDFFF)
}

/// Intrinsic well-formed Profile v1 type of a runtime [`Val`] (`Val.ty?`).
pub fn val_ty(val: &Val) -> Option<Ty> {
    match val {
        Val::Scalar(sv) => sv.wf().then_some(Ty::Int(IntTy { width: sv.width, signed: sv.signed })),
        Val::Bool(_) => Some(Ty::Bool),
        Val::Char(_) => Some(Ty::Char),
        Val::Ordering(_) => Some(Ty::Ordering),
        Val::Unit => Some(Ty::Unit),
        Val::EnumVal { ty, variant } => {
            (enum_admitted(ty) && *variant < ty.discriminants.len()).then(|| Ty::Enum(ty.clone()))
        }
        Val::Tuple(fields) if fields.len() == 2 => match (&fields[0], &fields[1]) {
            (Val::Scalar(sv), Val::Bool(_)) if sv.wf() => {
                Some(Ty::OverflowPair(IntTy { width: sv.width, signed: sv.signed }))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Check that runtime value `val` is a well-formed instance of `ty`,
/// matching `Trusted.MirSemantics.checkVal` (Profile v1) and `checkValV2`
/// (Profile v2).
pub fn check_val(val: &Val, ty: &Ty, enable_profile_v2: bool) -> bool {
    if !enable_profile_v2 {
        return val_ty(val).is_some_and(|inferred| inferred.structural_eq(ty));
    }
    match (val, ty) {
        (Val::Scalar(sv), Ty::Int(ity)) => {
            sv.wf() && sv.width == ity.width && sv.signed == ity.signed
        }
        (Val::Bool(_), Ty::Bool)
        | (Val::Char(_), Ty::Char)
        | (Val::Ordering(_), Ty::Ordering)
        | (Val::Unit, Ty::Unit) => true,
        (Val::EnumVal { ty: v_ety, variant }, Ty::Enum(t_ety)) => {
            v_ety == t_ety && enum_admitted(v_ety) && *variant < v_ety.discriminants.len()
        }
        (Val::Ptr(p), Ty::RawPtr { pointee, .. } | Ty::Ref { pointee, .. }) => {
            !pointee.is_unsized() && p.width == IntWidth::Isize
        }
        (Val::SlicePtr { ptr, .. }, Ty::Ref { mutability: Mutability::Shared, pointee })
            if **pointee == Ty::Str =>
        {
            ptr.width == IntWidth::Isize
        }
        (Val::SlicePtr { ptr, .. }, Ty::RawPtr { pointee, .. } | Ty::Ref { pointee, .. }) => {
            matches!(pointee.as_ref(), Ty::Slice { .. }) && ptr.width == IntWidth::Isize
        }
        (Val::RangeTo(_), Ty::RangeTo { elem }) | (Val::RangeFrom(_), Ty::RangeFrom { elem }) => {
            elem.is_usize()
        }
        (Val::Tuple(vals), Ty::Tuple { fields }) if vals.len() == fields.len() => {
            vals.iter().zip(fields.iter()).all(|(v, elem_ty)| check_val(v, elem_ty, true))
        }
        (Val::Tuple(vals), Ty::OverflowPair(ity)) if vals.len() == 2 => {
            check_val(&vals[0], &Ty::Int(*ity), true) && check_val(&vals[1], &Ty::Bool, true)
        }
        (Val::OptionVal(None), Ty::Option { .. }) => true,
        (Val::OptionVal(Some(inner)), Ty::Option { elem }) => check_val(inner, elem, true),
        _ => false,
    }
}

/// Check whether `args` matches `param_tys` pairwise under [`check_val`].
pub fn check_args_match(args: &[Val], param_tys: &[Ty], enable_profile_v2: bool) -> bool {
    args.len() == param_tys.len()
        && args.iter().zip(param_tys.iter()).all(|(v, ty)| check_val(v, ty, enable_profile_v2))
}

/// Whether `ty` belongs to the Profile v1 local type fragment, matching
/// `Trusted.MirSemantics.isSupportedScalarOrUnitTy`.
pub fn is_supported_v1_local_ty(ty: &Ty) -> bool {
    match ty {
        Ty::Bool | Ty::Int(_) | Ty::Char | Ty::Ordering | Ty::Unit | Ty::Never => true,
        Ty::Enum(ety) => enum_admitted(ety),
        Ty::OverflowPair(_) => true,
        Ty::Tuple { .. } => ty.as_overflow_pair().is_some(),
        _ => false,
    }
}

/// Whether `ty` belongs to the Profile v2 local type fragment, matching
/// `Trusted.MirSemantics.isSupportedV2LocalTy`.
pub fn is_supported_v2_local_ty(ty: &Ty) -> bool {
    match ty {
        Ty::Bool | Ty::Int(_) | Ty::Char | Ty::Ordering | Ty::Unit | Ty::Never => true,
        Ty::Enum(ety) => enum_admitted(ety),
        Ty::OverflowPair(_) => true,
        Ty::Tuple { fields } => fields.iter().all(is_supported_v2_local_ty),
        Ty::Ref { mutability: Mutability::Shared, pointee } if **pointee == Ty::Str => true,
        Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. } => match pointee.as_ref() {
            Ty::Slice { elem } => matches!(elem.as_ref(), Ty::Int(_)),
            other => other.as_overflow_pair().is_none() && is_supported_v1_local_ty(other),
        },
        Ty::RangeTo { elem } | Ty::RangeFrom { elem } => elem.is_usize(),
        Ty::Option { elem } => {
            is_supported_v2_local_ty(elem) && is_option_payload_supported_v2(elem)
        }
        _ => false,
    }
}

/// Whether `inner` has a verified `rustc` layout inside `Option<inner>`,
/// matching `Trusted.MirSemantics.isOptionPayloadSupportedV2` (the `()`,
/// `bool`, and reference niche cases, plus niche-free integer and raw pointer
/// payloads). Nested options fail closed.
pub fn is_option_payload_supported_v2(inner: &Ty) -> bool {
    matches!(inner, Ty::Unit | Ty::Bool | Ty::Ref { .. } | Ty::Int(_) | Ty::RawPtr { .. })
}

/// Whether `ty` is executable in locals under the selected profile.
pub fn is_supported_local_ty(ty: &Ty, enable_profile_v2: bool) -> bool {
    if enable_profile_v2 { is_supported_v2_local_ty(ty) } else { is_supported_v1_local_ty(ty) }
}

/// Whether `ty` is primitive-readable (`bool`, `int`, `char`, overflow pair).
/// Notice `Enum` and `Ordering` are NOT primitive-readable.
pub fn is_primitive_readable_ty(ty: &Ty) -> bool {
    matches!(ty, Ty::Bool | Ty::Int(_) | Ty::Char) || ty.as_overflow_pair().is_some()
}

/// Whether `ty` is an integer-like source for `CastKind::IntToInt`.
pub fn is_int_like_ty(ty: &Ty) -> bool {
    matches!(ty, Ty::Bool | Ty::Int(_) | Ty::Char)
}
