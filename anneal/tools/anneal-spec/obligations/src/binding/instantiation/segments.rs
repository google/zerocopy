// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Comparing parsed path segments and their generic arguments.

use super::*;

pub(super) fn direct_args_match_segments(
    req_non_region: &[&CheckedArg],
    cen_segs: &[PathSegment],
    sel_segs: &[PathSegment],
    ctx: &MatchContext<'_>,
) -> bool {
    let Some(PathSegment::Ident { generic_args: sel_last_args, .. }) = sel_segs.last() else {
        return false;
    };
    let sel_method_args = non_region_args(sel_last_args);
    let has_impl = cen_segs.len() >= 2
        && matches!(
            cen_segs[cen_segs.len() - 2],
            PathSegment::ImplTrait { .. }
                | PathSegment::ImplInherent { .. }
                | PathSegment::QualifiedAs { .. }
        );
    if !has_impl {
        // Free function: `rustc` forbids default type/const parameters on `fn`
        // items, so non-region generic arguments align 1-for-1 with the
        // trailing `::<...>` on `selected_path`.
        return req_non_region.len() == sel_method_args.len()
            && req_non_region.iter().zip(&sel_method_args).all(|(r, s)| arg_compatible(r, s, ctx));
    }

    let m = sel_method_args.len();
    if req_non_region.len() < m {
        return false;
    }
    let impl_req_args = &req_non_region[..req_non_region.len() - m];
    for (req_m, sel_m) in req_non_region[req_non_region.len() - m..].iter().zip(&sel_method_args) {
        if !arg_compatible(req_m, sel_m, ctx) {
            return false;
        }
    }
    if impl_req_args.is_empty() {
        // Only the method itself had generic parameters; the enclosing `impl`
        // header must remain uninstantiated.
        return match (&cen_segs[cen_segs.len() - 2], &sel_segs[sel_segs.len() - 2]) {
            (
                PathSegment::ImplInherent { self_ty: cs },
                PathSegment::ImplInherent { self_ty: ss },
            ) => monomorphic_arg_eq(cs, ss),
            (
                PathSegment::ImplTrait { trait_args: cta, self_ty: cs, .. },
                PathSegment::ImplTrait { trait_args: sta, self_ty: ss, .. },
            )
            | (
                PathSegment::QualifiedAs { trait_args: cta, self_ty: cs, .. },
                PathSegment::QualifiedAs { trait_args: sta, self_ty: ss, .. },
            ) => {
                monomorphic_slice_eq(&non_region_slice(cta), &non_region_slice(sta))
                    && monomorphic_arg_eq(cs, ss)
            }
            _ => false,
        };
    }

    let (cen_self, cen_targs) = match &cen_segs[cen_segs.len() - 2] {
        PathSegment::ImplInherent { self_ty } => (self_ty, &[][..]),
        PathSegment::ImplTrait { trait_args, self_ty, .. }
        | PathSegment::QualifiedAs { trait_args, self_ty, .. } => (self_ty, trait_args.as_slice()),
        PathSegment::Ident { .. } => return false,
    };
    let (sel_self, sel_targs) = match &sel_segs[sel_segs.len() - 2] {
        PathSegment::ImplInherent { self_ty } => (self_ty, &[][..]),
        PathSegment::ImplTrait { trait_args, self_ty, .. }
        | PathSegment::QualifiedAs { trait_args, self_ty, .. } => (self_ty, trait_args.as_slice()),
        PathSegment::Ident { .. } => return false,
    };

    let mut bindings: BTreeMap<String, CheckedArg> = BTreeMap::new();
    let mut wildcard_seen = false;
    let cen_tnr = non_region_slice(cen_targs);
    let sel_tnr = non_region_slice(sel_targs);
    if sel_tnr.len() > cen_tnr.len() {
        return false;
    }
    for (cp, sp) in cen_tnr.iter().zip(&sel_tnr) {
        if !unify_impl_pattern(cp, sp, &mut bindings, &mut wildcard_seen, ctx) {
            return false;
        }
    }
    if sel_tnr.len() < cen_tnr.len() {
        wildcard_seen = true;
    }
    if !unify_impl_pattern(cen_self, sel_self, &mut bindings, &mut wildcard_seen, ctx) {
        return false;
    }

    match_impl_bindings(impl_req_args, &bindings, wildcard_seen, ctx)
}

pub(super) fn segments_match_same_def(cen: &[PathSegment], sel: &[PathSegment]) -> bool {
    if cen.is_empty() || sel.is_empty() {
        return false;
    }
    if !matches!(cen.last(), Some(PathSegment::Ident { .. }))
        || !matches!(sel.last(), Some(PathSegment::Ident { .. }))
    {
        return false;
    }
    if cen.len() == sel.len() {
        return cen.iter().zip(sel).all(|(c, s)| match (c, s) {
            (PathSegment::Ident { base: cb, .. }, PathSegment::Ident { base: sb, .. }) => cb == sb,
            (PathSegment::ImplInherent { .. }, PathSegment::ImplInherent { .. }) => true,
            (
                PathSegment::ImplTrait { trait_base: ct, .. },
                PathSegment::ImplTrait { trait_base: st, .. },
            )
            | (
                PathSegment::QualifiedAs { trait_base: ct, .. },
                PathSegment::QualifiedAs { trait_base: st, .. },
            )
            | (
                PathSegment::ImplTrait { trait_base: ct, .. },
                PathSegment::QualifiedAs { trait_base: st, .. },
            ) => trait_bases_compatible(ct, st),
            _ => false,
        });
    }
    // When a blanket `impl` inside a submodule (`m::<impl Tr for T>::f`) is
    // instantiated at a type in that module (`m::Foo`), `rustc` switches from
    // module-prefixed `<impl Tr for ...>` to root-level `<m::Foo as Tr>::f`.
    if cen.len() >= 3 {
        if let (
            [mod_segs @ .., PathSegment::ImplTrait { trait_base: ct, .. }, PathSegment::Ident { base: cm, .. }],
            [PathSegment::QualifiedAs { trait_base: st, self_ty, .. }, PathSegment::Ident { base: sm, .. }],
        ) = (cen, sel)
        {
            if cm != sm || !trait_bases_compatible(ct, st) {
                return false;
            }
            let mut mod_prefix = Vec::with_capacity(mod_segs.len());
            for seg in mod_segs {
                match seg {
                    PathSegment::Ident { base, generic_args: None } if base != "_" => {
                        mod_prefix.push(base.as_str());
                    }
                    _ => return false,
                }
            }
            return ty_mentions_module_prefix(self_ty, &mod_prefix);
        }
    }
    false
}

fn ty_mentions_module_prefix(ty: &CheckedArg, prefix: &[&str]) -> bool {
    match ty {
        CheckedArg::Adt { leading_colons: false, path, args } => {
            (path.len() > prefix.len()
                && path.iter().take(prefix.len()).map(String::as_str).eq(prefix.iter().copied()))
                || args.iter().any(|a| ty_mentions_module_prefix(a, prefix))
        }
        CheckedArg::Adt { args, .. } | CheckedArg::Tuple(args) => {
            args.iter().any(|a| ty_mentions_module_prefix(a, prefix))
        }
        CheckedArg::Array(elem, _)
        | CheckedArg::Slice(elem)
        | CheckedArg::Ref { elem, .. }
        | CheckedArg::RawPtr { elem, .. } => ty_mentions_module_prefix(elem, prefix),
        CheckedArg::FnPtr { inputs, output, .. } => {
            inputs.iter().any(|a| ty_mentions_module_prefix(a, prefix))
                || ty_mentions_module_prefix(output, prefix)
        }
        _ => false,
    }
}

pub(super) fn trait_bases_compatible(a: &[String], b: &[String]) -> bool {
    let [.., a_leaf] = a else { return false };
    let [.., b_leaf] = b else { return false };
    if a_leaf != b_leaf {
        return false;
    }
    if a.ends_with(b) || b.ends_with(a) {
        return true;
    }
    // Re-exported traits (`core::ops::Deref` vs `core::ops::deref::Deref`,
    // `core::iter::Iterator` vs `core::iter::traits::iterator::Iterator`,
    // `std::ops::Deref` vs `core::ops::deref::Deref`, or sibling
    // `dep::api::Trait` vs `dep::imp::Trait`) preserve the root namespace and
    // leaf trait identifier while expanding private intermediate modules under
    // `with_no_visible_paths!`. Distinct top-level local modules
    // (`mod_a::TraitA` vs `mod_c::TraitA`) disagree at index 0.
    matches!(
        (a[0].as_str(), b[0].as_str()),
        (x, y) if x == y || matches!((x, y), ("std", "core" | "alloc") | ("core" | "alloc", "std"))
    )
}
