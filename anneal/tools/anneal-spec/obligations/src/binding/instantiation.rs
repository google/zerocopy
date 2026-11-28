// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Validation of receipt `scope.instantiations` and matching of `/selected`
//! entries against them.

use super::*;

/// Validates and parses `/scope/instantiations` on a selected-unit receipt.
pub(crate) fn parse_receipt_instantiations(
    scope: &Map<String, Value>,
) -> Result<Vec<(String, Vec<String>)>, String> {
    let Some(val) = scope.get("instantiations") else {
        return Ok(Vec::new());
    };
    let arr = val.as_array().ok_or("/scope/instantiations must be an array")?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let ptr = format!("/scope/instantiations/{i}");
        let obj = item.as_object().ok_or_else(|| format!("{ptr} must be an object"))?;
        for k in obj.keys() {
            if !matches!(k.as_str(), "path" | "args") {
                return Err(format!("unexpected field `{ptr}/{k}`"));
            }
        }
        let path = obj
            .get("path")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .ok_or_else(|| format!("{ptr}/path must be a non-empty string"))?;
        let args: Vec<String> = obj
            .get("args")
            .and_then(Value::as_array)
            .and_then(|a| a.iter().map(|x| x.as_str().map(str::to_owned)).collect())
            .ok_or_else(|| format!("{ptr}/args must be an array of strings"))?;
        out.push((path.to_owned(), args));
    }
    Ok(out)
}

/// Optional crate and compiler-census metadata from a receipt used to refine
/// generic-argument matching.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct MatchContext<'a> {
    /// Crate name from `/configuration/crate_name` or unified ledger crate.
    pub(crate) crate_name: Option<&'a str>,
    /// Census paths with `kind == "TyAlias"`, which `rustc` expands to their
    /// underlying types in `selected[].path`.
    pub(crate) ty_aliases: Option<&'a BTreeSet<String>>,
    /// Census paths with `kind` in `{"Struct", "Enum", "Union"}`.
    pub(crate) concrete_types: Option<&'a BTreeSet<String>>,
}

/// Returns `true` when `args` is non-empty and every argument is an allowed
/// lifetime (`'static` or `'_'`).
pub(crate) fn is_region_only_args(args: &[String]) -> bool {
    !args.is_empty() && args.iter().all(|a| matches!(a.trim(), "'static" | "'_"))
}

/// Splits a callable census path into `(enclosing_owner, leaf_ident)` when it
/// has at least two top-level segments (for example,
/// `"<W<T> as Tr>::m"` -> `Some(("<W<T> as Tr>", "m"))`).
pub(crate) fn split_callable_owner(path: &str) -> Option<(&str, &str)> {
    let raw_segs = split_raw_segments(path)?;
    if raw_segs.len() < 2 {
        return None;
    }
    let last = *raw_segs.last()?;
    let prefix_len = path.len().checked_sub(last.len() + 2)?;
    if path.get(prefix_len..prefix_len + 2) != Some("::") {
        return None;
    }
    Some((&path[..prefix_len], last))
}

/// Checks whether `selected_path` is `extract::instance_path`'s rendering of
/// the monomorphic census definition `census_path` itself (as opposed to a
/// type- or const-instantiated generic instance).
///
/// `anneal-rustc-capture` prints `census[].path` via `tcx.def_path_str(def)`
/// and `selected[].path` for `scope.instantiations` entries via
/// `with_no_trimmed_paths!` and `with_no_visible_paths!`. On a non-generic or
/// lifetime-only function, `with_no_visible_paths!` may expand re-exported
/// module paths inside `<impl ...>` / `<... as ...>` (such as
/// `core::num::NonZero<u8>` to `core::num::nonzero::NonZero<u8>` or
/// `core::ops::Deref` to `core::ops::deref::Deref`), expand standard-library
/// prelude types, and erase or render `'static`/`'_` regions (such as
/// `f::<'_>`), while preserving every concrete type, trait, and const literal
/// without substituting any generic type or const parameter.
pub(crate) fn same_monomorphic_def(census_path: &str, selected_path: &str) -> bool {
    let Some(cen_segs) = parse_callable_segments(census_path) else {
        return false;
    };
    let Some(sel_segs) = parse_callable_segments(selected_path) else {
        return false;
    };
    if census_path == selected_path {
        return true;
    }
    if cen_segs.len() != sel_segs.len() {
        return false;
    }
    cen_segs.iter().zip(&sel_segs).all(|(c, s)| match (c, s) {
        (
            PathSegment::Ident { base: cb, generic_args: ca },
            PathSegment::Ident { base: sb, generic_args: sa },
        ) => cb == sb && non_region_args(ca).is_empty() && non_region_args(sa).is_empty(),
        (PathSegment::ImplInherent { self_ty: cs }, PathSegment::ImplInherent { self_ty: ss }) => {
            monomorphic_arg_eq(cs, ss)
        }
        (
            PathSegment::ImplTrait { trait_base: ct, trait_args: cta, self_ty: cs },
            PathSegment::ImplTrait { trait_base: st, trait_args: sta, self_ty: ss },
        )
        | (
            PathSegment::QualifiedAs { trait_base: ct, trait_args: cta, self_ty: cs },
            PathSegment::QualifiedAs { trait_base: st, trait_args: sta, self_ty: ss },
        ) => {
            trait_bases_compatible(ct, st)
                && monomorphic_slice_eq(&non_region_slice(cta), &non_region_slice(sta))
                && monomorphic_arg_eq(cs, ss)
        }
        _ => false,
    })
}

/// Checks whether a `/selected` entry `(census_path, selected_path)` can be
/// produced by one of the validated `instantiations`
/// (`(inst_path, inst_args)`).
#[cfg(test)]
pub(crate) fn matches_instantiation(
    census_path: &str,
    selected_path: &str,
    instantiations: &[(String, Vec<String>)],
) -> bool {
    matches_instantiation_with_ctx(
        census_path,
        selected_path,
        instantiations,
        &MatchContext::default(),
    )
}

/// Checks whether `(census_path, selected_path)` can be produced by one of
/// `instantiations` under `ctx`.
///
/// Matches `anneal-rustc-capture`'s `mono::instantiate_body`:
/// - Zero-argument (`inst_args.is_empty()`) and lifetime-only
///   ([`is_region_only_args`]) entries carry no type or const arguments, so
///   `inst_path == census_path` and [`same_monomorphic_def`] holds on
///   `(census_path, selected_path)`.
/// - Entries with type or const arguments and `inst_path == census_path`
///   instantiate a generic free function, generic `impl` method, or default
///   trait method in place (`resolved_def == target_def`), so `selected_path`
///   must carry concrete `<...>` arguments structurally matching `inst_args`
///   and must not collapse to the uninstantiated `census_path` skeleton.
/// - Entries with type or const arguments and `inst_path != census_path` arise
///   when `Instance::try_resolve` dispatches `[mod::...::]Trait::method` to a
///   concrete or generic trait `impl` method `census_path` for the same trait
///   and method, with `inst_args[0]` matching the resolved `Self` type.
pub(crate) fn matches_instantiation_with_ctx(
    census_path: &str,
    selected_path: &str,
    instantiations: &[(String, Vec<String>)],
    ctx: &MatchContext<'_>,
) -> bool {
    instantiations
        .iter()
        .any(|(ip, args)| matches_single_instantiation(census_path, selected_path, ip, args, ctx))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum PathSegment {
    Ident { base: String, generic_args: Option<Vec<CheckedArg>> },
    ImplTrait { trait_base: Vec<String>, trait_args: Vec<CheckedArg>, self_ty: CheckedArg },
    ImplInherent { self_ty: CheckedArg },
    QualifiedAs { trait_base: Vec<String>, trait_args: Vec<CheckedArg>, self_ty: CheckedArg },
}

fn non_region_args(args: &Option<Vec<CheckedArg>>) -> Vec<&CheckedArg> {
    match args {
        None => Vec::new(),
        Some(list) => non_region_slice(list),
    }
}

pub(super) fn non_region_slice(args: &[CheckedArg]) -> Vec<&CheckedArg> {
    args.iter().filter(|a| !matches!(a, CheckedArg::Region)).collect()
}

fn matches_single_instantiation(
    census_path: &str,
    selected_path: &str,
    ip: &str,
    args: &[String],
    ctx: &MatchContext<'_>,
) -> bool {
    let Some(cen_segs) = parse_callable_segments(census_path) else {
        return false;
    };
    let Some(sel_segs) = parse_callable_segments(selected_path) else {
        return false;
    };
    if args.is_empty() || is_region_only_args(args) {
        return ip == census_path && same_monomorphic_def(census_path, selected_path);
    }
    let Some(parsed_args) =
        args.iter().map(|a| parse_arg_str(a, ArgMode::Request)).collect::<Option<Vec<_>>>()
    else {
        return false;
    };
    let req_non_region = non_region_slice(&parsed_args);
    if req_non_region.is_empty() {
        return false;
    }

    if ip == census_path {
        if let Some((sel_self, sel_trait_args, sel_method_args)) =
            extract_default_trait_method_parts(&cen_segs, &sel_segs)
        {
            return match_trait_dispatch_args(
                &req_non_region,
                sel_self,
                &sel_trait_args,
                &sel_method_args,
                ctx,
            );
        }
        if !selected_path.contains('<')
            || same_monomorphic_def(census_path, selected_path)
            || !segments_match_same_def(&cen_segs, &sel_segs)
        {
            return false;
        }
        return direct_args_match_segments(&req_non_region, &cen_segs, &sel_segs, ctx);
    }

    if ip.contains('<') {
        return false;
    }
    let Some(ip_segs) = parse_callable_segments(ip) else {
        return false;
    };
    if ip_segs.len() < 2 {
        return false;
    }
    let mut ip_idents = Vec::with_capacity(ip_segs.len());
    for seg in &ip_segs {
        match seg {
            PathSegment::Ident { base, generic_args: None } => ip_idents.push(base.clone()),
            _ => return false,
        }
    }
    let (ip_method, ip_trait) = ip_idents.split_last().expect("len >= 2");
    if cen_segs.len() < 2 || !segments_match_same_def(&cen_segs, &sel_segs) {
        return false;
    }
    let cen_method = match cen_segs.last() {
        Some(PathSegment::Ident { base, .. }) => base,
        _ => return false,
    };
    if cen_method != ip_method {
        return false;
    }
    let cen_impl_trait = match &cen_segs[cen_segs.len() - 2] {
        PathSegment::ImplTrait { trait_base, .. } | PathSegment::QualifiedAs { trait_base, .. } => {
            trait_base
        }
        _ => return false,
    };
    if !trait_bases_compatible(ip_trait, cen_impl_trait) {
        return false;
    }
    let Some((sel_self, sel_trait_args, sel_method_args)) = extract_impl_trait_parts(&sel_segs)
    else {
        return false;
    };
    match_trait_dispatch_args(&req_non_region, sel_self, &sel_trait_args, &sel_method_args, ctx)
}

/// Extracts `(self_ty, trait_args, method_args)` when `(cen_segs, sel_segs)`
/// represents a default trait method (`[mod::...::]Trait::method` in `census`,
/// rendered as `<SelfTy as [mod::...::]Trait>::method` by
/// `def_path_str_with_args`).
fn extract_default_trait_method_parts<'a>(
    cen_segs: &[PathSegment],
    sel_segs: &'a [PathSegment],
) -> Option<(&'a CheckedArg, Vec<&'a CheckedArg>, Vec<&'a CheckedArg>)> {
    let [PathSegment::QualifiedAs { trait_base: sel_trait, trait_args: sel_targs, self_ty }, PathSegment::Ident { base: sel_m, generic_args: sel_margs }] =
        sel_segs
    else {
        return None;
    };
    if cen_segs.len() < 2 {
        return None;
    }
    let mut cen_idents = Vec::with_capacity(cen_segs.len());
    for seg in cen_segs {
        match seg {
            PathSegment::Ident { base, generic_args: None } => cen_idents.push(base.clone()),
            _ => return None,
        }
    }
    let (cen_m, cen_trait) = cen_idents.split_last()?;
    if cen_m != sel_m || !trait_bases_compatible(cen_trait, sel_trait) {
        return None;
    }
    Some((self_ty, non_region_slice(sel_targs), non_region_args(sel_margs)))
}

fn extract_impl_trait_parts(
    sel_segs: &[PathSegment],
) -> Option<(&CheckedArg, Vec<&CheckedArg>, Vec<&CheckedArg>)> {
    if sel_segs.len() < 2 {
        return None;
    }
    let method_args = match sel_segs.last()? {
        PathSegment::Ident { generic_args, .. } => non_region_args(generic_args),
        _ => return None,
    };
    match &sel_segs[sel_segs.len() - 2] {
        PathSegment::ImplTrait { trait_args, self_ty, .. }
        | PathSegment::QualifiedAs { trait_args, self_ty, .. } => {
            Some((self_ty, non_region_slice(trait_args), method_args))
        }
        _ => None,
    }
}

fn match_trait_dispatch_args(
    req_non_region: &[&CheckedArg],
    sel_self: &CheckedArg,
    sel_trait_args: &[&CheckedArg],
    sel_method_args: &[&CheckedArg],
    ctx: &MatchContext<'_>,
) -> bool {
    let m = sel_method_args.len();
    if req_non_region.len() < 1 + sel_trait_args.len() + m {
        return false;
    }
    if !arg_compatible(req_non_region[0], sel_self, ctx) {
        return false;
    }
    let req_method_start = req_non_region.len() - m;
    for (req_m, sel_m) in req_non_region[req_method_start..].iter().zip(sel_method_args) {
        if !arg_compatible(req_m, sel_m, ctx) {
            return false;
        }
    }
    let req_trait_args = &req_non_region[1..req_method_start];
    // `rustc` may elide trailing default type arguments on `Trait<...>` in
    // `selected_path`, while `mono::instantiate_body` requires all arguments.
    sel_trait_args
        .iter()
        .zip(req_trait_args)
        .all(|(sel_t, req_t)| arg_compatible(req_t, sel_t, ctx))
}

fn direct_args_match_segments(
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

fn segments_match_same_def(cen: &[PathSegment], sel: &[PathSegment]) -> bool {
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

fn trait_bases_compatible(a: &[String], b: &[String]) -> bool {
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
