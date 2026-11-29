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

mod segments;
mod single;

use self::{segments::trait_bases_compatible, single::matches_single_instantiation};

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
