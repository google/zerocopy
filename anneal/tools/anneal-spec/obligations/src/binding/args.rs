// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Parsed generic arguments and their compatibility and unification rules.

use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ArgMode {
    /// Strict `scope.instantiations` argument grammar from
    /// `anneal-rustc-capture`'s `mono::Parser`.
    Request,
    /// Compiler-formatted paths (`census[].path` and `selected[].path`).
    Compiler,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum ArrayLen {
    Const(u64),
    Param(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum CheckedArg {
    Region,
    ConstBool(bool),
    ConstChar(char),
    ConstInt {
        negative: bool,
        magnitude: u128,
    },
    Unit,
    Never,
    Prim(&'static str),
    Tuple(Vec<CheckedArg>),
    Array(Box<CheckedArg>, ArrayLen),
    Slice(Box<CheckedArg>),
    Ref {
        mutable: bool,
        elem: Box<CheckedArg>,
    },
    RawPtr {
        mutable: bool,
        elem: Box<CheckedArg>,
    },
    FnPtr {
        is_unsafe: bool,
        abi: String,
        inputs: Vec<CheckedArg>,
        c_variadic: bool,
        output: Box<CheckedArg>,
    },
    Adt {
        leading_colons: bool,
        path: Vec<String>,
        args: Vec<CheckedArg>,
    },
    CompilerOnly(String),
}

pub(super) fn monomorphic_slice_eq(a: &[&CheckedArg], b: &[&CheckedArg]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| monomorphic_arg_eq(x, y))
}

pub(super) fn monomorphic_arg_eq(cen: &CheckedArg, sel: &CheckedArg) -> bool {
    match (cen, sel) {
        (CheckedArg::Region, CheckedArg::Region)
        | (CheckedArg::Unit, CheckedArg::Unit)
        | (CheckedArg::Never, CheckedArg::Never) => true,
        (CheckedArg::ConstBool(a), CheckedArg::ConstBool(b)) => a == b,
        (CheckedArg::ConstChar(a), CheckedArg::ConstChar(b)) => a == b,
        (
            CheckedArg::ConstInt { negative: na, magnitude: ma },
            CheckedArg::ConstInt { negative: nb, magnitude: mb },
        ) => na == nb && ma == mb,
        (CheckedArg::Prim(a), CheckedArg::Prim(b)) => a == b,
        (CheckedArg::Tuple(ca), CheckedArg::Tuple(sa)) => {
            ca.len() == sa.len() && ca.iter().zip(sa).all(|(x, y)| monomorphic_arg_eq(x, y))
        }
        (CheckedArg::Slice(ce), CheckedArg::Slice(se)) => monomorphic_arg_eq(ce, se),
        (CheckedArg::Array(ce, ArrayLen::Const(m)), CheckedArg::Array(se, ArrayLen::Const(n))) => {
            m == n && monomorphic_arg_eq(ce, se)
        }
        (CheckedArg::Array(ce, ArrayLen::Param(a)), CheckedArg::Array(se, ArrayLen::Param(b))) => {
            a == b && monomorphic_arg_eq(ce, se)
        }
        (CheckedArg::Ref { mutable: cm, elem: ce }, CheckedArg::Ref { mutable: sm, elem: se })
        | (
            CheckedArg::RawPtr { mutable: cm, elem: ce },
            CheckedArg::RawPtr { mutable: sm, elem: se },
        ) => cm == sm && monomorphic_arg_eq(ce, se),
        (
            CheckedArg::FnPtr { is_unsafe: cu, abi: ca, inputs: ci, c_variadic: cv, output: co },
            CheckedArg::FnPtr { is_unsafe: su, abi: sa, inputs: si, c_variadic: sv, output: so },
        ) => {
            cu == su
                && ca == sa
                && cv == sv
                && ci.len() == si.len()
                && ci.iter().zip(si).all(|(x, y)| monomorphic_arg_eq(x, y))
                && monomorphic_arg_eq(co, so)
        }
        (
            CheckedArg::Adt { path: cp, args: ca, .. },
            CheckedArg::Adt { path: sp, args: sa, .. },
        ) => {
            let ca_nr = non_region_slice(ca);
            let sa_nr = non_region_slice(sa);
            monomorphic_adt_paths_compatible(cp, sp, !ca_nr.is_empty())
                && monomorphic_slice_eq(&ca_nr, &sa_nr)
        }
        (CheckedArg::CompilerOnly(a), CheckedArg::CompilerOnly(b)) => a == b,
        _ => false,
    }
}

fn monomorphic_adt_paths_compatible(cp: &[String], sp: &[String], has_args: bool) -> bool {
    let ([.., c_leaf], [.., s_leaf]) = (cp, sp) else {
        return false;
    };
    if c_leaf != s_leaf {
        return false;
    }
    if cp == sp {
        return true;
    }
    if cp.len() >= 2 && sp.len() >= 2 {
        return cp[0] == sp[0] || (is_stdlib_root(&cp[0]) && is_stdlib_root(&sp[0]));
    }
    // `tcx.def_path_str` trims standard-library prelude types (`Option<T>`,
    // `Result<T, E>`, `Box<T>`, `Vec<T>`, `String`), while
    // `with_no_trimmed_paths!` expands them under `core`/`alloc`/`std`. Crate-
    // local submodule types (`x::T`) are never trimmed to bare `T` by
    // `def_path_str`, so bare type parameters (`T`) never collide with `x::T`.
    cp.len() == 1
        && sp.len() >= 2
        && is_stdlib_root(&sp[0])
        && (has_args || matches!(c_leaf.as_str(), "String" | "Infallible" | "Ordering"))
}

fn is_stdlib_root(seg: &str) -> bool {
    matches!(seg, "core" | "alloc" | "std")
}

/// Checks whether a parsed `scope.instantiations` argument `req` can produce
/// the concrete argument `sel` printed in `selected_path`.
pub(super) fn arg_compatible(req: &CheckedArg, sel: &CheckedArg, ctx: &MatchContext<'_>) -> bool {
    if let CheckedArg::Adt { leading_colons, path, .. } = req {
        if is_known_ty_alias(*leading_colons, path, ctx) {
            return true;
        }
    }
    if matches!(sel, CheckedArg::CompilerOnly(_)) {
        return true;
    }
    match (req, sel) {
        (CheckedArg::Region, CheckedArg::Region)
        | (CheckedArg::Unit, CheckedArg::Unit)
        | (CheckedArg::Never, CheckedArg::Never) => true,
        (CheckedArg::ConstBool(a), CheckedArg::ConstBool(b)) => a == b,
        (CheckedArg::ConstChar(a), CheckedArg::ConstChar(b)) => a == b,
        (
            CheckedArg::ConstInt { negative: na, magnitude: ma },
            CheckedArg::ConstInt { negative: nb, magnitude: mb },
        ) => na == nb && ma == mb,
        (CheckedArg::Prim(a), CheckedArg::Prim(b)) => a == b,
        (CheckedArg::Tuple(ra), CheckedArg::Tuple(sa)) => {
            ra.len() == sa.len() && ra.iter().zip(sa).all(|(r, s)| arg_compatible(r, s, ctx))
        }
        (CheckedArg::Slice(re), CheckedArg::Slice(se)) => arg_compatible(re, se, ctx),
        (CheckedArg::Array(re, ArrayLen::Const(m)), CheckedArg::Array(se, ArrayLen::Const(n))) => {
            m == n && arg_compatible(re, se, ctx)
        }
        (CheckedArg::Ref { mutable: rm, elem: re }, CheckedArg::Ref { mutable: sm, elem: se })
        | (
            CheckedArg::RawPtr { mutable: rm, elem: re },
            CheckedArg::RawPtr { mutable: sm, elem: se },
        ) => rm == sm && arg_compatible(re, se, ctx),
        (
            CheckedArg::FnPtr { is_unsafe: ru, abi: ra, inputs: ri, c_variadic: rv, output: ro },
            CheckedArg::FnPtr { is_unsafe: su, abi: sa, inputs: si, c_variadic: sv, output: so },
        ) => {
            ru == su
                && ra == sa
                && rv == sv
                && ri.len() == si.len()
                && ri.iter().zip(si).all(|(r, s)| arg_compatible(r, s, ctx))
                && arg_compatible(ro, so, ctx)
        }
        (
            CheckedArg::Adt { leading_colons: rl, path: rp, args: ra },
            CheckedArg::Adt { leading_colons: sl, path: sp, args: sa },
        ) => {
            if !adt_paths_compatible(*rl, rp, *sl, sp, ctx) {
                return false;
            }
            let ra_nr = non_region_slice(ra);
            let sa_nr = non_region_slice(sa);
            // `rustc` elides trailing default type arguments in
            // `selected_path`, while `mono::instantiate_body` requires all
            // arguments explicitly.
            sa_nr.len() <= ra_nr.len()
                && sa_nr.iter().zip(&ra_nr).all(|(s, r)| arg_compatible(r, s, ctx))
        }
        _ => false,
    }
}

fn is_known_ty_alias(leading_colons: bool, path: &[String], ctx: &MatchContext<'_>) -> bool {
    let Some(aliases) = ctx.ty_aliases else {
        return false;
    };
    if aliases.is_empty() || path.is_empty() {
        return false;
    }
    let normalized = strip_local_crate_prefix(leading_colons, path, ctx.crate_name);
    let Some(rel) = normalized else {
        return false;
    };
    if rel.len() >= 2 && is_stdlib_root(&rel[0]) && ctx.crate_name != Some(rel[0].as_str()) {
        return false;
    }
    let joined = rel.join("::");
    if aliases.contains(&joined) {
        return true;
    }
    // A `pub use sub::MyAlias;` re-export at crate root lets a relative request
    // path spell `MyAlias` while `census` records `sub::MyAlias`, provided the
    // crate root does not define a distinct concrete ADT of that name.
    if rel.len() == 1 && !ctx.concrete_types.is_some_and(|types| types.contains(&joined)) {
        let suffix = format!("::{}", rel[0]);
        return aliases.iter().any(|a| a.ends_with(&suffix));
    }
    false
}

fn strip_local_crate_prefix<'a>(
    leading_colons: bool,
    path: &'a [String],
    crate_name: Option<&str>,
) -> Option<&'a [String]> {
    if path.is_empty() {
        return None;
    }
    if path[0] == "crate" {
        return (!leading_colons && path.len() >= 2).then_some(&path[1..]);
    }
    if let Some(krate) = crate_name {
        if path[0] == krate && path.len() >= 2 {
            return Some(&path[1..]);
        }
    }
    (!leading_colons).then_some(path)
}

fn adt_paths_compatible(
    req_leading: bool,
    req_path: &[String],
    sel_leading: bool,
    sel_path: &[String],
    ctx: &MatchContext<'_>,
) -> bool {
    let ([.., req_leaf], [.., sel_leaf]) = (req_path, sel_path) else {
        return false;
    };
    if req_leaf != sel_leaf {
        return false;
    }
    let stripped_local = strip_local_crate_prefix(req_leading, req_path, ctx.crate_name);
    let (norm_req, req_is_ext_abs) = match stripped_local {
        Some(stripped)
            if req_leading || req_path[0] == "crate" || sel_path.first() != req_path.first() =>
        {
            (stripped, false)
        }
        Some(_) => (req_path, false),
        None => (req_path, true),
    };
    let norm_sel = sel_path;
    if norm_req == norm_sel && (!req_is_ext_abs || sel_leading || norm_req.len() >= 2) {
        return true;
    }
    let is_distinct_local_adt = || {
        let joined = norm_req.join("::");
        ctx.concrete_types.is_some_and(|types| types.contains(&joined))
    };
    if !req_is_ext_abs && norm_sel.ends_with(norm_req) {
        return !is_distinct_local_adt();
    }
    if norm_req.len() >= 2 && norm_sel.len() >= 2 {
        if is_stdlib_root(&norm_req[0]) && is_stdlib_root(&norm_sel[0]) {
            return true;
        }
        if norm_req[0] == norm_sel[0] {
            return !is_distinct_local_adt();
        }
    }
    false
}

pub(super) fn unify_impl_pattern(
    pat: &CheckedArg,
    concrete: &CheckedArg,
    bindings: &mut BTreeMap<String, CheckedArg>,
    wildcard_seen: &mut bool,
    ctx: &MatchContext<'_>,
) -> bool {
    if matches!(pat, CheckedArg::CompilerOnly(_)) || matches!(concrete, CheckedArg::CompilerOnly(_))
    {
        *wildcard_seen = true;
        return true;
    }
    if let CheckedArg::Adt { leading_colons: false, path, args } = pat {
        if path.len() == 1 && args.is_empty() {
            let name = &path[0];
            if let Some(prev) = bindings.get(name) {
                return prev == concrete;
            }
            bindings.insert(name.clone(), concrete.clone());
            return true;
        }
    }
    match (pat, concrete) {
        (CheckedArg::Region, CheckedArg::Region)
        | (CheckedArg::Unit, CheckedArg::Unit)
        | (CheckedArg::Never, CheckedArg::Never) => true,
        (CheckedArg::ConstBool(a), CheckedArg::ConstBool(b)) => a == b,
        (CheckedArg::ConstChar(a), CheckedArg::ConstChar(b)) => a == b,
        (
            CheckedArg::ConstInt { negative: na, magnitude: ma },
            CheckedArg::ConstInt { negative: nb, magnitude: mb },
        ) => na == nb && ma == mb,
        (CheckedArg::Prim(a), CheckedArg::Prim(b)) => a == b,
        (CheckedArg::Tuple(pa), CheckedArg::Tuple(sa)) => {
            pa.len() == sa.len()
                && pa
                    .iter()
                    .zip(sa)
                    .all(|(p, s)| unify_impl_pattern(p, s, bindings, wildcard_seen, ctx))
        }
        (CheckedArg::Slice(pe), CheckedArg::Slice(se)) => {
            unify_impl_pattern(pe, se, bindings, wildcard_seen, ctx)
        }
        (CheckedArg::Array(pe, plen), CheckedArg::Array(se, slen)) => {
            if !unify_impl_pattern(pe, se, bindings, wildcard_seen, ctx) {
                return false;
            }
            match (plen, slen) {
                (ArrayLen::Const(m), ArrayLen::Const(n)) => m == n,
                (ArrayLen::Param(name), ArrayLen::Const(n)) => {
                    let val = CheckedArg::ConstInt { negative: false, magnitude: u128::from(*n) };
                    if let Some(prev) = bindings.get(name) {
                        prev == &val
                    } else {
                        bindings.insert(name.clone(), val);
                        true
                    }
                }
                (ArrayLen::Param(a), ArrayLen::Param(b)) => a == b,
                (ArrayLen::Const(_), ArrayLen::Param(_)) => false,
            }
        }
        (CheckedArg::Ref { mutable: pm, elem: pe }, CheckedArg::Ref { mutable: sm, elem: se })
        | (
            CheckedArg::RawPtr { mutable: pm, elem: pe },
            CheckedArg::RawPtr { mutable: sm, elem: se },
        ) => pm == sm && unify_impl_pattern(pe, se, bindings, wildcard_seen, ctx),
        (
            CheckedArg::FnPtr { is_unsafe: pu, abi: pa, inputs: pi, c_variadic: pv, output: po },
            CheckedArg::FnPtr { is_unsafe: su, abi: sa, inputs: si, c_variadic: sv, output: so },
        ) => {
            pu == su
                && pa == sa
                && pv == sv
                && pi.len() == si.len()
                && pi
                    .iter()
                    .zip(si)
                    .all(|(p, s)| unify_impl_pattern(p, s, bindings, wildcard_seen, ctx))
                && unify_impl_pattern(po, so, bindings, wildcard_seen, ctx)
        }
        (
            CheckedArg::Adt { leading_colons: pl, path: pp, args: pa },
            CheckedArg::Adt { leading_colons: sl, path: sp, args: sa },
        ) => {
            if !adt_paths_compatible(*pl, pp, *sl, sp, ctx) {
                return false;
            }
            let pa_nr = non_region_slice(pa);
            let sa_nr = non_region_slice(sa);
            if sa_nr.len() > pa_nr.len() {
                return false;
            }
            if sa_nr.len() < pa_nr.len() {
                *wildcard_seen = true;
            }
            sa_nr
                .iter()
                .zip(&pa_nr)
                .all(|(s, p)| unify_impl_pattern(p, s, bindings, wildcard_seen, ctx))
        }
        _ => false,
    }
}

pub(super) fn match_impl_bindings(
    impl_req_args: &[&CheckedArg],
    bindings: &BTreeMap<String, CheckedArg>,
    wildcard_seen: bool,
    ctx: &MatchContext<'_>,
) -> bool {
    let mut mandatory = Vec::new();
    let mut optional = Vec::new();
    for (name, val) in bindings {
        let is_unchanged_unit_adt = matches!(
            val,
            CheckedArg::Adt { leading_colons: false, path, args }
                if path.len() == 1 && &path[0] == name && args.is_empty()
        );
        let is_stdlib_prelude_expansion = matches!(
            val,
            CheckedArg::Adt { path, args, .. }
                if path.len() >= 2
                    && is_stdlib_root(&path[0])
                    && path.last() == Some(name)
                    && args.is_empty()
        );
        if is_unchanged_unit_adt || is_stdlib_prelude_expansion {
            optional.push(val);
        } else {
            mandatory.push(val);
        }
    }
    if wildcard_seen {
        return mandatory
            .iter()
            .all(|val| impl_req_args.iter().any(|req| arg_compatible(req, val, ctx)));
    }
    let slots: Vec<&CheckedArg> = mandatory.iter().chain(&optional).copied().collect();
    let s = slots.len();
    let r = impl_req_args.len();
    if r < mandatory.len() || r > s {
        return false;
    }
    // Every `impl_req_args` entry must match a distinct slot, and every
    // mandatory slot (`0..mandatory.len()`) must be covered. Adding `s - r`
    // dummy left nodes connected only to optional slots (`mandatory.len()..s`)
    // reduces both constraints to a size-`s` perfect bipartite matching solved
    // in O(s^3) via Kuhn's augmenting-path algorithm (avoiding k! backtracking
    // on high-arity impls with repeated bound types).
    let mut adj: Vec<Vec<usize>> = Vec::with_capacity(s);
    for req in impl_req_args {
        let edges: Vec<usize> = (0..s).filter(|&j| arg_compatible(req, slots[j], ctx)).collect();
        if edges.is_empty() {
            return false;
        }
        adj.push(edges);
    }
    let optional_edges: Vec<usize> = (mandatory.len()..s).collect();
    for _ in r..s {
        adj.push(optional_edges.clone());
    }
    let mut match_right: Vec<Option<usize>> = vec![None; s];
    for u in 0..s {
        let mut visited = vec![false; s];
        if !kuhn_augment(u, &adj, &mut match_right, &mut visited) {
            return false;
        }
    }
    true
}

fn kuhn_augment(
    u: usize,
    adj: &[Vec<usize>],
    match_right: &mut [Option<usize>],
    visited: &mut [bool],
) -> bool {
    for &v in &adj[u] {
        if visited[v] {
            continue;
        }
        visited[v] = true;
        if match_right[v].is_none_or(|prev_u| kuhn_augment(prev_u, adj, match_right, visited)) {
            match_right[v] = Some(u);
            return true;
        }
    }
    false
}
