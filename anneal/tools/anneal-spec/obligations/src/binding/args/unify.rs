// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use super::{compat::adt_paths_compatible, *};

pub(in crate::binding) fn unify_impl_pattern(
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

pub(in crate::binding) fn match_impl_bindings(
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
