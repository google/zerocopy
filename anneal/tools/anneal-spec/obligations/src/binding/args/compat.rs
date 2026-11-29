// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use super::*;

/// Checks whether a parsed `scope.instantiations` argument `req` can produce
/// the concrete argument `sel` printed in `selected_path`.
pub(in crate::binding) fn arg_compatible(
    req: &CheckedArg,
    sel: &CheckedArg,
    ctx: &MatchContext<'_>,
) -> bool {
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

pub(super) fn adt_paths_compatible(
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
