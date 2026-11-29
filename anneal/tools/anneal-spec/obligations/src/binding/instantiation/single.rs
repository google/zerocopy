// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Matching one `/selected` entry against one receipt instantiation,
//! including trait-dispatch paths.

use super::{
    segments::{direct_args_match_segments, segments_match_same_def, trait_bases_compatible},
    *,
};

pub(super) fn matches_single_instantiation(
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
