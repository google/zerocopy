// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Deterministic lexical resolution, bijective `<canon>` mangling, Lean
//! keyword/global hygiene, and `rustc-capture`-compatible `EnumTy.id` hashing.

use std::collections::BTreeSet;

use crate::{ast::Ty, closure::sha256_hex};

/// Unqualified `Init.*` globals that generated specification terms may emit.
///
/// User parameter or local binders matching one of these names are emitted as
/// `«u_<ident>»` so they cannot shadow ambient Lean constructors or types,
/// while names that generated terms always qualify (`Val`, `MirTy`, `Query`,
/// `CallerMemory`, `ModelView`, `intTdiv`, `pure_*`) keep `«<ident>»`.
pub const AMBIENT_LEAN_GLOBALS: &[&str] = &[
    "Option", "some", "none", "List", "Prod", "Nat", "Bool", "String", "Unit", "Empty", "Char",
    "Except", "BitVec", "UInt64",
];

/// Root qualifier names that generated Lean expressions start with (`Int`,
/// `True`, `False`, `Trusted`, `Spec`, `Specs`), plus `_root_` (rejected by
/// `cargo-anneal` `spec-preflight`) and any identifier containing `__anneal`.
pub fn reserved_param_name(name: &str) -> bool {
    name == "_root_"
        || name.contains("__anneal")
        || matches!(name, "Int" | "True" | "False" | "Trusted" | "Spec" | "Specs")
}

/// Emits a capture-safe, keyword-safe Lean binder identifier for `name`.
pub fn lean_binder_ident(name: &str) -> String {
    if AMBIENT_LEAN_GLOBALS.contains(&name) {
        format!("«u_{name}»")
    } else {
        format!("«{name}»")
    }
}

/// Emits a Lean structure field or constructor identifier using French quotes
/// so Rust identifiers matching Lean keywords (`type`, `end`, `match`, `where`,
/// `in`, `let`, `open`, `module`, etc.) elaborate cleanly.
pub fn lean_field_ident(name: &str) -> String {
    format!("«{name}»")
}

/// Escapes every `_` in one raw Rust identifier segment as `__` before any
/// structural `_X_` delimiter is introduced.
pub fn mangle_ident_segment(seg: &str) -> String {
    let mut out = String::with_capacity(seg.len() + 4);
    for ch in seg.chars() {
        if ch == '_' {
            out.push_str("__");
        } else {
            out.push(ch);
        }
    }
    out
}

/// Bijectively mangles a `::`-separated Rust item path (`a::b_c` -> `a_C_b__c`,
/// `a_b::c` -> `a__b_C_c`).
pub fn mangle_canon_path(path: &str) -> String {
    path.split("::").map(mangle_ident_segment).collect::<Vec<_>>().join("_C_")
}

/// Bijectively mangles a specification type into a collision-free `<canon>`
/// suffix suitable for Lean declaration names (`Model_<canon>`, `view_<canon>`,
/// `pure_<canon>`).
pub fn mangle_canon_ty(ty: &Ty) -> String {
    match ty {
        Ty::Bool => "bool".into(),
        Ty::Unit => "unit".into(),
        Ty::Char => "char".into(),
        Ty::Int(t) => t.rust_name(),
        Ty::Math => "MathInt".into(),
        Ty::Never => "never".into(),
        Ty::Seq(inner) => format!("_SL_{}", mangle_canon_ty(inner)),
        Ty::Option(inner) => format!("Option_G_{}_E_", mangle_canon_ty(inner)),
        Ty::Result(ok, err) => {
            format!("Result_G_{}_K_{}_E_", mangle_canon_ty(ok), mangle_canon_ty(err))
        }
        Ty::Tuple(elems) => format!(
            "_T{}_{}_E_",
            elems.len(),
            elems.iter().map(mangle_canon_ty).collect::<Vec<_>>().join("_K_")
        ),
        Ty::Array(elem, n) => format!("_A{n}_{}", mangle_canon_ty(elem)),
        Ty::Slice(elem) => format!("_SL_{}", mangle_canon_ty(elem)),
        Ty::Ref { mutable: false, inner } => format!("_R_{}", mangle_canon_ty(inner)),
        Ty::Ref { mutable: true, inner } => format!("_RM_{}", mangle_canon_ty(inner)),
        Ty::RawPtr { mutable: false, inner } => format!("_PC_{}", mangle_canon_ty(inner)),
        Ty::RawPtr { mutable: true, inner } => format!("_PM_{}", mangle_canon_ty(inner)),
        Ty::Adt { path, args } => {
            let base = mangle_canon_path(path);
            if args.is_empty() {
                base
            } else {
                format!(
                    "{base}_G_{}_E_",
                    args.iter().map(mangle_canon_ty).collect::<Vec<_>>().join("_K_")
                )
            }
        }
    }
}

/// Computes the deterministic `EnumTy.id` assigned by `anneal-rustc-capture`
/// (`u32::from_be_bytes(SHA256("anneal:enum:v1:rust-path-v1::<path>")[0..4])`).
pub fn rustc_enum_id(crate_rel_path: &str) -> u32 {
    let raw = crate_rel_path.strip_prefix("rust-path-v1::").unwrap_or(crate_rel_path);
    let hex = sha256_hex(format!("anneal:enum:v1:rust-path-v1::{raw}").as_bytes());
    u32::from_str_radix(&hex[..8], 16).expect("sha256_hex produces lowercase hex")
}

/// Normalizes `self::` / `super::` / `crate::` prefixes relative to `module`,
/// returning candidate crate-relative item paths in lexical priority order
/// (in-module item first, then crate-root path).
pub fn candidate_item_paths(
    raw_path: &str,
    module: &[String],
    crate_slug: Option<&str>,
) -> Vec<String> {
    if let Some(rest) = raw_path.strip_prefix("crate::") {
        return vec![rest.to_string()];
    }
    if let Some(slug) = crate_slug {
        if let Some(rest) = raw_path.strip_prefix(&format!("{slug}::")) {
            return vec![rest.to_string()];
        }
    }
    if raw_path.starts_with("self::") || raw_path.starts_with("super::") {
        let mut cur = module.to_vec();
        let mut rest = raw_path;
        loop {
            if let Some(r) = rest.strip_prefix("self::") {
                rest = r;
            } else if let Some(r) = rest.strip_prefix("super::") {
                cur.pop();
                rest = r;
            } else {
                break;
            }
        }
        let joined = cur.iter().map(String::as_str).chain([rest]).collect::<Vec<_>>().join("::");
        return vec![joined];
    }
    let mut out = Vec::new();
    if !module.is_empty() {
        let in_mod =
            module.iter().map(String::as_str).chain([raw_path]).collect::<Vec<_>>().join("::");
        out.push(in_mod);
    }
    out.push(raw_path.to_string());
    out
}

/// Resolves `raw_path` against `known` crate-relative item paths using
/// deterministic lexical module priority (`in-module` before `crate::`).
pub fn resolve_known_path(
    raw_path: &str,
    module: &[String],
    crate_slug: Option<&str>,
    known: &BTreeSet<String>,
) -> Option<String> {
    candidate_item_paths(raw_path, module, crate_slug).into_iter().find(|cand| known.contains(cand))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canon_path_mangling_is_injective_across_underscores_and_colons() {
        assert_eq!(mangle_canon_path("a::b_c"), "a_C_b__c");
        assert_eq!(mangle_canon_path("a_b::c"), "a__b_C_c");
        assert_ne!(mangle_canon_path("a::b_c"), mangle_canon_path("a_b::c"));
        assert_eq!(mangle_canon_path("zerocopy::layout::CastType"), "zerocopy_C_layout_C_CastType");
    }

    #[test]
    fn rustc_enum_id_matches_rustc_capture_vectors() {
        assert_eq!(rustc_enum_id("layout::CastType"), 939859399);
        assert_eq!(rustc_enum_id("byteorder::Order"), 3703498689);
    }

    #[test]
    fn binder_hygiene_renames_ambient_globals_without_breaking_qualified_names() {
        assert_eq!(lean_binder_ident("Option"), "«u_Option»");
        assert_eq!(lean_binder_ident("some"), "«u_some»");
        assert_eq!(lean_binder_ident("Val"), "«Val»");
        assert_eq!(lean_binder_ident("type"), "«type»");
    }
}
