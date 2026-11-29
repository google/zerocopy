// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Parsed generic arguments and their compatibility and unification rules.

use super::*;

mod compat;
mod unify;

pub(super) use compat::arg_compatible;
pub(super) use unify::{match_impl_bindings, unify_impl_pattern};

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
