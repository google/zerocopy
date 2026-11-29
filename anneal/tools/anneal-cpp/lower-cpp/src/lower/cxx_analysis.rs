// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pre-lowering static scans for mutability, `this`-observation, escapes,
//! and switch case labels.

use std::collections::HashSet;

use super::helpers::{init_constructs_in_place, strip_parens};
use crate::{
    raw::{
        CastKind, MethodKind, RawCtorInit, RawExpr, RawExprKind, RawFunction, RawStmt, RawType,
        UnaryOp,
    },
    ssenf::{children, collect_escaped, collect_glvalue_root_vars},
};

pub(super) fn raw_type_has_mutable(ty: &RawType, mutable_records: &HashSet<String>) -> bool {
    match ty {
        RawType::Record { id } => mutable_records.contains(id),
        RawType::Array { elem, .. } => raw_type_has_mutable(elem, mutable_records),
        _ => false,
    }
}

pub(super) fn raw_type_record_ids(ty: &RawType, out: &mut Vec<String>) {
    match ty {
        RawType::Record { id } => out.push(id.clone()),
        RawType::Array { elem, .. } => raw_type_record_ids(elem, out),
        _ => {}
    }
}

fn contains_cxx_this(e: &RawExpr) -> bool {
    matches!(e.kind, RawExprKind::CxxThis) || children(e).into_iter().any(contains_cxx_this)
}

/// Whether `e` inside a constructor may observe `this` as an address (rather
/// than reading or writing direct `this->field` subobjects by value).
fn expr_observes_this(e: &RawExpr) -> bool {
    match &e.kind {
        RawExprKind::CxxThis => true,
        RawExprKind::Member { base, is_arrow: true, .. }
            if matches!(strip_parens(base).kind, RawExprKind::CxxThis) =>
        {
            false
        }
        RawExprKind::ArraySubscript { base, idx } => {
            if let RawExprKind::Cast { kind: CastKind::ArrayToPointerDecay, sub } =
                &strip_parens(base).kind
            {
                return expr_observes_this(sub) || expr_observes_this(idx);
            }
            expr_observes_this(base) || expr_observes_this(idx)
        }
        RawExprKind::Unary { op: UnaryOp::AddrOf, sub }
        | RawExprKind::Cast { kind: CastKind::ArrayToPointerDecay, sub } => {
            contains_cxx_this(sub) || expr_observes_this(sub)
        }
        RawExprKind::Call {
            is_indirect,
            implicit_object,
            implicit_object_is_ptr,
            args,
            param_is_ref,
            ..
        } => {
            if *is_indirect && args.iter().any(contains_cxx_this) {
                return true;
            }
            if let Some(o) = implicit_object {
                if !*implicit_object_is_ptr && contains_cxx_this(o) {
                    return true;
                }
                if *implicit_object_is_ptr && expr_observes_this(o) {
                    return true;
                }
            }
            for (i, a) in args.iter().enumerate() {
                if param_is_ref.get(i).copied().unwrap_or(false) && contains_cxx_this(a) {
                    return true;
                }
                if expr_observes_this(a) {
                    return true;
                }
            }
            false
        }
        RawExprKind::Construct { args, param_is_ref, .. } => {
            for (i, a) in args.iter().enumerate() {
                if param_is_ref.get(i).copied().unwrap_or(false) && contains_cxx_this(a) {
                    return true;
                }
                if expr_observes_this(a) {
                    return true;
                }
            }
            false
        }
        _ => children(e).into_iter().any(expr_observes_this),
    }
}

fn stmt_observes_this(s: &RawStmt) -> bool {
    match s {
        RawStmt::Compound(v) | RawStmt::DeclGroup(v) => v.iter().any(stmt_observes_this),
        RawStmt::Decl { init: Some(i), is_ref, .. } => {
            (*is_ref && contains_cxx_this(i)) || expr_observes_this(i)
        }
        RawStmt::Expr(x) | RawStmt::Return(Some(x)) => expr_observes_this(x),
        RawStmt::If { cond, then_branch, else_branch } => {
            expr_observes_this(cond)
                || stmt_observes_this(then_branch)
                || else_branch.as_deref().is_some_and(stmt_observes_this)
        }
        RawStmt::While { cond, body } | RawStmt::DoWhile { body, cond } => {
            expr_observes_this(cond) || stmt_observes_this(body)
        }
        RawStmt::For { init, cond, inc, body } => {
            init.as_deref().is_some_and(stmt_observes_this)
                || cond.as_ref().is_some_and(expr_observes_this)
                || inc.as_ref().is_some_and(expr_observes_this)
                || stmt_observes_this(body)
        }
        RawStmt::Switch { cond, body } => expr_observes_this(cond) || stmt_observes_this(body),
        RawStmt::Case { sub, .. } | RawStmt::Default { sub } | RawStmt::Label { sub, .. } => {
            stmt_observes_this(sub)
        }
        RawStmt::Decl { init: None, .. }
        | RawStmt::Return(None)
        | RawStmt::Break
        | RawStmt::Continue
        | RawStmt::Goto { .. }
        | RawStmt::Null
        | RawStmt::Unsupported { .. } => false,
    }
}

/// Whether a constructor in `bundle.functions` may observe `this` (or has no
/// body to inspect), making by-value copies unfaithful to C++17/C++20
/// guaranteed copy elision.
pub(super) fn ctor_observes_this(f: &RawFunction) -> bool {
    if f.method_kind != MethodKind::Ctor || f.is_trivial {
        return false;
    }
    let Some(body) = &f.body else {
        return true;
    };
    for ci in &f.ctor_inits {
        match ci {
            RawCtorInit::Field { init, .. } => {
                if expr_observes_this(init) {
                    return true;
                }
            }
            RawCtorInit::Base { offset_bytes: 0, init, .. } => {
                if expr_observes_this(init) {
                    return true;
                }
            }
            _ => return true,
        }
    }
    stmt_observes_this(body)
}

pub(super) fn collect_escaped_stmt(s: &RawStmt, ret_is_ref: bool, out: &mut HashSet<u32>) {
    let mut e = |x: &RawExpr| collect_escaped(x, out);
    match s {
        RawStmt::Compound(v) | RawStmt::DeclGroup(v) => {
            for s in v {
                collect_escaped_stmt(s, ret_is_ref, out);
            }
        }
        RawStmt::Decl { var_id, init, is_ref, dtor_symbol, .. } => {
            if let Some(i) = init {
                e(i);
                // C++: a reference aliases its referent, and a constructor
                // receives the object's address.
                if *is_ref {
                    collect_glvalue_root_vars(i, out);
                }
                if init_constructs_in_place(i) {
                    out.insert(*var_id);
                }
            }
            if dtor_symbol.is_some() {
                out.insert(*var_id);
            }
        }
        RawStmt::Expr(x) => e(x),
        RawStmt::If { cond, then_branch, else_branch } => {
            e(cond);
            collect_escaped_stmt(then_branch, ret_is_ref, out);
            if let Some(b) = else_branch {
                collect_escaped_stmt(b, ret_is_ref, out);
            }
        }
        RawStmt::While { cond, body } | RawStmt::DoWhile { body, cond } => {
            e(cond);
            collect_escaped_stmt(body, ret_is_ref, out);
        }
        RawStmt::For { init, cond, inc, body } => {
            if let Some(c) = cond {
                e(c);
            }
            if let Some(i) = inc {
                e(i);
            }
            if let Some(i) = init {
                collect_escaped_stmt(i, ret_is_ref, out);
            }
            collect_escaped_stmt(body, ret_is_ref, out);
        }
        RawStmt::Switch { cond, body } => {
            e(cond);
            collect_escaped_stmt(body, ret_is_ref, out);
        }
        RawStmt::Case { sub, .. } | RawStmt::Default { sub } | RawStmt::Label { sub, .. } => {
            collect_escaped_stmt(sub, ret_is_ref, out)
        }
        RawStmt::Return(Some(x)) => {
            e(x);
            if ret_is_ref {
                collect_glvalue_root_vars(x, out);
            }
        }
        RawStmt::Return(None)
        | RawStmt::Break
        | RawStmt::Continue
        | RawStmt::Goto { .. }
        | RawStmt::Null
        | RawStmt::Unsupported { .. } => {}
    }
}

/// Case labels of a `switch` body in source order (not descending into nested
/// switches); `None` denotes `default`.
pub(super) fn collect_case_labels(s: &RawStmt, out: &mut Vec<Option<i128>>) {
    match s {
        RawStmt::Compound(v) | RawStmt::DeclGroup(v) => {
            for s in v {
                collect_case_labels(s, out);
            }
        }
        RawStmt::Case { value, sub } => {
            out.push(Some(*value));
            collect_case_labels(sub, out);
        }
        RawStmt::Default { sub } => {
            out.push(None);
            collect_case_labels(sub, out);
        }
        RawStmt::If { then_branch, else_branch, .. } => {
            collect_case_labels(then_branch, out);
            if let Some(b) = else_branch {
                collect_case_labels(b, out);
            }
        }
        RawStmt::While { body, .. } | RawStmt::DoWhile { body, .. } | RawStmt::For { body, .. } => {
            collect_case_labels(body, out)
        }
        RawStmt::Label { sub, .. } => collect_case_labels(sub, out),
        RawStmt::Switch { .. }
        | RawStmt::Decl { .. }
        | RawStmt::Expr(_)
        | RawStmt::Break
        | RawStmt::Continue
        | RawStmt::Goto { .. }
        | RawStmt::Return(_)
        | RawStmt::Null
        | RawStmt::Unsupported { .. } => {}
    }
}
