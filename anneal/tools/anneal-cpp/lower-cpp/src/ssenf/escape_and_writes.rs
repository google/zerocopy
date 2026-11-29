// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! AST walks collecting escaped locals, glvalue roots, and written locals.

use super::*;

mod writes;

pub use self::writes::{collect_written_vars_expr, collect_written_vars_stmt};

/// Collects every local whose address may escape: operands of `&`, arrays
/// that decay to pointers, and glvalues bound to C++ references or implicit
/// object parameters.
pub fn collect_escaped(e: &RawExpr, out: &mut HashSet<u32>) {
    match &e.kind {
        // `local_array[i]` decays the array only to index it; that is not an
        // escape of its address.
        RawExprKind::ArraySubscript { base, idx } => {
            if let RawExprKind::Cast { kind: CastKind::ArrayToPointerDecay, sub } =
                &strip_parens(base).kind
            {
                // Skip only the decay itself: `sub` may still escape locals
                // (a reference-returning call, a nested subscript, ...).
                collect_escaped(sub, out);
                collect_escaped(idx, out);
                return;
            }
        }
        RawExprKind::Unary { op: UnaryOp::AddrOf, sub }
        | RawExprKind::Cast { kind: CastKind::ArrayToPointerDecay, sub } => {
            collect_glvalue_root_vars(sub, out);
        }
        // C++: binding a reference or the implicit object parameter passes
        // the object's address.
        RawExprKind::Call {
            implicit_object, implicit_object_is_ptr, args, param_is_ref, ..
        } => {
            if let (Some(o), false) = (implicit_object, implicit_object_is_ptr) {
                collect_glvalue_root_vars(o, out);
            }
            for (a, r) in args.iter().zip(param_is_ref) {
                if *r {
                    collect_glvalue_root_vars(a, out);
                }
            }
        }
        RawExprKind::Construct { args, param_is_ref, .. } => {
            for (a, r) in args.iter().zip(param_is_ref) {
                if *r {
                    collect_glvalue_root_vars(a, out);
                }
            }
        }
        _ => {}
    }
    for child in children(e) {
        collect_escaped(child, out);
    }
}

/// Collects every local variable that glvalue `e` may designate (directly or
/// through a subobject projection, comma, conditional, or lvalue assignment):
/// taking its address, or binding a reference to it, lets the local be
/// accessed through memory or outlive the full-expression.
pub fn collect_glvalue_root_vars(e: &RawExpr, out: &mut HashSet<u32>) {
    match &e.kind {
        RawExprKind::VarRef { var_id, is_ref_binding: false, .. } => {
            out.insert(*var_id);
        }
        RawExprKind::Paren { sub }
        | RawExprKind::ExprWithCleanups { sub }
        | RawExprKind::MaterializeTemporary { sub, .. }
        | RawExprKind::BindTemporary { sub, .. } => collect_glvalue_root_vars(sub, out),
        RawExprKind::Cast { kind: CastKind::Noop | CastKind::DerivedToBase { .. }, sub }
            if e.is_lvalue =>
        {
            collect_glvalue_root_vars(sub, out)
        }
        RawExprKind::Member { base, is_arrow: false, .. } => collect_glvalue_root_vars(base, out),
        RawExprKind::ArraySubscript { base, .. } => {
            if let RawExprKind::Cast { kind: CastKind::ArrayToPointerDecay, sub } =
                &strip_parens(base).kind
            {
                collect_glvalue_root_vars(sub, out);
            }
        }
        // C++: assignment, prefix `++`/`--`, `,`, and `?:` can be glvalues.
        RawExprKind::Binary { op: BinaryOp::Assign | BinaryOp::CompoundAssign(_), lhs, .. }
            if e.is_lvalue =>
        {
            collect_glvalue_root_vars(lhs, out);
        }
        RawExprKind::Binary { op: BinaryOp::Comma, rhs, .. } if e.is_lvalue => {
            collect_glvalue_root_vars(rhs, out);
        }
        RawExprKind::Conditional { then_expr, else_expr, .. } if e.is_lvalue => {
            collect_glvalue_root_vars(then_expr, out);
            collect_glvalue_root_vars(else_expr, out);
        }
        RawExprKind::Unary { op: UnaryOp::PreInc | UnaryOp::PreDec, sub } if e.is_lvalue => {
            collect_glvalue_root_vars(sub, out);
        }
        RawExprKind::Call {
            trivial_assign: true,
            implicit_object: Some(obj),
            implicit_object_is_ptr: false,
            ..
        } if e.is_lvalue => {
            collect_glvalue_root_vars(obj, out);
        }
        _ => {}
    }
}

pub fn children(e: &RawExpr) -> Vec<&RawExpr> {
    match &e.kind {
        RawExprKind::IntLit { .. }
        | RawExprKind::BoolLit { .. }
        | RawExprKind::VarRef { .. }
        | RawExprKind::GlobalRef { .. }
        | RawExprKind::SizeofOrAlignof { .. }
        | RawExprKind::CxxThis
        | RawExprKind::NullptrLit
        | RawExprKind::ImplicitValueInit
        | RawExprKind::Unsupported { .. } => vec![],
        RawExprKind::Unary { sub, .. }
        | RawExprKind::Cast { sub, .. }
        | RawExprKind::ExprWithCleanups { sub }
        | RawExprKind::MaterializeTemporary { sub, .. }
        | RawExprKind::BindTemporary { sub, .. }
        | RawExprKind::BuiltinBitCast { sub, .. }
        | RawExprKind::Paren { sub } => vec![sub],
        RawExprKind::Construct { args, .. } => args.iter().collect(),
        RawExprKind::Binary { lhs, rhs, .. } => vec![lhs, rhs],
        RawExprKind::Conditional { cond, then_expr, else_expr } => {
            vec![cond, then_expr, else_expr]
        }
        RawExprKind::ArraySubscript { base, idx } => vec![base, idx],
        RawExprKind::Member { base, .. } => vec![base],
        RawExprKind::Call { args, implicit_object, .. } => {
            implicit_object.iter().map(|b| &**b).chain(args.iter()).collect()
        }
        RawExprKind::InitList { inits, .. } => inits.iter().collect(),
        RawExprKind::CompoundLiteral { init, .. } => vec![init],
    }
}
