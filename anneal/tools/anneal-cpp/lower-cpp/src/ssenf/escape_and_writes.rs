// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! AST walks collecting escaped locals, glvalue roots, and written locals.

use super::*;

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

/// Collects every local variable directly written (whole or through a
/// subobject projection) inside `e`.
pub fn collect_written_vars_expr(e: &RawExpr, out: &mut HashSet<u32>) {
    fn collect_target_vars(target: &RawExpr, out: &mut HashSet<u32>) {
        match &target.kind {
            RawExprKind::VarRef { var_id, is_ref_binding: false, .. } => {
                out.insert(*var_id);
            }
            RawExprKind::Paren { sub }
            | RawExprKind::ExprWithCleanups { sub }
            | RawExprKind::MaterializeTemporary { sub, .. }
            | RawExprKind::BindTemporary { sub, .. } => collect_target_vars(sub, out),
            RawExprKind::Cast { sub, .. } if target.is_lvalue => collect_target_vars(sub, out),
            RawExprKind::Member { base, is_arrow: false, .. } => collect_target_vars(base, out),
            RawExprKind::ArraySubscript { base, .. } => {
                if let RawExprKind::Cast { kind: CastKind::ArrayToPointerDecay, sub } =
                    &strip_parens(base).kind
                {
                    collect_target_vars(sub, out);
                }
            }
            RawExprKind::Binary {
                op: BinaryOp::Assign | BinaryOp::CompoundAssign(_), lhs, ..
            } if target.is_lvalue => collect_target_vars(lhs, out),
            RawExprKind::Binary { op: BinaryOp::Comma, rhs, .. } if target.is_lvalue => {
                collect_target_vars(rhs, out)
            }
            RawExprKind::Conditional { then_expr, else_expr, .. } if target.is_lvalue => {
                collect_target_vars(then_expr, out);
                collect_target_vars(else_expr, out);
            }
            RawExprKind::Unary { op: UnaryOp::PreInc | UnaryOp::PreDec, sub }
                if target.is_lvalue =>
            {
                collect_target_vars(sub, out)
            }
            _ => {}
        }
    }

    match &e.kind {
        RawExprKind::Binary { op: BinaryOp::Assign | BinaryOp::CompoundAssign(_), lhs, .. } => {
            collect_target_vars(lhs, out);
        }
        RawExprKind::Unary {
            op: UnaryOp::PreInc | UnaryOp::PreDec | UnaryOp::PostInc | UnaryOp::PostDec,
            sub,
        } => {
            collect_target_vars(sub, out);
        }
        RawExprKind::Call {
            trivial_assign: true,
            implicit_object: Some(obj),
            implicit_object_is_ptr: false,
            ..
        } => {
            collect_target_vars(obj, out);
        }
        _ => {}
    }
    for child in children(e) {
        collect_written_vars_expr(child, out);
    }
}

/// Collects every local variable directly written inside `s`.
pub fn collect_written_vars_stmt(s: &RawStmt, out: &mut HashSet<u32>) {
    match s {
        RawStmt::Compound(v) | RawStmt::DeclGroup(v) => {
            for sub in v {
                collect_written_vars_stmt(sub, out);
            }
        }
        RawStmt::Decl { init: Some(i), .. } => collect_written_vars_expr(i, out),
        RawStmt::Expr(x) | RawStmt::Return(Some(x)) => collect_written_vars_expr(x, out),
        RawStmt::If { cond, then_branch, else_branch } => {
            collect_written_vars_expr(cond, out);
            collect_written_vars_stmt(then_branch, out);
            if let Some(b) = else_branch {
                collect_written_vars_stmt(b, out);
            }
        }
        RawStmt::While { cond, body } | RawStmt::DoWhile { body, cond } => {
            collect_written_vars_expr(cond, out);
            collect_written_vars_stmt(body, out);
        }
        RawStmt::For { init, cond, inc, body } => {
            if let Some(i) = init {
                collect_written_vars_stmt(i, out);
            }
            if let Some(c) = cond {
                collect_written_vars_expr(c, out);
            }
            if let Some(i) = inc {
                collect_written_vars_expr(i, out);
            }
            collect_written_vars_stmt(body, out);
        }
        RawStmt::Switch { cond, body } => {
            collect_written_vars_expr(cond, out);
            collect_written_vars_stmt(body, out);
        }
        RawStmt::Case { sub, .. } | RawStmt::Default { sub } | RawStmt::Label { sub, .. } => {
            collect_written_vars_stmt(sub, out)
        }
        RawStmt::Decl { init: None, .. }
        | RawStmt::Return(None)
        | RawStmt::Break
        | RawStmt::Continue
        | RawStmt::Goto { .. }
        | RawStmt::Null
        | RawStmt::Unsupported { .. } => {}
    }
}
