// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure AST predicates, constant-init checks, and operator helpers.

use super::policy::convert;
use crate::{
    error::{unsupported, Result},
    ir::{BinOp, Expr, Sign, Ty, UnOp, Width},
    raw::{ArithOp, BinaryOp, CastKind, RawExpr, RawExprKind, RawStmt, UnaryOp},
};

pub(super) fn arith_binop(a: ArithOp) -> BinOp {
    match a {
        ArithOp::Add => BinOp::Add,
        ArithOp::Sub => BinOp::Sub,
        ArithOp::Mul => BinOp::Mul,
        ArithOp::Div => BinOp::Div,
        ArithOp::Rem => BinOp::Rem,
        ArithOp::Shl => BinOp::Shl,
        ArithOp::Shr => BinOp::Shr,
        ArithOp::BitAnd => BinOp::BitAnd,
        ArithOp::BitOr => BinOp::BitOr,
        ArithOp::BitXor => BinOp::BitXor,
    }
}

/// Pure integer constant expressions (as accepted for the ignored second
/// argument of `__builtin_expect`).
pub(super) fn is_pure_int_const(e: &RawExpr) -> bool {
    match &e.kind {
        RawExprKind::IntLit { .. } | RawExprKind::SizeofOrAlignof { .. } => true,
        RawExprKind::Paren { sub } => is_pure_int_const(sub),
        RawExprKind::Cast { kind: CastKind::IntegralCast | CastKind::Noop, sub } => {
            is_pure_int_const(sub)
        }
        RawExprKind::Unary { op: UnaryOp::Minus | UnaryOp::Plus | UnaryOp::BitNot, sub } => {
            is_pure_int_const(sub)
        }
        _ => false,
    }
}

pub(super) fn strip_parens(e: &RawExpr) -> &RawExpr {
    match &e.kind {
        RawExprKind::Paren { sub } => strip_parens(sub),
        _ => e,
    }
}

/// `p - n` as `p + (-n)`: the offset is widened to `int64_t` and negated.
/// An unsigned 64-bit or a 128-bit offset is rejected, since widening could
/// change its value (`(size_t)-1` would become `-1`) and so turn an
/// out-of-bounds subtraction into an in-bounds one. Negating `INT64_MIN`
/// overflows (undefined under ISO rules), and under `-fwrapv` yields an
/// offset of the same magnitude, which no allocation can accommodate in
/// either direction.
pub(super) fn negated_offset(n: Expr, nt: &Ty) -> Result<Expr> {
    match nt {
        Ty::Int(Width::W128, ..) | Ty::Int(Width::W64, Sign::Unsigned, _) => {
            unsupported(format!("pointer subtraction of a {nt:?} offset"))
        }
        _ => Ok(Expr::Unary(UnOp::Neg, Ty::I64, Box::new(convert(n, nt, &Ty::I64)?))),
    }
}

/// A null pointer constant with no side effects: `nullptr`, a pure integer
/// constant, or such a constant under no-op or null conversions.
pub(super) fn is_null_pointer_constant(e: &RawExpr) -> bool {
    match &e.kind {
        RawExprKind::NullptrLit => true,
        RawExprKind::Paren { sub }
        | RawExprKind::Cast { kind: CastKind::Noop | CastKind::NullToPointer, sub } => {
            is_null_pointer_constant(sub)
        }
        _ => is_pure_int_const(e),
    }
}

/// The comparison operator of a relational or equality expression.
pub(super) fn comparison_op(op: BinaryOp) -> Option<BinOp> {
    Some(match op {
        BinaryOp::Eq => BinOp::Eq,
        BinaryOp::Ne => BinOp::Ne,
        BinaryOp::Lt => BinOp::Lt,
        BinaryOp::Le => BinOp::Le,
        BinaryOp::Gt => BinOp::Gt,
        BinaryOp::Ge => BinOp::Ge,
        _ => return None,
    })
}

/// Initializers a function-local `static` may have: literals combined by
/// pure operators and conversions, possibly in (nested) initializer lists.
/// The extractor already requires a constant initializer; this re-checks
/// that the lowered initializer reads no object and calls nothing.
pub(super) fn is_constant_init(e: &RawExpr) -> bool {
    match &e.kind {
        RawExprKind::IntLit { .. }
        | RawExprKind::BoolLit { .. }
        | RawExprKind::SizeofOrAlignof { .. }
        | RawExprKind::NullptrLit
        | RawExprKind::ImplicitValueInit => true,
        RawExprKind::Paren { sub } => is_constant_init(sub),
        RawExprKind::Cast {
            kind:
                CastKind::IntegralCast
                | CastKind::IntToBool
                | CastKind::BoolToInt
                | CastKind::NullToPointer
                | CastKind::Noop,
            sub,
        } => !e.is_lvalue && is_constant_init(sub),
        RawExprKind::Unary {
            op: UnaryOp::Plus | UnaryOp::Minus | UnaryOp::BitNot | UnaryOp::LogNot,
            sub,
        } => is_constant_init(sub),
        RawExprKind::Binary { op, lhs, rhs, .. } => {
            !matches!(op, BinaryOp::Assign | BinaryOp::CompoundAssign(_) | BinaryOp::Comma)
                && is_constant_init(lhs)
                && is_constant_init(rhs)
        }
        RawExprKind::Conditional { cond, then_expr, else_expr } => {
            is_constant_init(cond) && is_constant_init(then_expr) && is_constant_init(else_expr)
        }
        RawExprKind::InitList { inits, array_filler, .. } => {
            inits.iter().all(is_constant_init)
                && array_filler.as_deref().is_none_or(is_constant_init)
        }
        _ => false,
    }
}

/// Function-local `static const` declarations of a body, in source order.
pub(super) fn collect_static_consts<'r>(s: &'r RawStmt, out: &mut Vec<&'r RawStmt>) {
    match s {
        RawStmt::Compound(v) | RawStmt::DeclGroup(v) => {
            for s in v {
                collect_static_consts(s, out);
            }
        }
        RawStmt::Decl { is_static_const: true, .. } => out.push(s),
        RawStmt::If { then_branch, else_branch, .. } => {
            collect_static_consts(then_branch, out);
            if let Some(b) = else_branch {
                collect_static_consts(b, out);
            }
        }
        RawStmt::For { init, body, .. } => {
            if let Some(i) = init {
                collect_static_consts(i, out);
            }
            collect_static_consts(body, out);
        }
        RawStmt::While { body, .. }
        | RawStmt::DoWhile { body, .. }
        | RawStmt::Switch { body, .. }
        | RawStmt::Case { sub: body, .. }
        | RawStmt::Default { sub: body }
        | RawStmt::Label { sub: body, .. } => collect_static_consts(body, out),
        RawStmt::Decl { .. }
        | RawStmt::Expr(_)
        | RawStmt::Break
        | RawStmt::Continue
        | RawStmt::Goto { .. }
        | RawStmt::Return(_)
        | RawStmt::Null
        | RawStmt::Unsupported { .. } => {}
    }
}

/// Whether initializing an object from `e` (as `FnLower::init_into` does)
/// calls a non-trivial constructor on the object or one of its subobjects,
/// which receives its address as `this` and may store it anywhere.
pub(super) fn init_constructs_in_place(e: &RawExpr) -> bool {
    match &e.kind {
        RawExprKind::Construct { is_trivial, .. } => !*is_trivial,
        RawExprKind::Paren { sub }
        | RawExprKind::ExprWithCleanups { sub }
        | RawExprKind::BindTemporary { sub, .. } => init_constructs_in_place(sub),
        RawExprKind::Cast { kind: CastKind::Noop | CastKind::ConstructorConversion, sub }
            if !e.is_lvalue =>
        {
            init_constructs_in_place(sub)
        }
        RawExprKind::CompoundLiteral { init, is_file_scope: false } if !e.is_lvalue => {
            init_constructs_in_place(init)
        }
        RawExprKind::InitList { inits, array_filler, .. } => {
            inits.iter().any(init_constructs_in_place)
                || array_filler.as_deref().is_some_and(init_constructs_in_place)
        }
        RawExprKind::Binary { op: BinaryOp::Comma, lhs, rhs, .. } => {
            init_constructs_in_place(lhs) || init_constructs_in_place(rhs)
        }
        RawExprKind::Conditional { cond, then_expr, else_expr } => {
            init_constructs_in_place(cond)
                || init_constructs_in_place(then_expr)
                || init_constructs_in_place(else_expr)
        }
        _ => false,
    }
}
