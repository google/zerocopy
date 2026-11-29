// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Operator and cast-kind JSON parsers for `RawCppBundle`.

use super::super::*;

pub(super) fn unary_op(s: &str) -> Result<UnaryOp> {
    Ok(match s {
        "plus" => UnaryOp::Plus,
        "minus" => UnaryOp::Minus,
        "bit_not" => UnaryOp::BitNot,
        "log_not" => UnaryOp::LogNot,
        "addr_of" => UnaryOp::AddrOf,
        "deref" => UnaryOp::Deref,
        "pre_inc" => UnaryOp::PreInc,
        "pre_dec" => UnaryOp::PreDec,
        "post_inc" => UnaryOp::PostInc,
        "post_dec" => UnaryOp::PostDec,
        other => return schema(format!("unknown unary op `{other}`")),
    })
}

pub(super) fn binary_op(s: &str) -> Result<BinaryOp> {
    use ArithOp as A;
    Ok(match s {
        "add" => BinaryOp::Add,
        "sub" => BinaryOp::Sub,
        "mul" => BinaryOp::Mul,
        "div" => BinaryOp::Div,
        "rem" => BinaryOp::Rem,
        "shl" => BinaryOp::Shl,
        "shr" => BinaryOp::Shr,
        "bit_and" => BinaryOp::BitAnd,
        "bit_or" => BinaryOp::BitOr,
        "bit_xor" => BinaryOp::BitXor,
        "eq" => BinaryOp::Eq,
        "ne" => BinaryOp::Ne,
        "lt" => BinaryOp::Lt,
        "le" => BinaryOp::Le,
        "gt" => BinaryOp::Gt,
        "ge" => BinaryOp::Ge,
        "log_and" => BinaryOp::LogAnd,
        "log_or" => BinaryOp::LogOr,
        "comma" => BinaryOp::Comma,
        "assign" => BinaryOp::Assign,
        "add_assign" => BinaryOp::CompoundAssign(A::Add),
        "sub_assign" => BinaryOp::CompoundAssign(A::Sub),
        "mul_assign" => BinaryOp::CompoundAssign(A::Mul),
        "div_assign" => BinaryOp::CompoundAssign(A::Div),
        "rem_assign" => BinaryOp::CompoundAssign(A::Rem),
        "shl_assign" => BinaryOp::CompoundAssign(A::Shl),
        "shr_assign" => BinaryOp::CompoundAssign(A::Shr),
        "and_assign" => BinaryOp::CompoundAssign(A::BitAnd),
        "or_assign" => BinaryOp::CompoundAssign(A::BitOr),
        "xor_assign" => BinaryOp::CompoundAssign(A::BitXor),
        other => return schema(format!("unknown binary op `{other}`")),
    })
}

pub(super) fn cast_kind(s: &str) -> Option<CastKind> {
    Some(match s {
        "lvalue_to_rvalue" => CastKind::LvalueToRvalue,
        "integral_cast" => CastKind::IntegralCast,
        "int_to_bool" => CastKind::IntToBool,
        "bool_to_int" => CastKind::BoolToInt,
        "bit_cast" => CastKind::BitCast,
        "null_to_pointer" => CastKind::NullToPointer,
        "array_to_pointer_decay" => CastKind::ArrayToPointerDecay,
        "pointer_cast" => CastKind::PointerCast,
        "noop" => CastKind::Noop,
        "to_void" => CastKind::ToVoid,
        "ptr_to_bool" => CastKind::PtrToBool,
        "constructor_conversion" => CastKind::ConstructorConversion,
        "user_defined_conversion" => CastKind::UserDefinedConversion,
        _ => return None,
    })
}
