// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Expression, operator, and cast AST definitions for `RawCppBundle`.

use super::types::RawType;

#[derive(Debug, Clone)]
pub struct RawExpr {
    pub ty: RawType,
    pub is_lvalue: bool,
    pub kind: RawExprKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
    Plus,
    Minus,
    BitNot,
    LogNot,
    AddrOf,
    Deref,
    PreInc,
    PreDec,
    PostInc,
    PostDec,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Shl,
    Shr,
    BitAnd,
    BitOr,
    BitXor,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    LogAnd,
    LogOr,
    Comma,
    Assign,
    /// Compound assignment `lhs op= rhs` with the arithmetic operator `op`.
    CompoundAssign(ArithOp),
}

/// The arithmetic operators that have a compound-assignment form.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArithOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Shl,
    Shr,
    BitAnd,
    BitOr,
    BitXor,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CastKind {
    LvalueToRvalue,
    IntegralCast,
    IntToBool,
    BoolToInt,
    BitCast,
    NullToPointer,
    ArrayToPointerDecay,
    PointerCast,
    Noop,
    ToVoid,
    PtrToBool,
    /// C++ derived-to-base conversion with the base subobject offset.
    DerivedToBase {
        offset_bytes: u64,
    },
    /// C++ conversion through a converting constructor (sub is `construct`).
    ConstructorConversion,
    /// C++ conversion through a conversion function (sub is a member call).
    UserDefinedConversion,
}

#[derive(Debug, Clone)]
pub enum RawExprKind {
    IntLit {
        value: i128,
    },
    BoolLit {
        value: bool,
    },
    VarRef {
        var_id: u32,
        is_param: bool,
        param_idx: Option<u32>,
        /// C++: the variable has reference type; the expression designates
        /// the referent.
        is_ref_binding: bool,
    },
    /// An object with static storage duration at file scope or `extern`
    /// (additive extension beyond the v1 node set).
    GlobalRef {
        symbol: String,
    },
    Unary {
        op: UnaryOp,
        sub: Box<RawExpr>,
    },
    Binary {
        op: BinaryOp,
        lhs: Box<RawExpr>,
        rhs: Box<RawExpr>,
        /// For compound assignment only: the usual-arithmetic-conversion type
        /// the left operand is converted to, and the type the operation is
        /// computed in (C11 6.5.16.2p3).
        compute_tys: Option<(RawType, RawType)>,
    },
    Conditional {
        cond: Box<RawExpr>,
        then_expr: Box<RawExpr>,
        else_expr: Box<RawExpr>,
    },
    Cast {
        kind: CastKind,
        sub: Box<RawExpr>,
    },
    ArraySubscript {
        base: Box<RawExpr>,
        idx: Box<RawExpr>,
    },
    Member {
        base: Box<RawExpr>,
        is_arrow: bool,
        field_name: String,
        record_id: String,
        field_idx: u32,
        is_bitfield: bool,
    },
    Call {
        callee_symbol: Option<String>,
        args: Vec<RawExpr>,
        is_indirect: bool,
        is_builtin: bool,
        /// C++ member call: the object expression (a pointer when
        /// `implicit_object_is_ptr`, else a glvalue).
        implicit_object: Option<Box<RawExpr>>,
        implicit_object_is_ptr: bool,
        is_virtual: bool,
        /// Per declared parameter (excluding `this`): binds a reference.
        param_is_ref: Vec<bool>,
        returns_ref: bool,
        /// Trivial copy/move assignment operator (a byte copy).
        trivial_assign: bool,
    },
    InitList {
        inits: Vec<RawExpr>,
        is_transparent: bool,
        has_union_field: bool,
        /// Initializer of the array elements after `inits`.
        array_filler: Option<Box<RawExpr>>,
    },
    /// C99 compound literal `(T){...}`: an unnamed object initialized by
    /// `init`.
    CompoundLiteral {
        init: Box<RawExpr>,
        is_file_scope: bool,
    },
    /// C++ `this`.
    CxxThis,
    /// C++ `nullptr` (its `ty` is `std::nullptr_t`, emitted as unsupported).
    NullptrLit,
    /// Value-initialization (zero) of `ty`.
    ImplicitValueInit,
    /// Full-expression boundary for C++ temporaries.
    ExprWithCleanups {
        sub: Box<RawExpr>,
    },
    MaterializeTemporary {
        sub: Box<RawExpr>,
        lifetime_extended: bool,
        dtor_symbol: Option<String>,
    },
    /// A temporary whose destructor runs at the end of the full-expression.
    BindTemporary {
        sub: Box<RawExpr>,
        dtor_symbol: String,
    },
    Construct {
        ctor_symbol: String,
        record_id: String,
        args: Vec<RawExpr>,
        param_is_ref: Vec<bool>,
        is_trivial: bool,
        is_copy_or_move: bool,
        is_default: bool,
        zero_init: bool,
        is_array_construct: bool,
        is_complete: bool,
    },
    /// `__builtin_bit_cast(ty, sub)`; `sub` is a glvalue of `from_ty`.
    BuiltinBitCast {
        sub: Box<RawExpr>,
        from_ty: RawType,
    },
    SizeofOrAlignof {
        value_bytes: u64,
    },
    Paren {
        sub: Box<RawExpr>,
    },
    Unsupported {
        desc: String,
    },
}
