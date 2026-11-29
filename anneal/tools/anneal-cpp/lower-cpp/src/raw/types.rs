// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Bundle, function, record, and type AST definitions for `RawCppBundle`.

use super::{expr_types::RawExpr, stmt::RawStmt};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RawLangPolicy {
    pub is_cplusplus: bool,
    pub lang_standard: String,
    pub pointer_width_bits: u64,
    pub char_is_signed: bool,
    pub strict_aliasing: bool,
    pub signed_overflow: String,
    pub exceptions_enabled: bool,
    pub fast_math: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RawType {
    Void,
    Bool,
    Int {
        bits: u64,
        signed: bool,
        is_char_like: bool,
    },
    Ptr {
        pointee: Box<RawType>,
        is_const: bool,
        is_restrict: bool,
        may_alias: bool,
    },
    Array {
        elem: Box<RawType>,
        len: u64,
    },
    Record {
        id: String,
    },
    /// C++ `std::nullptr_t` (pointer-sized; its only value is the null
    /// pointer).
    NullPtrT,
    /// C++ `T&` / `T&&` (lowered to a non-null pointer).
    Ref {
        pointee: Box<RawType>,
        is_const: bool,
        is_rvalue: bool,
        may_alias: bool,
    },
    Unsupported {
        desc: String,
    },
}

#[derive(Debug, Clone)]
pub struct RawField {
    pub name: String,
    pub offset_bits: u64,
    pub bit_width: Option<u64>,
    pub ty: RawType,
}

#[derive(Debug, Clone)]
pub struct RawRecord {
    pub id: String,
    pub is_union: bool,
    pub size_bytes: u64,
    pub align_bytes: u64,
    pub fields: Vec<RawField>,
    /// C++ only: direct base subobject record ids.
    pub base_ids: Vec<String>,
    /// C++ only: the record has a vtable (Rung 2).
    pub is_polymorphic: bool,
    /// C++ only: symbol of the non-trivial destructor, if any.
    pub dtor_symbol: Option<String>,
    /// C++ only: the record is trivially copyable (always true in C).
    pub is_trivially_copyable: bool,
    /// C++ only: the record or a subobject has a `mutable` field.
    pub has_mutable: bool,
    /// C++ only: the record or a subobject has a constructor that may observe
    /// `this` (or whose body is unavailable).
    pub has_address_dependent_ctor: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RawPassing {
    DirectInt { bits: u64 },
    ExtendInt { bits: u64 },
    DirectPtr,
    Ignore,
    Other { desc: String },
}

#[derive(Debug, Clone)]
pub struct RawAbiWitness {
    pub cc: String,
    pub return_passing: RawPassing,
    pub param_passing: Vec<RawPassing>,
}

#[derive(Debug, Clone)]
pub struct RawParam {
    pub name: String,
    pub ty: RawType,
    /// The implicit object parameter of a C++ method.
    pub is_this: bool,
    /// Non-null iff a by-value parameter has a non-trivial destructor.
    pub dtor_symbol: Option<String>,
}

/// What a C++ function is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MethodKind {
    Free,
    Method,
    Ctor,
    Dtor,
}

/// One constructor initializer, in execution order.
#[derive(Debug, Clone)]
pub enum RawCtorInit {
    Field { record_id: String, field_idx: u32, init: RawExpr },
    Base { record_id: String, offset_bytes: u64, init: RawExpr },
    Unsupported { desc: String },
}

/// A destructor that runs after a destructor body: a member (`field_idx`)
/// or a base subobject (`offset_bytes`).
#[derive(Debug, Clone)]
pub struct RawSubobjectDtor {
    pub record_id: String,
    pub field_idx: Option<u32>,
    pub offset_bytes: Option<u64>,
    pub dtor_symbol: String,
}

#[derive(Debug, Clone)]
pub struct RawFunction {
    pub symbol: String,
    pub unmangled_name: String,
    pub is_definition: bool,
    pub is_variadic: bool,
    pub return_ty: RawType,
    pub params: Vec<RawParam>,
    pub abi_witness: RawAbiWitness,
    pub body: Option<RawStmt>,
    pub is_extern_c: bool,
    pub method_kind: MethodKind,
    pub is_virtual: bool,
    pub is_trivial: bool,
    pub ctor_inits: Vec<RawCtorInit>,
    /// Member destructors (reverse declaration order), then base
    /// destructors.
    pub subobject_dtors: Vec<RawSubobjectDtor>,
}

#[derive(Debug, Clone)]
pub struct RawBundle {
    pub tu_main_file: String,
    pub target_triple: String,
    pub lang_policy: RawLangPolicy,
    pub records: Vec<RawRecord>,
    pub functions: Vec<RawFunction>,
}
