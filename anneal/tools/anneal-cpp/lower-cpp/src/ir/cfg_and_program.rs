// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! C++ IR expressions, statements, CFG blocks, functions, and programs.

use super::{LangPolicy, Place, RecordDef, Sign, Ty, Width};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    BitNot,
    LogNot,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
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
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    ConstInt(Width, Sign, bool, i128),
    ConstBool(bool),
    NullPtr(Ty),
    ReadPlace(Place, Ty),
    AddrOf(Place, Ty),
    Unary(UnOp, Ty, Box<Expr>),
    Binary(BinOp, Ty, Box<Expr>, Box<Expr>),
    IntCast(Width, Sign, Width, Sign, bool, Box<Expr>),
    IntToBool(Box<Expr>),
    BoolToInt(Width, Sign, Box<Expr>),
    PtrAdd(Ty, Ty, Box<Expr>, Box<Expr>),
    PtrCast(Ty, Box<Expr>),
    /// `__builtin_bit_cast` from the first type to the second.
    BitCast(Ty, Ty, Box<Expr>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stmt {
    StorageLive(usize),
    StorageDead(usize),
    Assign(Place, Ty, Expr),
    /// C++ zero-initialization of a place.
    ZeroInit(Place, Ty),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Terminator {
    Goto(usize),
    Branch(Expr, usize, usize),
    Call(String, Vec<Expr>, Option<(Place, Ty)>, usize),
    Ret,
    Unreachable,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub term: Terminator,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LocalDecl {
    pub ty: Ty,
    pub is_param: bool,
    /// Source-level name, for comments only (not part of `Trusted.CppAst`).
    pub debug_name: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Signature {
    pub params: Vec<Ty>,
    pub ret: Ty,
    /// Itanium C++ ABI (C++ functions without `extern "C"`).
    pub abi_cxx: bool,
    /// Per parameter: a C++ reference or `this` (non-null pointer).
    pub param_non_null: Vec<bool>,
}

impl Signature {
    pub fn c(params: Vec<Ty>, ret: Ty) -> Signature {
        Signature { params, ret, abi_cxx: false, param_non_null: Vec::new() }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Body {
    pub identity: String,
    pub is_external: bool,
    pub sig: Signature,
    pub locals: Vec<LocalDecl>,
    pub blocks: Vec<Block>,
    pub entry_block: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Program {
    pub policy: LangPolicy,
    pub is_partial: bool,
    pub records: Vec<RecordDef>,
    pub bodies: Vec<Body>,
    pub entry_def_id: usize,
}

/// Header metadata recorded as comments in the generated file.
pub struct EmitMeta<'a> {
    pub namespace: &'a str,
    pub tu_main_file: &'a str,
    pub target_triple: &'a str,
    pub lang_standard: &'a str,
}
