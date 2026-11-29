// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Rust mirror of `Trusted.CppAst` (one variant per Lean constructor, with
//! identical field order) and its deterministic Lean rendering.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
};

use anneal_lower_common::{chunk, scc};

mod lean_program;
mod lean_terms;

pub(crate) use self::lean_terms::comment_text;
use self::lean_terms::{lean_bool, lean_ident_suffix, lean_list, lean_str};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Width {
    W8,
    W16,
    W32,
    W64,
    W128,
}

impl Width {
    pub fn from_bits(bits: u64) -> Option<Width> {
        Some(match bits {
            8 => Width::W8,
            16 => Width::W16,
            32 => Width::W32,
            64 => Width::W64,
            128 => Width::W128,
            _ => return None,
        })
    }

    pub fn bits(self) -> u32 {
        match self {
            Width::W8 => 8,
            Width::W16 => 16,
            Width::W32 => 32,
            Width::W64 => 64,
            Width::W128 => 128,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Sign {
    Signed,
    Unsigned,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SignedOverflowMode {
    IsoUB,
    Wrapv,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LangPolicy {
    pub pointer_width_bits: u64,
    pub char_is_signed: bool,
    pub strict_aliasing: bool,
    pub signed_overflow: SignedOverflowMode,
    pub exceptions_off: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Ty {
    Void,
    Bool,
    Int(Width, Sign, bool),
    Ptr(Box<Ty>, bool, bool, bool),
    Array(Box<Ty>, u64),
    Record(String),
}

impl Ty {
    pub const I32: Ty = Ty::Int(Width::W32, Sign::Signed, false);
    pub const U32: Ty = Ty::Int(Width::W32, Sign::Unsigned, false);
    pub const I64: Ty = Ty::Int(Width::W64, Sign::Signed, false);

    pub fn int_parts(&self) -> Option<(Width, Sign, bool)> {
        match self {
            Ty::Int(w, s, c) => Some((*w, *s, *c)),
            _ => None,
        }
    }

    pub fn pointee(&self) -> Option<&Ty> {
        match self {
            Ty::Ptr(p, ..) => Some(p),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldDecl {
    pub name: String,
    pub offset_bits: u64,
    pub bit_width: Option<u64>,
    pub ty: Ty,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordDef {
    pub record_id: String,
    pub is_union: bool,
    pub size_bytes: u64,
    pub align_bytes: u64,
    pub fields: Vec<FieldDecl>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Proj {
    Deref,
    Field(String, u32, Ty),
    Index(Ty, usize),
    /// Bit-field `(record, field index, offset bits, width, signed)`; last
    /// projection only.
    Bitfield(String, u32, u64, u64, bool),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Place {
    pub base: usize,
    pub projs: Vec<Proj>,
}

impl Place {
    pub fn local(base: usize) -> Place {
        Place { base, projs: vec![] }
    }

    pub fn with(mut self, p: Proj) -> Place {
        self.projs.push(p);
        self
    }
}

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
