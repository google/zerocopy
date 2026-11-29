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

mod cfg_and_program;
mod lean_program;
mod lean_terms;

pub use self::cfg_and_program::{
    BinOp, Block, Body, EmitMeta, Expr, LocalDecl, Program, Signature, Stmt, Terminator, UnOp,
};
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
