// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Boundary values: integer kinds, `Ordering` values, and `TraceVal`.

use super::*;

/// Integer width and signedness matching `Trusted.MirAst.IntWidth × Bool`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum IntKind {
    U8,
    U16,
    U32,
    U64,
    U128,
    Usize,
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
}

impl IntKind {
    pub fn rust_name(self) -> &'static str {
        match self {
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::U128 => "u128",
            Self::Usize => "usize",
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::I128 => "i128",
            Self::Isize => "isize",
        }
    }

    pub fn lean_width(self) -> &'static str {
        match self {
            Self::U8 | Self::I8 => ".i8",
            Self::U16 | Self::I16 => ".i16",
            Self::U32 | Self::I32 => ".i32",
            Self::U64 | Self::I64 => ".i64",
            Self::U128 | Self::I128 => ".i128",
            Self::Usize | Self::Isize => ".isize",
        }
    }

    pub fn is_signed(self) -> bool {
        matches!(self, Self::I8 | Self::I16 | Self::I32 | Self::I64 | Self::I128 | Self::Isize)
    }

    pub fn bit_width(self) -> u32 {
        match self {
            Self::U8 | Self::I8 => 8,
            Self::U16 | Self::I16 => 16,
            Self::U32 | Self::I32 => 32,
            Self::U64 | Self::I64 | Self::Usize | Self::Isize => 64,
            Self::U128 | Self::I128 => 128,
        }
    }

    pub fn byte_width(self) -> usize {
        (self.bit_width() / 8) as usize
    }

    pub fn mask_bits(self, raw: u128) -> u128 {
        match self.bit_width() {
            128 => raw,
            w => raw & ((1u128 << w) - 1),
        }
    }

    pub fn to_lean_scalar(self, bits: u128) -> String {
        let masked = self.mask_bits(bits);
        let signed = if self.is_signed() { "true" } else { "false" };
        format!("⟨{}, {}, BitVec.ofNat 128 {}⟩", self.lean_width(), signed, masked)
    }

    pub fn format_rust_literal(self, bits: u128) -> String {
        let masked = self.mask_bits(bits);
        match self {
            Self::U8 => format!("{masked}u8"),
            Self::U16 => format!("{masked}u16"),
            Self::U32 => format!("{masked}u32"),
            Self::U64 => format!("{masked}u64"),
            Self::U128 => format!("{masked}u128"),
            Self::Usize => format!("{masked}usize"),
            Self::I8 => format!("({masked}u8 as i8)"),
            Self::I16 => format!("({masked}u16 as i16)"),
            Self::I32 => format!("({masked}u32 as i32)"),
            Self::I64 => format!("({masked}u64 as i64)"),
            Self::I128 => format!("({masked}u128 as i128)"),
            Self::Isize => format!("({masked}usize as isize)"),
        }
    }

    pub fn to_mir_eval_arg(self, bits: u128) -> String {
        let masked = self.mask_bits(bits);
        match self {
            Self::U8 => format!("u8:{masked}"),
            Self::U16 => format!("u16:{masked}"),
            Self::U32 => format!("u32:{masked}"),
            Self::U64 => format!("u64:{masked}"),
            Self::U128 => format!("u128:{masked}"),
            Self::Usize => format!("usize:{masked}"),
            Self::I8 => format!("i8:{}", masked as u8 as i8),
            Self::I16 => format!("i16:{}", masked as u16 as i16),
            Self::I32 => format!("i32:{}", masked as u32 as i32),
            Self::I64 => format!("i64:{}", masked as u64 as i64),
            Self::I128 => format!("i128:{}", masked as i128),
            Self::Isize => format!("isize:{}", masked as u64 as i64),
        }
    }

    pub fn from_width_signed(width: &str, signed: bool) -> Option<Self> {
        match (width, signed) {
            ("i8", false) => Some(Self::U8),
            ("i8", true) => Some(Self::I8),
            ("i16", false) => Some(Self::U16),
            ("i16", true) => Some(Self::I16),
            ("i32", false) => Some(Self::U32),
            ("i32", true) => Some(Self::I32),
            ("i64", false) => Some(Self::U64),
            ("i64", true) => Some(Self::I64),
            ("i128", false) => Some(Self::U128),
            ("i128", true) => Some(Self::I128),
            ("isize", false) => Some(Self::Usize),
            ("isize", true) => Some(Self::Isize),
            _ => None,
        }
    }
}

/// Mirror of `core::cmp::Ordering` / `Trusted.MirSemantics.OrderingVal`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum OrderingVal {
    Less,
    Equal,
    Greater,
}

impl OrderingVal {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Less => "less",
            Self::Equal => "equal",
            Self::Greater => "greater",
        }
    }

    pub fn to_lean_val(self) -> &'static str {
        match self {
            Self::Less => ".ordering .less",
            Self::Equal => ".ordering .equal",
            Self::Greater => ".ordering .greater",
        }
    }

    pub fn to_rust_expr(self) -> &'static str {
        match self {
            Self::Less => "core::cmp::Ordering::Less",
            Self::Equal => "core::cmp::Ordering::Equal",
            Self::Greater => "core::cmp::Ordering::Greater",
        }
    }
}

mod u128_as_string {
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S: Serializer>(val: &u128, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&val.to_string())
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<u128, D::Error> {
        let s = String::deserialize(deserializer)?;
        s.parse::<u128>().map_err(serde::de::Error::custom)
    }
}

/// Canonical boundary value exchanged between Rust, Miri, Lean, and `mir-eval`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "val_kind", rename_all = "snake_case")]
pub enum TraceVal {
    Scalar {
        kind: IntKind,
        #[serde(with = "u128_as_string")]
        bits: u128,
    },
    Bool {
        value: bool,
    },
    Char {
        scalar: u32,
    },
    Ordering {
        value: OrderingVal,
    },
    Unit,
    Enum {
        type_name: String,
        variant_name: String,
        variant_index: usize,
        #[serde(with = "u128_as_string")]
        discriminant: u128,
        #[serde(default)]
        tag_bytes: Option<usize>,
    },
    Tuple {
        fields: Vec<TraceVal>,
    },
    PaddedBytes {
        type_name: String,
        bytes: Vec<Option<u8>>,
    },
}

impl TraceVal {
    pub fn u32(v: u32) -> Self {
        Self::Scalar { kind: IntKind::U32, bits: u128::from(v) }
    }

    pub fn i32(v: i32) -> Self {
        Self::Scalar { kind: IntKind::I32, bits: u128::from(v as u32) }
    }

    pub fn u16(v: u16) -> Self {
        Self::Scalar { kind: IntKind::U16, bits: u128::from(v) }
    }

    pub fn u8(v: u8) -> Self {
        Self::Scalar { kind: IntKind::U8, bits: u128::from(v) }
    }

    pub fn usize_val(v: usize) -> Self {
        Self::Scalar { kind: IntKind::Usize, bits: v as u128 }
    }

    pub fn bool_val(value: bool) -> Self {
        Self::Bool { value }
    }

    /// Encode this [`TraceVal`] into canonical layout-aware boundary bytes
    /// (`Some(byte)` vs `None` padding), matching `capture_value_bytes` and
    /// `ITreeDriver.encodeBoundaryValBytes`.
    pub fn encode_boundary_bytes(&self) -> Vec<Option<u8>> {
        match self {
            Self::Scalar { kind, bits } => {
                let masked = kind.mask_bits(*bits);
                let le = masked.to_le_bytes();
                le[..kind.byte_width()].iter().copied().map(Some).collect()
            }
            Self::Bool { value } => vec![Some(u8::from(*value))],
            Self::Char { scalar } => scalar.to_le_bytes().into_iter().map(Some).collect(),
            Self::Ordering { value } => {
                let b: i8 = match value {
                    OrderingVal::Less => -1,
                    OrderingVal::Equal => 0,
                    OrderingVal::Greater => 1,
                };
                vec![Some(b as u8)]
            }
            Self::Unit => Vec::new(),
            Self::Enum { discriminant, tag_bytes, .. } => {
                let width = tag_bytes.unwrap_or(1).min(16);
                let le = discriminant.to_le_bytes();
                le[..width].iter().copied().map(Some).collect()
            }
            Self::Tuple { fields } => fields.iter().flat_map(Self::encode_boundary_bytes).collect(),
            Self::PaddedBytes { bytes, .. } => bytes.clone(),
        }
    }

    /// Compare two `TraceVal`s with canonical bit-masking and padding-mask
    /// semantics (`None` padding offsets never trigger spurious inequality).
    pub fn semantically_eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Scalar { kind: k1, bits: b1 }, Self::Scalar { kind: k2, bits: b2 }) => {
                k1 == k2 && k1.mask_bits(*b1) == k2.mask_bits(*b2)
            }
            (Self::Bool { value: a }, Self::Bool { value: b }) => a == b,
            (Self::Char { scalar: a }, Self::Char { scalar: b }) => a == b,
            (Self::Ordering { value: a }, Self::Ordering { value: b }) => a == b,
            (Self::Unit, Self::Unit) => true,
            (
                Self::Enum { variant_index: i1, discriminant: d1, .. },
                Self::Enum { variant_index: i2, discriminant: d2, .. },
            ) => i1 == i2 && d1 == d2,
            (Self::Tuple { fields: f1 }, Self::Tuple { fields: f2 }) => {
                f1.len() == f2.len() && f1.iter().zip(f2.iter()).all(|(a, b)| a.semantically_eq(b))
            }
            (Self::PaddedBytes { bytes: b1, .. }, Self::PaddedBytes { bytes: b2, .. }) => {
                b1.len() == b2.len()
                    && b1.iter().zip(b2.iter()).all(|(a, b)| match (a, b) {
                        (Some(x), Some(y)) => x == y,
                        (None, None) => true,
                        _ => false,
                    })
            }
            _ => false,
        }
    }
}
