// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Canonical MIR values: integer kinds, `Ordering`, and [`MirValue`].

use std::fmt;

use serde::{Deserialize, Serialize};

/// Canonical integer widths and signedness admitted in Profile v1 (`x86_64`).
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
    /// Bit width on the Stage-1 pinned target (`x86_64`, 64-bit pointer width).
    pub const fn bits(self) -> u32 {
        match self {
            Self::U8 | Self::I8 => 8,
            Self::U16 | Self::I16 => 16,
            Self::U32 | Self::I32 => 32,
            Self::U64 | Self::I64 | Self::Usize | Self::Isize => 64,
            Self::U128 | Self::I128 => 128,
        }
    }

    pub const fn is_signed(self) -> bool {
        matches!(self, Self::I8 | Self::I16 | Self::I32 | Self::I64 | Self::I128 | Self::Isize)
    }

    pub const fn mask(self) -> u128 {
        match self.bits() {
            128 => u128::MAX,
            n => (1u128 << n) - 1,
        }
    }

    pub const fn rust_name(self) -> &'static str {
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

    pub const fn lean_width(self) -> &'static str {
        match self {
            Self::U8 | Self::I8 => ".i8",
            Self::U16 | Self::I16 => ".i16",
            Self::U32 | Self::I32 => ".i32",
            Self::U64 | Self::I64 => ".i64",
            Self::U128 | Self::I128 => ".i128",
            Self::Usize | Self::Isize => ".isize",
        }
    }

    pub fn parse_rust_name(raw: &str) -> Result<Self, String> {
        match raw.trim() {
            "u8" => Ok(Self::U8),
            "u16" => Ok(Self::U16),
            "u32" => Ok(Self::U32),
            "u64" => Ok(Self::U64),
            "u128" => Ok(Self::U128),
            "usize" => Ok(Self::Usize),
            "i8" => Ok(Self::I8),
            "i16" => Ok(Self::I16),
            "i32" => Ok(Self::I32),
            "i64" => Ok(Self::I64),
            "i128" => Ok(Self::I128),
            "isize" => Ok(Self::Isize),
            other => Err(format!("unknown integer kind {other:?}")),
        }
    }

    pub fn from_lean_parts(width: &str, signed: bool) -> Result<Self, String> {
        match (width, signed) {
            ("i8", false) => Ok(Self::U8),
            ("i8", true) => Ok(Self::I8),
            ("i16", false) => Ok(Self::U16),
            ("i16", true) => Ok(Self::I16),
            ("i32", false) => Ok(Self::U32),
            ("i32", true) => Ok(Self::I32),
            ("i64", false) => Ok(Self::U64),
            ("i64", true) => Ok(Self::I64),
            ("i128", false) => Ok(Self::U128),
            ("i128", true) => Ok(Self::I128),
            ("isize", false) => Ok(Self::Usize),
            ("isize", true) => Ok(Self::Isize),
            _ => Err(format!("invalid Lean scalar descriptor ({width:?}, signed={signed})")),
        }
    }

    pub const fn to_signed_i128(self, bits: u128) -> i128 {
        let masked = bits & self.mask();
        let shift = 128 - self.bits();
        ((masked << shift) as i128) >> shift
    }

    /// Parse a decimal literal into canonical low `bits`, rejecting overflow.
    pub fn parse_decimal_bits(self, raw: &str) -> Result<u128, String> {
        let s = raw.trim();
        if self.is_signed() {
            let parsed = s
                .parse::<i128>()
                .map_err(|e| format!("invalid {} literal {raw:?}: {e}", self.rust_name()))?;
            let min = match self.bits() {
                128 => i128::MIN,
                n => -(1i128 << (n - 1)),
            };
            let max = match self.bits() {
                128 => i128::MAX,
                n => (1i128 << (n - 1)) - 1,
            };
            if parsed < min || parsed > max {
                return Err(format!(
                    "literal {parsed} out of range [{min}..={max}] for {}",
                    self.rust_name()
                ));
            }
            Ok((parsed as u128) & self.mask())
        } else {
            let parsed = s
                .parse::<u128>()
                .map_err(|e| format!("invalid {} literal {raw:?}: {e}", self.rust_name()))?;
            if parsed > self.mask() {
                return Err(format!(
                    "literal {parsed} exceeds {} max {}",
                    self.rust_name(),
                    self.mask()
                ));
            }
            Ok(parsed)
        }
    }

    /// Format canonical bits as decimal matching the integer's signedness.
    pub fn format_decimal(self, bits: u128) -> String {
        if self.is_signed() {
            self.to_signed_i128(bits).to_string()
        } else {
            (bits & self.mask()).to_string()
        }
    }

    /// Format a valid Rust literal expression with explicit type suffix.
    pub fn format_rust_literal(self, bits: u128) -> String {
        if self == Self::I128 && self.to_signed_i128(bits) == i128::MIN {
            return "i128::MIN".to_owned();
        }
        if self == Self::I64 && self.to_signed_i128(bits) == i64::MIN as i128 {
            return "i64::MIN".to_owned();
        }
        if self.is_signed() {
            format!("({}{})", self.to_signed_i128(bits), self.rust_name())
        } else {
            format!("{}{}", bits & self.mask(), self.rust_name())
        }
    }

    pub fn to_lean_scalar(self, bits: u128) -> String {
        let masked = bits & self.mask();
        let signed = if self.is_signed() { "true" } else { "false" };
        format!("⟨{}, {}, BitVec.ofNat 128 {}⟩", self.lean_width(), signed, masked)
    }

    pub fn to_mir_eval_arg(self, bits: u128) -> String {
        format!("{}:{}", self.rust_name(), self.format_decimal(bits))
    }
}

/// Canonical `core::cmp::Ordering` runtime value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum OrderingKind {
    Less,
    Equal,
    Greater,
}

impl OrderingKind {
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "less" => Ok(Self::Less),
            "equal" => Ok(Self::Equal),
            "greater" => Ok(Self::Greater),
            _ => Err(format!("invalid Ordering value {raw:?}")),
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Less => "less",
            Self::Equal => "equal",
            Self::Greater => "greater",
        }
    }

    pub const fn to_lean_val(self) -> &'static str {
        match self {
            Self::Less => ".ordering .less",
            Self::Equal => ".ordering .equal",
            Self::Greater => ".ordering .greater",
        }
    }

    pub const fn to_rust_expr(self) -> &'static str {
        match self {
            Self::Less => "core::cmp::Ordering::Less",
            Self::Equal => "core::cmp::Ordering::Equal",
            Self::Greater => "core::cmp::Ordering::Greater",
        }
    }
}

/// Canonical Profile v1 runtime boundary value comparable across all legs.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum MirValue {
    Int {
        int_kind: IntKind,
        /// Low `int_kind.bits()` canonically masked in decimal or `u128`.
        #[serde(serialize_with = "serialize_u128_str", deserialize_with = "deserialize_u128_str")]
        bits: u128,
    },
    Bool {
        value: bool,
    },
    Char {
        scalar: u32,
    },
    Ordering {
        value: OrderingKind,
    },
    Unit,
    OverflowPair {
        int_kind: IntKind,
        #[serde(serialize_with = "serialize_u128_str", deserialize_with = "deserialize_u128_str")]
        bits: u128,
        overflow: bool,
    },
    Enum {
        enum_type: String,
        variant: String,
        variant_index: usize,
    },
}

fn serialize_u128_str<S: serde::Serializer>(val: &u128, ser: S) -> Result<S::Ok, S::Error> {
    ser.serialize_str(&val.to_string())
}

fn deserialize_u128_str<'de, D: serde::Deserializer<'de>>(de: D) -> Result<u128, D::Error> {
    let raw = String::deserialize(de)?;
    raw.parse::<u128>().map_err(serde::de::Error::custom)
}

impl fmt::Display for MirValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Int { int_kind, bits } => {
                write!(f, "{}:{}", int_kind.rust_name(), int_kind.format_decimal(*bits))
            }
            Self::Bool { value } => write!(f, "bool:{value}"),
            Self::Char { scalar } => write!(f, "char:U+{scalar:04X}"),
            Self::Ordering { value } => write!(f, "ordering:{}", value.as_str()),
            Self::Unit => f.write_str("unit:()"),
            Self::OverflowPair { int_kind, bits, overflow } => {
                write!(f, "({}, {})", int_kind.format_rust_literal(*bits), overflow)
            }
            Self::Enum { enum_type, variant, variant_index } => {
                write!(f, "{enum_type}::{variant}#v{variant_index}")
            }
        }
    }
}
