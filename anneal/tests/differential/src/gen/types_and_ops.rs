// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use super::*;

/// Crate-local fieldless enum kind declared in [`GEN_ENUM_PREAMBLE`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GenEnumKind {
    SignedTag,
    UnsignedTag,
    SoloRepr,
    ZstUnit,
}

impl GenEnumKind {
    pub const ALL: [Self; 4] = [Self::SignedTag, Self::UnsignedTag, Self::SoloRepr, Self::ZstUnit];

    pub const fn rust_name(self) -> &'static str {
        match self {
            Self::SignedTag => "GenSignedTag",
            Self::UnsignedTag => "GenUnsignedTag",
            Self::SoloRepr => "GenSoloRepr",
            Self::ZstUnit => "GenZstUnit",
        }
    }

    pub const fn variants(self) -> &'static [&'static str] {
        match self {
            Self::SignedTag => &["NegFive", "Zero", "Four", "ThreeHundred"],
            Self::UnsignedTag => &["Alpha", "Beta", "Gamma"],
            Self::SoloRepr => &["Only"],
            Self::ZstUnit => &["Only"],
        }
    }

    pub fn mir_value(self, variant_index: usize) -> MirValue {
        let variants = self.variants();
        let idx = variant_index % variants.len();
        MirValue::Enum {
            enum_type: self.rust_name().to_owned(),
            variant: variants[idx].to_owned(),
            variant_index: idx,
        }
    }
}

/// Profile v1 typed value/expression kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GenType {
    Int(IntKind),
    Bool,
    Char,
    Ordering,
    Unit,
    Enum(GenEnumKind),
}

impl GenType {
    pub fn rust_name(self) -> String {
        match self {
            Self::Int(k) => k.rust_name().to_owned(),
            Self::Bool => "bool".to_owned(),
            Self::Char => "char".to_owned(),
            Self::Ordering => "core::cmp::Ordering".to_owned(),
            Self::Unit => "()".to_owned(),
            Self::Enum(e) => e.rust_name().to_owned(),
        }
    }

    /// Construct a canonical zero/default [`MirValue`] shape for return-type
    /// printing and literal simplification.
    pub fn default_mir_value(self) -> MirValue {
        match self {
            Self::Int(int_kind) => MirValue::Int { int_kind, bits: 0 },
            Self::Bool => MirValue::Bool { value: false },
            Self::Char => MirValue::Char { scalar: u32::from(b'A') },
            Self::Ordering => MirValue::Ordering { value: OrderingKind::Equal },
            Self::Unit => MirValue::Unit,
            Self::Enum(e) => e.mir_value(0),
        }
    }

    pub const fn is_int_like(self) -> bool {
        matches!(self, Self::Int(_) | Self::Bool | Self::Char)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GenArithOp {
    Add,
    Sub,
    Mul,
    BitAnd,
    BitOr,
    BitXor,
}

impl GenArithOp {
    pub const ALL: [Self; 6] =
        [Self::Add, Self::Sub, Self::Mul, Self::BitAnd, Self::BitOr, Self::BitXor];

    pub const fn rust_sym(self) -> &'static str {
        match self {
            Self::Add => "+",
            Self::Sub => "-",
            Self::Mul => "*",
            Self::BitAnd => "&",
            Self::BitOr => "|",
            Self::BitXor => "^",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GenShiftOp {
    Shl,
    Shr,
}

impl GenShiftOp {
    pub const fn rust_sym(self) -> &'static str {
        match self {
            Self::Shl => "<<",
            Self::Shr => ">>",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GenSysrootNumOp {
    UncheckedAdd,
    UncheckedSub,
    UncheckedMul,
    WrappingAdd,
    WrappingSub,
    WrappingMul,
}

impl GenSysrootNumOp {
    pub const ALL: [Self; 6] = [
        Self::UncheckedAdd,
        Self::UncheckedSub,
        Self::UncheckedMul,
        Self::WrappingAdd,
        Self::WrappingSub,
        Self::WrappingMul,
    ];

    pub const USIZE_SAFE: [Self; 5] = [
        Self::UncheckedAdd,
        Self::UncheckedMul,
        Self::WrappingAdd,
        Self::WrappingSub,
        Self::WrappingMul,
    ];

    pub const fn is_unchecked(self) -> bool {
        matches!(self, Self::UncheckedAdd | Self::UncheckedSub | Self::UncheckedMul)
    }

    pub const fn method_name(self) -> &'static str {
        match self {
            Self::UncheckedAdd => "unchecked_add",
            Self::UncheckedSub => "unchecked_sub",
            Self::UncheckedMul => "unchecked_mul",
            Self::WrappingAdd => "wrapping_add",
            Self::WrappingSub => "wrapping_sub",
            Self::WrappingMul => "wrapping_mul",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GenUnOp {
    Not,
    Neg,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GenCmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl GenCmpOp {
    pub const ALL: [Self; 6] = [Self::Eq, Self::Ne, Self::Lt, Self::Le, Self::Gt, Self::Ge];

    pub const fn rust_sym(self) -> &'static str {
        match self {
            Self::Eq => "==",
            Self::Ne => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GenBoolBinOp {
    And,
    Or,
    BitAnd,
    BitOr,
    BitXor,
}

impl GenBoolBinOp {
    pub const ALL: [Self; 5] = [Self::And, Self::Or, Self::BitAnd, Self::BitOr, Self::BitXor];

    pub const fn rust_sym(self) -> &'static str {
        match self {
            Self::And => "&&",
            Self::Or => "||",
            Self::BitAnd => "&",
            Self::BitOr => "|",
            Self::BitXor => "^",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gen_types_enums_and_ops_cover_names_defaults_and_symbols() {
        use GenType::*;
        assert_eq!(
            GenEnumKind::ALL.map(GenEnumKind::rust_name).join(","),
            "GenSignedTag,GenUnsignedTag,GenSoloRepr,GenZstUnit"
        );
        assert_eq!(GenEnumKind::UnsignedTag.variants(), ["Alpha", "Beta", "Gamma"]);
        let mv = GenEnumKind::SignedTag.mir_value(5);
        assert!(
            matches!(mv, MirValue::Enum { ref enum_type, ref variant, variant_index: 1 } if enum_type == "GenSignedTag" && variant == "Zero")
        );
        let tys = [Int(IntKind::U16), Bool, Char, Ordering, Unit, Enum(GenEnumKind::ZstUnit)];
        assert_eq!(
            tys.map(|t| t.rust_name()).join(","),
            "u16,bool,char,core::cmp::Ordering,(),GenZstUnit"
        );
        assert_eq!(tys.map(GenType::is_int_like), [true, true, true, false, false, false]);
        assert_eq!(Char.default_mir_value(), MirValue::Char { scalar: 65 });
        assert_eq!(Ordering.default_mir_value(), MirValue::Ordering { value: OrderingKind::Equal });
        assert_eq!(Unit.default_mir_value(), MirValue::Unit);
        assert_eq!(GenArithOp::ALL.map(GenArithOp::rust_sym), ["+", "-", "*", "&", "|", "^"]);
        assert_eq!([GenShiftOp::Shl, GenShiftOp::Shr].map(GenShiftOp::rust_sym), ["<<", ">>"]);
        let sn = GenSysrootNumOp::ALL;
        assert_eq!(sn.map(GenSysrootNumOp::is_unchecked), [true, true, true, false, false, false]);
        assert_eq!(
            sn.map(GenSysrootNumOp::method_name).join(","),
            "unchecked_add,unchecked_sub,unchecked_mul,wrapping_add,wrapping_sub,wrapping_mul"
        );
        assert!(!GenSysrootNumOp::USIZE_SAFE.contains(&GenSysrootNumOp::UncheckedSub));
        assert_ne!(GenUnOp::Not, GenUnOp::Neg);
        assert_eq!(GenCmpOp::ALL.map(GenCmpOp::rust_sym), ["==", "!=", "<", "<=", ">", ">="]);
        assert_eq!(GenBoolBinOp::ALL.map(GenBoolBinOp::rust_sym), ["&&", "||", "&", "|", "^"]);
    }
}
