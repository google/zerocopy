// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Manifest value specifications and their conversion to `MirValue`s.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::verdict::{IntKind, MirValue, OrderingKind};

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct RawValueSpec {
    kind: String,
    value: Option<String>,
    int_kind: Option<String>,
    int_value: Option<String>,
    overflow: Option<bool>,
    enum_type: Option<String>,
    variant: Option<String>,
    variant_index: Option<usize>,
}

impl RawValueSpec {
    fn reject_unused(&self, kind: &str, allowed: &[&str]) -> Result<(), String> {
        for (name, present) in [
            ("value", self.value.is_some()),
            ("int_kind", self.int_kind.is_some()),
            ("int_value", self.int_value.is_some()),
            ("overflow", self.overflow.is_some()),
            ("enum_type", self.enum_type.is_some()),
            ("variant", self.variant.is_some()),
            ("variant_index", self.variant_index.is_some()),
        ] {
            if present && !allowed.contains(&name) {
                return Err(format!("field `{name}` is not valid for value kind {kind:?}"));
            }
        }
        Ok(())
    }

    pub(super) fn into_mir_value(self) -> Result<MirValue, String> {
        let kind = self.kind.trim();
        match kind {
            "bool" => {
                self.reject_unused(kind, &["value"])?;
                let raw =
                    self.value.ok_or_else(|| "bool value missing `value` field".to_owned())?;
                match raw.trim() {
                    "true" => Ok(MirValue::Bool { value: true }),
                    "false" => Ok(MirValue::Bool { value: false }),
                    other => Err(format!("invalid bool value {other:?}")),
                }
            }
            "char" => {
                self.reject_unused(kind, &["value"])?;
                let raw =
                    self.value.ok_or_else(|| "char value missing `value` field".to_owned())?;
                let c = parse_char_spec(&raw)?;
                Ok(MirValue::Char { scalar: c as u32 })
            }
            "ordering" => {
                self.reject_unused(kind, &["value"])?;
                let raw =
                    self.value.ok_or_else(|| "ordering value missing `value` field".to_owned())?;
                Ok(MirValue::Ordering { value: OrderingKind::parse(&raw)? })
            }
            "unit" => {
                self.reject_unused(kind, &[])?;
                Ok(MirValue::Unit)
            }
            "overflow_pair" => {
                self.reject_unused(kind, &["int_kind", "int_value", "overflow"])?;
                let kind_raw =
                    self.int_kind.ok_or_else(|| "overflow_pair missing `int_kind`".to_owned())?;
                let val_raw =
                    self.int_value.ok_or_else(|| "overflow_pair missing `int_value`".to_owned())?;
                let overflow =
                    self.overflow.ok_or_else(|| "overflow_pair missing `overflow`".to_owned())?;
                let int_kind = IntKind::parse_rust_name(&kind_raw)?;
                let bits = int_kind.parse_decimal_bits(&val_raw)?;
                Ok(MirValue::OverflowPair { int_kind, bits, overflow })
            }
            "enum" => {
                self.reject_unused(kind, &["enum_type", "variant", "variant_index"])?;
                let enum_type =
                    self.enum_type.ok_or_else(|| "enum missing `enum_type`".to_owned())?;
                let variant = self.variant.ok_or_else(|| "enum missing `variant`".to_owned())?;
                let variant_index =
                    self.variant_index.ok_or_else(|| "enum missing `variant_index`".to_owned())?;
                if enum_type.trim().is_empty() {
                    return Err("enum `enum_type` must not be empty".to_owned());
                }
                if variant.trim().is_empty() {
                    return Err("enum `variant` must not be empty".to_owned());
                }
                validate_ident(&enum_type, "enum_type")?;
                validate_ident(&variant, "variant")?;
                Ok(MirValue::Enum { enum_type, variant, variant_index })
            }
            int_name => {
                self.reject_unused(int_name, &["value"])?;
                let int_kind = IntKind::parse_rust_name(int_name)?;
                let raw =
                    self.value.ok_or_else(|| format!("{int_name} value missing `value` field"))?;
                let bits = int_kind.parse_decimal_bits(&raw)?;
                Ok(MirValue::Int { int_kind, bits })
            }
        }
    }
}

pub fn parse_char_spec(raw: &str) -> Result<char, String> {
    if let Some(hex) = raw.strip_prefix("U+").or_else(|| raw.strip_prefix("0x")) {
        let code = u32::from_str_radix(hex.trim(), 16)
            .map_err(|e| format!("invalid Unicode scalar {raw:?}: {e}"))?;
        return char::from_u32(code)
            .ok_or_else(|| format!("codepoint {raw:?} is not a Unicode scalar value"));
    }
    let mut chars = raw.chars();
    match (chars.next(), chars.next()) {
        (Some(c), None) => Ok(c),
        _ => Err(format!("expected single char or U+XXXX, got {raw:?}")),
    }
}

pub(super) fn validate_ident(raw: &str, field: &str) -> Result<(), String> {
    let ok = !raw.is_empty() && raw.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    if !ok {
        return Err(format!("invalid identifier {raw:?} in `{field}`"));
    }
    Ok(())
}

pub(super) fn record_enum_bijection(
    by_name: &mut BTreeMap<String, BTreeMap<String, usize>>,
    by_index: &mut BTreeMap<String, BTreeMap<usize, String>>,
    val: &MirValue,
) -> Result<(), String> {
    let MirValue::Enum { enum_type, variant, variant_index } = val else {
        return Ok(());
    };
    let name_map = by_name.entry(enum_type.clone()).or_default();
    if let Some(&prev_idx) = name_map.get(variant) {
        if prev_idx != *variant_index {
            return Err(format!(
                "inconsistent enum discriminant for {enum_type}::{variant}: variant_index {variant_index} conflicts with earlier {prev_idx}"
            ));
        }
    } else {
        name_map.insert(variant.clone(), *variant_index);
    }

    let idx_map = by_index.entry(enum_type.clone()).or_default();
    if let Some(prev_variant) = idx_map.get(variant_index) {
        if prev_variant != variant {
            return Err(format!(
                "duplicate enum variant_index {variant_index} for {enum_type}: variant {variant:?} conflicts with earlier {prev_variant:?}"
            ));
        }
    } else {
        idx_map.insert(*variant_index, variant.clone());
    }
    Ok(())
}
