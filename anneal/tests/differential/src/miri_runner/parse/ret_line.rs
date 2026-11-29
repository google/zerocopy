// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Parsing of structured `ANNEAL_MIRI_RET=` return payload lines.

use super::super::{IntKind, MirValue, OrderingKind};

pub fn parse_miri_ret_line(line: &str) -> Result<MirValue, String> {
    if line == "UNIT" {
        return Ok(MirValue::Unit);
    }
    if let Some(rest) = line.strip_prefix("INT:") {
        let (kind_raw, dec_raw) =
            rest.split_once(':').ok_or_else(|| format!("malformed INT payload {rest:?}"))?;
        let int_kind = IntKind::parse_rust_name(kind_raw)?;
        let bits = int_kind.parse_decimal_bits(dec_raw)?;
        return Ok(MirValue::Int { int_kind, bits });
    }
    if let Some(rest) = line.strip_prefix("BOOL:") {
        return match rest.trim() {
            "true" => Ok(MirValue::Bool { value: true }),
            "false" => Ok(MirValue::Bool { value: false }),
            _ => Err(format!("invalid BOOL payload {rest:?}")),
        };
    }
    if let Some(rest) = line.strip_prefix("CHAR:") {
        let scalar: u32 =
            rest.trim().parse().map_err(|e| format!("invalid CHAR scalar {rest:?}: {e}"))?;
        char::from_u32(scalar).ok_or_else(|| format!("CHAR {scalar} is not a Unicode scalar"))?;
        return Ok(MirValue::Char { scalar });
    }
    if let Some(rest) = line.strip_prefix("ORDERING:") {
        return Ok(MirValue::Ordering { value: OrderingKind::parse(rest)? });
    }
    if let Some(rest) = line.strip_prefix("OVF:") {
        let mut parts = rest.splitn(3, ':');
        let kind_raw = parts.next().ok_or_else(|| format!("malformed OVF payload {rest:?}"))?;
        let dec_raw = parts.next().ok_or_else(|| format!("malformed OVF payload {rest:?}"))?;
        let ovf_raw = parts.next().ok_or_else(|| format!("malformed OVF payload {rest:?}"))?;
        let int_kind = IntKind::parse_rust_name(kind_raw)?;
        let bits = int_kind.parse_decimal_bits(dec_raw)?;
        let overflow = match ovf_raw.trim() {
            "true" => true,
            "false" => false,
            _ => return Err(format!("invalid OVF flag {ovf_raw:?}")),
        };
        return Ok(MirValue::OverflowPair { int_kind, bits, overflow });
    }
    Err(format!("unknown Miri return line {line:?}"))
}
