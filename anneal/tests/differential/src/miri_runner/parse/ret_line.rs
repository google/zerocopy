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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unit_bool_char_and_ordering_variants_parse_and_reject_invalid_inputs() {
        assert_eq!(parse_miri_ret_line("UNIT"), Ok(MirValue::Unit));
        for bad in ["UNIT ", "UNKNOWN"] {
            let err = parse_miri_ret_line(bad).unwrap_err();
            assert!(err.contains("unknown Miri return line"), "{bad}: {err}");
        }

        assert_eq!(parse_miri_ret_line("BOOL:true"), Ok(MirValue::Bool { value: true }));
        assert_eq!(parse_miri_ret_line("BOOL: false "), Ok(MirValue::Bool { value: false }));
        let bool_err = parse_miri_ret_line("BOOL:1").unwrap_err();
        assert!(bool_err.contains("invalid BOOL payload"), "{bool_err}");

        assert_eq!(parse_miri_ret_line("CHAR:65"), Ok(MirValue::Char { scalar: 65 }));
        assert_eq!(parse_miri_ret_line("CHAR: 65 "), Ok(MirValue::Char { scalar: 65 }));
        let char_err = parse_miri_ret_line("CHAR:abc").unwrap_err();
        assert!(char_err.contains("invalid CHAR scalar"), "{char_err}");
        let surr_err = parse_miri_ret_line("CHAR:55296").unwrap_err();
        assert!(surr_err.contains("CHAR 55296 is not a Unicode scalar"), "{surr_err}");

        for (raw, expected) in [
            ("ORDERING:Less", OrderingKind::Less),
            ("ORDERING:Equal", OrderingKind::Equal),
            ("ORDERING:Greater", OrderingKind::Greater),
        ] {
            assert_eq!(parse_miri_ret_line(raw), Ok(MirValue::Ordering { value: expected }));
        }
        assert!(parse_miri_ret_line("ORDERING:Unordered").is_err());
    }

    #[test]
    fn int_and_overflow_pair_variants_parse_and_reject_malformed_payloads() {
        assert_eq!(
            parse_miri_ret_line("INT:i32:-5"),
            Ok(MirValue::Int { int_kind: IntKind::I32, bits: 0xFFFF_FFFB })
        );
        assert_eq!(
            parse_miri_ret_line("INT:u64:42"),
            Ok(MirValue::Int { int_kind: IntKind::U64, bits: 42 })
        );
        let int_malformed = parse_miri_ret_line("INT:i32").unwrap_err();
        assert!(int_malformed.contains("malformed INT payload"), "{int_malformed}");
        assert!(parse_miri_ret_line("INT:f32:1").is_err());
        assert!(parse_miri_ret_line("INT:u8:256").is_err());
        assert!(parse_miri_ret_line("INT:i32:abc").is_err());

        assert_eq!(
            parse_miri_ret_line("OVF:u8:12:true"),
            Ok(MirValue::OverflowPair { int_kind: IntKind::U8, bits: 12, overflow: true })
        );
        assert_eq!(
            parse_miri_ret_line("OVF:i16:-3: false "),
            Ok(MirValue::OverflowPair { int_kind: IntKind::I16, bits: 0xFFFD, overflow: false })
        );
        for bad in ["OVF:u8", "OVF:u8:12"] {
            let err = parse_miri_ret_line(bad).unwrap_err();
            assert!(err.contains("malformed OVF payload"), "{bad}: {err}");
        }
        assert!(parse_miri_ret_line("OVF:f32:1:true").is_err());
        assert!(parse_miri_ret_line("OVF:u8:256:true").is_err());
        let flag_err = parse_miri_ret_line("OVF:u8:12:maybe").unwrap_err();
        assert!(flag_err.contains("invalid OVF flag"), "{flag_err}");
    }
}
