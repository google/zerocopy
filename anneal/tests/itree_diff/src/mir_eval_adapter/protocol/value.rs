// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Value conversion from raw `anneal-mir-eval` JSON values to [`TraceVal`].

use super::*;
use crate::outcome::{IntKind, OrderingVal, TraceVal};

pub(super) fn convert_eval_val(
    val: RawEvalVal,
    ret_shape: Option<&ReturnShape>,
) -> Result<Option<TraceVal>, String> {
    match val {
        RawEvalVal::Scalar(s) => {
            let kind = IntKind::from_width_signed(&s.width, s.signed).ok_or_else(|| {
                format!("unknown scalar width/signed ({}, {})", s.width, s.signed)
            })?;
            let bits = parse_bits_string(&s.bits)?;
            Ok(Some(TraceVal::Scalar { kind, bits: kind.mask_bits(bits) }))
        }
        RawEvalVal::Ptr(p) => match ret_shape {
            None | Some(ReturnShape::OpaquePtr) => match p.alloc_id {
                Some(_) if p.offset_bytes <= isize::MAX as u64 => {
                    Ok(Some(TraceVal::Scalar { kind: IntKind::Usize, bits: 1 }))
                }
                Some(_) => Ok(None),
                None => Ok(Some(TraceVal::Scalar {
                    kind: IntKind::Usize,
                    bits: u128::from(p.offset_bytes != 0),
                })),
            },
            Some(_) => Ok(None),
        },
        RawEvalVal::Bool(value) => Ok(Some(TraceVal::Bool { value })),
        RawEvalVal::Char(c) => Ok(Some(TraceVal::Char { scalar: c as u32 })),
        RawEvalVal::Ordering(s) => {
            let value = match s.as_str() {
                "less" | "Less" => OrderingVal::Less,
                "equal" | "Equal" => OrderingVal::Equal,
                "greater" | "Greater" => OrderingVal::Greater,
                other => return Err(format!("unknown Ordering variant {other:?}")),
            };
            Ok(Some(TraceVal::Ordering { value }))
        }
        RawEvalVal::Unit => Ok(Some(TraceVal::Unit)),
        RawEvalVal::EnumVal { ty, variant } => {
            let tag_bytes = ty.as_ref().and_then(|ety| match &ety.tag_repr {
                Some(RawEvalTagRepr::ZeroSized) => Some(0),
                Some(RawEvalTagRepr::Scalar { width }) => {
                    IntKind::from_width_signed(width, false).map(IntKind::byte_width)
                }
                None => None,
            });
            let discriminant = match ty {
                Some(ety) if !ety.discriminants.is_empty() => {
                    let raw = ety.discriminants.get(variant).ok_or_else(|| {
                        format!(
                            "out-of-bounds EnumVal variant {variant} (len={})",
                            ety.discriminants.len()
                        )
                    })?;
                    parse_bits_string(raw)?
                }
                _ => variant as u128,
            };
            Ok(Some(TraceVal::Enum {
                type_name: String::new(),
                variant_name: String::new(),
                variant_index: variant,
                discriminant,
                tag_bytes,
            }))
        }
        RawEvalVal::Tuple(fields) => {
            let mut converted = Vec::with_capacity(fields.len());
            for f in fields {
                match convert_eval_val(f, Some(&ReturnShape::Unit))? {
                    Some(v) => converted.push(v),
                    None => return Ok(None),
                }
            }
            Ok(Some(TraceVal::Tuple { fields: converted }))
        }
        RawEvalVal::Bytes(_) => Ok(None),
        RawEvalVal::Other => Err("unsupported value variant in anneal-mir-eval output".to_string()),
    }
}

fn parse_bits_string(raw: &str) -> Result<u128, String> {
    let trimmed = raw.trim();
    if let Some(hex) = trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X")) {
        u128::from_str_radix(hex, 16).map_err(|e| format!("parse hex bits {raw:?}: {e}"))
    } else {
        trimmed.parse::<u128>().map_err(|e| format!("parse decimal bits {raw:?}: {e}"))
    }
}
