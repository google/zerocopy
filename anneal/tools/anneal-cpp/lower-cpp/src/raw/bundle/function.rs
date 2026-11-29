// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! ABI passing and raw C/C++ function JSON parser.

use super::*;

fn parse_passing(v: &Value) -> Result<RawPassing> {
    let o = obj(v, "abi passing")?;
    let kind = get_str(o, "kind", "abi passing")?;
    Ok(match kind.as_str() {
        "direct_int" => RawPassing::DirectInt { bits: get_u64(o, "bits", "direct_int")? },
        "extend_int" => RawPassing::ExtendInt { bits: get_u64(o, "bits", "extend_int")? },
        "direct_ptr" => RawPassing::DirectPtr,
        "ignore" => RawPassing::Ignore,
        other => RawPassing::Other {
            desc: match o.get("desc").and_then(Value::as_str) {
                Some(d) => format!("{other}:{d}"),
                None => other.to_owned(),
            },
        },
    })
}

pub(super) fn parse_function(v: &Value) -> Result<RawFunction> {
    let o = obj(v, "function")?;
    let symbol = get_str(o, "symbol", "function")?;
    let ctx = format!("function `{symbol}`");
    let mut params = Vec::new();
    for p in get_arr(o, "params", &ctx)? {
        let po = obj(p, &ctx)?;
        params.push(RawParam {
            name: get_str(po, "name", &ctx)?,
            ty: parse_type(field(po, "ty", &ctx)?)?,
            is_this: get_bool_or(po, "is_this", false, &ctx)?,
            dtor_symbol: get_opt_str(po, "dtor_symbol", &ctx)?,
        });
    }
    let abi = obj(field(o, "abi_witness", &ctx)?, &ctx)?;
    let mut param_passing = Vec::new();
    for p in get_arr(abi, "param_passing", &ctx)? {
        param_passing.push(parse_passing(p)?);
    }
    let abi_witness = RawAbiWitness {
        cc: get_str(abi, "cc", &ctx)?,
        return_passing: parse_passing(field(abi, "return_passing", &ctx)?)?,
        param_passing,
    };
    let is_definition = get_bool(o, "is_definition", &ctx)?;
    let body = match get_opt(o, "body_stmt") {
        Some(b) => Some(parse_stmt(b)?),
        None => None,
    };
    if is_definition != body.is_some() {
        return schema(format!("{ctx}: is_definition disagrees with body_stmt presence"));
    }
    let method_kind = match get_opt_str(o, "method_kind", &ctx)?.as_deref() {
        None | Some("free") => MethodKind::Free,
        Some("method") => MethodKind::Method,
        Some("ctor") => MethodKind::Ctor,
        Some("dtor") => MethodKind::Dtor,
        Some(other) => return schema(format!("{ctx}: unknown method_kind `{other}`")),
    };
    let mut ctor_inits = Vec::new();
    if let Some(a) = get_opt(o, "ctor_inits") {
        let a = match a.as_array() {
            Some(a) => a,
            None => return schema(format!("{ctx}: ctor_inits must be an array")),
        };
        for ci in a {
            let co = obj(ci, &ctx)?;
            ctor_inits.push(match get_str(co, "kind", &ctx)?.as_str() {
                "field" => RawCtorInit::Field {
                    record_id: get_str(co, "record_id", &ctx)?,
                    field_idx: get_u32(co, "field_idx", &ctx)?,
                    init: parse_expr(field(co, "init", &ctx)?)?,
                },
                "base" => RawCtorInit::Base {
                    record_id: get_str(co, "record_id", &ctx)?,
                    offset_bytes: get_u64(co, "offset_bytes", &ctx)?,
                    init: parse_expr(field(co, "init", &ctx)?)?,
                },
                _ => RawCtorInit::Unsupported {
                    desc: get_opt_str(co, "desc", &ctx)?.unwrap_or_default(),
                },
            });
        }
    }
    let mut subobject_dtors = Vec::new();
    for (key, is_member) in [("member_dtors", true), ("base_dtors", false)] {
        if let Some(a) = get_opt(o, key) {
            let a = match a.as_array() {
                Some(a) => a,
                None => return schema(format!("{ctx}: {key} must be an array")),
            };
            for d in a {
                let d = obj(d, &ctx)?;
                subobject_dtors.push(RawSubobjectDtor {
                    record_id: get_str(d, "record_id", &ctx)?,
                    field_idx: if is_member { Some(get_u32(d, "field_idx", &ctx)?) } else { None },
                    offset_bytes: if is_member {
                        None
                    } else {
                        get_opt(d, "offset_bytes").and_then(Value::as_u64)
                    },
                    dtor_symbol: get_str(d, "dtor_symbol", &ctx)?,
                });
            }
        }
    }
    Ok(RawFunction {
        is_extern_c: get_bool_or(o, "is_extern_c", false, &ctx)?,
        method_kind,
        is_virtual: get_bool_or(o, "is_virtual", false, &ctx)?,
        is_trivial: get_bool_or(o, "is_trivial", false, &ctx)?,
        ctor_inits,
        subobject_dtors,
        unmangled_name: get_str(o, "unmangled_name", &ctx)?,
        is_definition,
        is_variadic: get_bool_or(o, "is_variadic", false, &ctx)?,
        return_ty: parse_type(field(o, "return_ty", &ctx)?)?,
        params,
        abi_witness,
        body,
        symbol,
    })
}
