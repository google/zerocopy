// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Top-level bundle, record, type, ABI, and function JSON parsers.

use super::*;

pub fn parse_bundle(text: &str) -> Result<RawBundle> {
    let v: Value = match serde_json::from_str(text) {
        Ok(v) => v,
        Err(e) => return Err(crate::error::LowerError::Json { detail: e.to_string() }),
    };
    let o = obj(&v, "bundle")?;
    let version = get_u64(o, "schema_version", "bundle")?;
    if version != 1 {
        return schema(format!("unsupported schema_version {version} (expected 1)"));
    }
    let lp = obj(field(o, "lang_policy", "bundle")?, "lang_policy")?;
    let lang_policy = RawLangPolicy {
        is_cplusplus: get_bool(lp, "is_cplusplus", "lang_policy")?,
        lang_standard: get_str(lp, "lang_standard", "lang_policy")?,
        pointer_width_bits: get_u64(lp, "pointer_width_bits", "lang_policy")?,
        char_is_signed: get_bool(lp, "char_is_signed", "lang_policy")?,
        strict_aliasing: get_bool(lp, "strict_aliasing", "lang_policy")?,
        signed_overflow: get_str(lp, "signed_overflow", "lang_policy")?,
        exceptions_enabled: get_bool(lp, "exceptions_enabled", "lang_policy")?,
        fast_math: get_bool(lp, "fast_math", "lang_policy")?,
    };
    let mut records = Vec::new();
    for r in get_arr(o, "records", "bundle")? {
        records.push(parse_record(r)?);
    }
    let mut functions = Vec::new();
    for f in get_arr(o, "functions", "bundle")? {
        functions.push(parse_function(f)?);
    }
    Ok(RawBundle {
        tu_main_file: get_str(o, "tu_main_file", "bundle")?,
        target_triple: get_str(o, "target_triple", "bundle")?,
        lang_policy,
        records,
        functions,
    })
}

fn parse_record(v: &Value) -> Result<RawRecord> {
    let o = obj(v, "record")?;
    let id = get_str(o, "id", "record")?;
    let ctx = format!("record `{id}`");
    let mut fields = Vec::new();
    for f in get_arr(o, "fields", &ctx)? {
        let fo = obj(f, &ctx)?;
        let bit_width = match get_opt(fo, "bit_width") {
            None => None,
            Some(b) => match b.as_u64() {
                Some(n) => Some(n),
                None => return schema(format!("{ctx}: bit_width must be an integer or null")),
            },
        };
        fields.push(RawField {
            name: get_str(fo, "name", &ctx)?,
            offset_bits: get_u64(fo, "offset_bits", &ctx)?,
            bit_width,
            ty: parse_type(field(fo, "ty", &ctx)?)?,
        });
    }
    let mut base_ids = Vec::new();
    if let Some(bases) = get_opt(o, "bases") {
        let a = match bases.as_array() {
            Some(a) => a,
            None => return schema(format!("{ctx}: bases must be an array")),
        };
        for b in a {
            let bo = obj(b, &ctx)?;
            base_ids.push(get_str(bo, "record_id", &ctx)?);
        }
    }
    Ok(RawRecord {
        is_union: get_bool(o, "is_union", &ctx)?,
        size_bytes: get_u64(o, "size_bytes", &ctx)?,
        align_bytes: get_u64(o, "align_bytes", &ctx)?,
        fields,
        base_ids,
        is_polymorphic: get_bool_or(o, "is_polymorphic", false, &ctx)?,
        is_trivially_copyable: get_bool_or(o, "is_trivially_copyable", true, &ctx)?,
        has_mutable: get_bool_or(o, "has_mutable", false, &ctx)?,
        has_address_dependent_ctor: get_bool_or(o, "has_address_dependent_ctor", false, &ctx)?,
        dtor_symbol: match get_opt(o, "dtor_symbol") {
            Some(d) => match d.as_str() {
                Some(d) => Some(d.to_owned()),
                None => return schema(format!("{ctx}: dtor_symbol must be a string or null")),
            },
            None => None,
        },
        id,
    })
}

pub fn parse_type(v: &Value) -> Result<RawType> {
    let o = obj(v, "type")?;
    let kind = get_str(o, "kind", "type")?;
    Ok(match kind.as_str() {
        "void" => RawType::Void,
        "bool" => RawType::Bool,
        "int" => RawType::Int {
            bits: get_u64(o, "bits", "int type")?,
            signed: get_bool(o, "signed", "int type")?,
            is_char_like: get_bool_or(o, "is_char_like", false, "int type")?,
        },
        "ptr" => RawType::Ptr {
            pointee: Box::new(parse_type(field(o, "pointee", "ptr type")?)?),
            is_const: get_bool(o, "is_const", "ptr type")?,
            is_restrict: get_bool(o, "is_restrict", "ptr type")?,
            may_alias: get_bool(o, "may_alias", "ptr type")?,
        },
        "array" => RawType::Array {
            elem: Box::new(parse_type(field(o, "elem", "array type")?)?),
            len: get_u64(o, "len", "array type")?,
        },
        "record" => RawType::Record { id: get_str(o, "id", "record type")? },
        "nullptr_t" => RawType::NullPtrT,
        "ref" => RawType::Ref {
            pointee: Box::new(parse_type(field(o, "pointee", "ref type")?)?),
            is_const: get_bool(o, "is_const", "ref type")?,
            is_rvalue: get_bool(o, "is_rvalue", "ref type")?,
            may_alias: get_bool_or(o, "may_alias", false, "ref type")?,
        },
        "unsupported" => RawType::Unsupported { desc: get_str(o, "desc", "unsupported type")? },
        other => return schema(format!("unknown type kind `{other}`")),
    })
}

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

fn parse_function(v: &Value) -> Result<RawFunction> {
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
