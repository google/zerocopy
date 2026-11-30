// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Canonical `request_sha256` computation matching `cargo-anneal verify`.

use super::*;

/// Computes `request_sha256` matching `cargo-anneal verify` when `root`
/// carries a complete request (`compilation` + `scope` + `proof`). Minimal
/// request stubs omitting `proof` or required compilation paths return
/// `Ok(None)` so they still register `deferred` contracts without matching an
/// unrelated receipt.
pub(crate) fn canonical_request_sha256(
    root: &Map<String, Value>,
) -> Result<Option<String>, String> {
    let Some(comp_val) = root.get("compilation").and_then(Value::as_object) else {
        return Ok(None);
    };
    let Some(proof_val) = root.get("proof") else {
        return Ok(None);
    };
    let proof_obj = proof_val.as_object().ok_or("/proof must be an object")?;
    for req_key in ["source_root", "crate_root", "crate_name", "source_files"] {
        if !comp_val.contains_key(req_key) {
            return Ok(None);
        }
    }
    for k in root.keys() {
        if !matches!(k.as_str(), "schema_version" | "compilation" | "scope" | "proof") {
            return Err(format!("unknown field `{k}` in request"));
        }
    }
    for k in comp_val.keys() {
        if !matches!(
            k.as_str(),
            "source_root"
                | "crate_root"
                | "crate_name"
                | "crate_type"
                | "panic"
                | "overflow_checks"
                | "edition"
                | "target"
                | "cfg"
                | "env"
                | "source_files"
                | "stdlib_crate"
        ) {
            return Err(format!("unknown field `/compilation/{k}` in request"));
        }
    }
    let req_str = |obj: &Map<String, Value>, key: &str, ptr: &str| -> Result<String, String> {
        obj.get(key)
            .and_then(Value::as_str)
            .map(str::to_owned)
            .ok_or_else(|| format!("{ptr}/{key} must be a string"))
    };
    let opt_str =
        |obj: &Map<String, Value>, key: &str, default: &str, ptr: &str| -> Result<String, String> {
            match obj.get(key) {
                None => Ok(default.to_owned()),
                Some(v) => v
                    .as_str()
                    .map(str::to_owned)
                    .ok_or_else(|| format!("{ptr}/{key} must be a string")),
            }
        };

    let source_root = req_str(comp_val, "source_root", "/compilation")?;
    let crate_root = req_str(comp_val, "crate_root", "/compilation")?;
    let crate_name = req_str(comp_val, "crate_name", "/compilation")?;
    let crate_type = opt_str(comp_val, "crate_type", "lib", "/compilation")?;
    if !matches!(crate_type.as_str(), "lib" | "bin") {
        return Err(format!("unrecognized `/compilation/crate_type` `{crate_type}`"));
    }
    let panic = opt_str(comp_val, "panic", "unwind", "/compilation")?;
    if !matches!(panic.as_str(), "unwind" | "abort") {
        return Err(format!("unrecognized `/compilation/panic` `{panic}`"));
    }
    let overflow_checks = match comp_val.get("overflow_checks") {
        None => false,
        Some(v) => v.as_bool().ok_or("/compilation/overflow_checks must be a boolean")?,
    };
    let edition = opt_str(comp_val, "edition", "2024", "/compilation")?;
    let target = opt_str(comp_val, "target", "x86_64-unknown-linux-gnu", "/compilation")?;
    let cfg: BTreeSet<String> = match comp_val.get("cfg") {
        None => BTreeSet::new(),
        Some(v) => v
            .as_array()
            .and_then(|a| a.iter().map(|x| x.as_str().map(str::to_owned)).collect())
            .ok_or("/compilation/cfg must be an array of strings")?,
    };
    let env: BTreeMap<String, String> = match comp_val.get("env") {
        None => BTreeMap::new(),
        Some(v) => {
            let m = v.as_object().ok_or("/compilation/env must be an object")?;
            let mut out = BTreeMap::new();
            for (k, val) in m {
                let s = val.as_str().ok_or("/compilation/env values must be strings")?;
                out.insert(k.clone(), s.to_owned());
            }
            out
        }
    };
    let source_files: Vec<String> = comp_val
        .get("source_files")
        .and_then(Value::as_array)
        .and_then(|a| a.iter().map(|x| x.as_str().map(str::to_owned)).collect())
        .ok_or("/compilation/source_files must be an array of strings")?;
    let stdlib_crate: Option<String> = match comp_val.get("stdlib_crate") {
        None | Some(Value::Null) => None,
        Some(v) => Some(
            v.as_str().map(str::to_owned).ok_or("/compilation/stdlib_crate must be a string")?,
        ),
    };

    let scope_obj =
        root.get("scope").and_then(Value::as_object).ok_or("/scope must be an object")?;
    let scope_kind = req_str(scope_obj, "kind", "/scope")?;
    let mut scope_fields: Vec<(&str, CanonicalField)> =
        vec![("kind", CanonicalField::Json(json!(scope_kind)))];
    match scope_kind.as_str() {
        "crate" => {
            for k in scope_obj.keys() {
                if k != "kind" {
                    return Err(format!("unknown field `/scope/{k}` on crate request"));
                }
            }
        }
        "selected_unit" => {
            for k in scope_obj.keys() {
                if !matches!(k.as_str(), "kind" | "roots" | "instantiations") {
                    return Err(format!("unknown field `/scope/{k}` in request"));
                }
            }
            let roots: BTreeSet<String> = scope_obj
                .get("roots")
                .and_then(Value::as_array)
                .and_then(|a| a.iter().map(|x| x.as_str().map(str::to_owned)).collect())
                .ok_or("/scope/roots must be an array of strings")?;
            scope_fields.push(("roots", CanonicalField::Json(json!(roots))));
            if let Some(insts_val) = scope_obj.get("instantiations") {
                let insts = insts_val.as_array().ok_or("/scope/instantiations must be an array")?;
                let mut sorted: BTreeSet<(String, Vec<String>)> = BTreeSet::new();
                for (i, item) in insts.iter().enumerate() {
                    let obj = item
                        .as_object()
                        .ok_or_else(|| format!("/scope/instantiations/{i} must be an object"))?;
                    for k in obj.keys() {
                        if !matches!(k.as_str(), "path" | "args") {
                            return Err(format!(
                                "unknown field `/scope/instantiations/{i}/{k}` in request"
                            ));
                        }
                    }
                    let p = req_str(obj, "path", &format!("/scope/instantiations/{i}"))?;
                    let a: Vec<String> = obj
                        .get("args")
                        .and_then(Value::as_array)
                        .and_then(|arr| arr.iter().map(|x| x.as_str().map(str::to_owned)).collect())
                        .ok_or_else(|| {
                            format!("/scope/instantiations/{i}/args must be an array of strings")
                        })?;
                    sorted.insert((p, a));
                }
                if !sorted.is_empty() {
                    let raw_insts: Vec<String> = sorted
                        .iter()
                        .map(|(p, a)| {
                            format_ordered_object(
                                &[
                                    ("path", CanonicalField::Json(json!(p))),
                                    ("args", CanonicalField::Json(json!(a))),
                                ],
                                3,
                            )
                        })
                        .collect();
                    scope_fields.push((
                        "instantiations",
                        CanonicalField::Raw(format_raw_array(&raw_insts, 2)),
                    ));
                }
            }
        }
        other => return Err(format!("unrecognized request scope kind `{other}`")),
    }

    for k in proof_obj.keys() {
        if !matches!(
            k.as_str(),
            "source_root"
                | "specification"
                | "theorem"
                | "specification_module"
                | "theorem_module"
                | "spec_closure"
                | "sources"
        ) {
            return Err(format!("unknown field `/proof/{k}` in request"));
        }
    }
    let proof_source_root = req_str(proof_obj, "source_root", "/proof")?;
    let specification = opt_str(proof_obj, "specification", "Spec.specs", "/proof")?;
    let theorem = opt_str(proof_obj, "theorem", "Proof.verify", "/proof")?;
    let opt_nullable_str =
        |obj: &Map<String, Value>, key: &str, ptr: &str| -> Result<Value, String> {
            match obj.get(key) {
                None | Some(Value::Null) => Ok(Value::Null),
                Some(Value::String(s)) => Ok(Value::String(s.clone())),
                Some(_) => Err(format!("{ptr}/{key} must be a string or null")),
            }
        };
    let specification_module = opt_nullable_str(proof_obj, "specification_module", "/proof")?;
    let theorem_module = opt_nullable_str(proof_obj, "theorem_module", "/proof")?;
    let spec_closure: Option<String> = match proof_obj.get("spec_closure") {
        None | Some(Value::Null) => None,
        Some(Value::String(s)) => Some(s.clone()),
        Some(_) => return Err("/proof/spec_closure must be a string or null".into()),
    };
    let raw_sources = proof_obj
        .get("sources")
        .and_then(Value::as_array)
        .ok_or("/proof/sources must be an array")?;
    let mut rendered_sources = Vec::with_capacity(raw_sources.len());
    for (i, src) in raw_sources.iter().enumerate() {
        let ptr = format!("/proof/sources/{i}");
        let obj = src.as_object().ok_or_else(|| format!("{ptr} must be an object"))?;
        for k in obj.keys() {
            if !matches!(k.as_str(), "module" | "path" | "role") {
                return Err(format!("unknown field `{ptr}/{k}` in request"));
            }
        }
        let module = req_str(obj, "module", &ptr)?;
        let path = req_str(obj, "path", &ptr)?;
        let role = req_str(obj, "role", &ptr)?;
        if !matches!(role.as_str(), "specification" | "proof") {
            return Err(format!("unrecognized `{ptr}/role` `{role}`"));
        }
        rendered_sources.push(format_ordered_object(
            &[
                ("module", CanonicalField::Json(json!(module))),
                ("path", CanonicalField::Json(json!(path))),
                ("role", CanonicalField::Json(json!(role))),
            ],
            3,
        ));
    }

    let mut comp_fields: Vec<(&str, CanonicalField)> = vec![
        ("source_root", CanonicalField::Json(json!(source_root))),
        ("crate_root", CanonicalField::Json(json!(crate_root))),
        ("crate_name", CanonicalField::Json(json!(crate_name))),
        ("crate_type", CanonicalField::Json(json!(crate_type))),
        ("panic", CanonicalField::Json(json!(panic))),
    ];
    if overflow_checks {
        comp_fields.push(("overflow_checks", CanonicalField::Json(json!(true))));
    }
    comp_fields.extend([
        ("edition", CanonicalField::Json(json!(edition))),
        ("target", CanonicalField::Json(json!(target))),
        ("cfg", CanonicalField::Json(json!(cfg))),
        ("env", CanonicalField::Json(json!(env))),
        ("source_files", CanonicalField::Json(json!(source_files))),
    ]);
    if let Some(stdlib) = stdlib_crate {
        comp_fields.push(("stdlib_crate", CanonicalField::Json(json!(stdlib))));
    }

    let mut proof_fields: Vec<(&str, CanonicalField)> = vec![
        ("source_root", CanonicalField::Json(json!(proof_source_root))),
        ("specification", CanonicalField::Json(json!(specification))),
        ("theorem", CanonicalField::Json(json!(theorem))),
        ("specification_module", CanonicalField::Json(specification_module)),
        ("theorem_module", CanonicalField::Json(theorem_module)),
    ];
    if let Some(sc) = spec_closure {
        proof_fields.push(("spec_closure", CanonicalField::Json(json!(sc))));
    }
    proof_fields.push(("sources", CanonicalField::Raw(format_raw_array(&rendered_sources, 2))));

    let top_fields: Vec<(&str, CanonicalField)> = vec![
        ("schema_version", CanonicalField::Json(json!(1))),
        ("compilation", CanonicalField::Raw(format_ordered_object(&comp_fields, 1))),
        ("scope", CanonicalField::Raw(format_ordered_object(&scope_fields, 1))),
        ("proof", CanonicalField::Raw(format_ordered_object(&proof_fields, 1))),
    ];
    let pretty = format_ordered_object(&top_fields, 0);
    Ok(Some(sha256_hex(pretty.as_bytes())))
}

enum CanonicalField {
    Json(Value),
    Raw(String),
}

fn format_raw_array(elements: &[String], depth: usize) -> String {
    if elements.is_empty() {
        return "[]".to_owned();
    }
    let elem_indent = "  ".repeat(depth + 1);
    let close_indent = "  ".repeat(depth);
    let body: Vec<String> = elements.iter().map(|e| format!("{elem_indent}{e}")).collect();
    format!("[\n{}\n{close_indent}]", body.join(",\n"))
}

fn format_ordered_object(fields: &[(&str, CanonicalField)], depth: usize) -> String {
    if fields.is_empty() {
        return "{}".to_owned();
    }
    let field_indent = "  ".repeat(depth + 1);
    let close_indent = "  ".repeat(depth);
    let mut lines = Vec::with_capacity(fields.len());
    for (k, v) in fields {
        let key_json = serde_json::to_string(k).expect("key JSON");
        let val_json = match v {
            CanonicalField::Raw(raw) => raw.clone(),
            CanonicalField::Json(other) => indent_pretty_value(other, depth + 1),
        };
        lines.push(format!("{field_indent}{key_json}: {val_json}"));
    }
    format!("{{\n{}\n{close_indent}}}", lines.join(",\n"))
}

fn indent_pretty_value(val: &Value, depth: usize) -> String {
    let raw = serde_json::to_string_pretty(val).expect("value JSON");
    if !raw.contains('\n') {
        return raw;
    }
    let prefix = "  ".repeat(depth);
    let mut out = String::new();
    for (i, line) in raw.lines().enumerate() {
        if i > 0 {
            out.push('\n');
            out.push_str(&prefix);
        }
        out.push_str(line);
    }
    out
}
