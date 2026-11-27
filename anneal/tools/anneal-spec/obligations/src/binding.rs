// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! SHA-256 and canonical `request_sha256` / `specification_manifest_sha256`
//! bindings matching `cargo-anneal verify`, plus `scope.instantiations`
//! path validation matching `anneal-rustc-capture`.

use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

use anneal_spec_lower::{lower_with, Format, Options, Source};
use serde_json::{json, Map, Value};

/// Standard FIPS 180-4 SHA-256 digest rendered as 64 lowercase hex characters.
pub(crate) fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let compress = |h: &mut [u32; 8], block: &[u8; 64]| {
        let mut w = [0u32; 64];
        for (i, word) in block.as_chunks::<4>().0.iter().enumerate() {
            w[i] = u32::from_be_bytes(*word);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = *h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        for (dst, add) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *dst = dst.wrapping_add(add);
        }
    };

    let (blocks, rem) = data.as_chunks::<64>();
    for block in blocks {
        compress(&mut h, block);
    }
    let bit_len = (data.len() as u64) * 8;
    let mut tail = [0u8; 128];
    tail[..rem.len()].copy_from_slice(rem);
    tail[rem.len()] = 0x80;
    if rem.len() < 56 {
        tail[56..64].copy_from_slice(&bit_len.to_be_bytes());
        let mut b0 = [0u8; 64];
        b0.copy_from_slice(&tail[..64]);
        compress(&mut h, &b0);
    } else {
        tail[120..128].copy_from_slice(&bit_len.to_be_bytes());
        let (mut b0, mut b1) = ([0u8; 64], [0u8; 64]);
        b0.copy_from_slice(&tail[..64]);
        b1.copy_from_slice(&tail[64..128]);
        compress(&mut h, &b0);
        compress(&mut h, &b1);
    }
    let mut out = String::with_capacity(64);
    for word in h {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{word:08x}");
    }
    out
}

/// Parses an optional 64-character hex SHA-256 string field, normalized to
/// lowercase.
pub(crate) fn opt_sha256_field(
    obj: &Map<String, Value>,
    key: &str,
    ptr: &str,
) -> Result<Option<String>, String> {
    let Some(val) = obj.get(key) else {
        return Ok(None);
    };
    let Some(s) = val.as_str() else {
        return Err(format!("{ptr}/{key} must be a 64-character hex SHA-256 string"));
    };
    if s.len() != 64 || !s.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(format!("{ptr}/{key} must be a 64-character hex SHA-256 string"));
    }
    Ok(Some(s.to_ascii_lowercase()))
}

/// Computes `specification_manifest_sha256` matching `cargo-anneal verify`:
/// `sha256(serde_json::to_vec_pretty(&[(module, sha256(lean_bytes)), ...]))`.
pub(crate) fn spec_manifest_sha256(entries: &[(&str, &str)]) -> String {
    let arr: Vec<Value> = entries.iter().map(|(m, h)| json!([m, h])).collect();
    let pretty = serde_json::to_vec_pretty(&arr).expect("JSON array serialization is infallible");
    sha256_hex(&pretty)
}

/// Computes `specification_manifest_sha256` for a single lowered Lean
/// specification module `module_name` with source text `lean_source`.
pub(crate) fn single_module_spec_manifest_sha256(module_name: &str, lean_source: &str) -> String {
    let lean_sha = sha256_hex(lean_source.as_bytes());
    spec_manifest_sha256(&[(module_name, &lean_sha)])
}

/// One target extracted from `anneal::spec` sources, carrying both its
/// `Format::V1` (`Spec`) manifest digests and its `file_idx` + `claim` + shared
/// `sources` so [`SpecSource::digests_for_target`] can also compute the
/// `Format::V2Module` (`Specs.<crate>.<claim>`) manifest digest (with a
/// per-file fallback when another `--spec` file cannot be lowered under
/// profile v1) once `crate_name` is unified.
#[derive(Clone)]
pub struct SpecSource {
    file_idx: usize,
    targets: Vec<String>,
    /// Per-target `(claim, precomputed V1 specification_manifest_sha256 set)`.
    bindings: BTreeMap<String, (String, BTreeSet<String>)>,
    sources: Option<Arc<[Source]>>,
}

impl std::fmt::Debug for SpecSource {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SpecSource")
            .field("targets", &self.targets)
            .field("bindings", &self.bindings)
            .finish()
    }
}

impl PartialEq for SpecSource {
    fn eq(&self, other: &Self) -> bool {
        self.targets == other.targets && self.bindings == other.bindings
    }
}

impl Eq for SpecSource {}

impl SpecSource {
    /// Constructs an unbound target list (for synthetic tests without Rust
    /// source text). Because no lowered specification digest is bound, no
    /// receipt can discharge these targets unless constructed via
    /// [`crate::spec_inputs`].
    pub fn targets<I, S>(targets: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        let targets: Vec<String> = targets.into_iter().map(Into::into).collect();
        SpecSource { file_idx: 0, targets, bindings: BTreeMap::new(), sources: None }
    }

    pub(crate) fn from_lowered(
        file_idx: usize,
        sources: &Arc<[Source]>,
        file_targets: Vec<(String, String)>,
        whole_v1_digest: Option<&str>,
    ) -> Self {
        let single_file = &sources[file_idx..=file_idx];
        let single_file_v1 = lower_with(single_file, &Options::default())
            .ok()
            .map(|l| single_module_spec_manifest_sha256("Spec", &l.spec_lean));
        let mut targets = Vec::with_capacity(file_targets.len());
        let mut bindings = BTreeMap::new();
        for (target, claim) in file_targets {
            let mut digests = BTreeSet::new();
            if let Some(d) = whole_v1_digest {
                digests.insert(d.to_owned());
            }
            if let Some(d) = &single_file_v1 {
                digests.insert(d.clone());
            }
            let claim_opts = Options { claim: Some(claim.clone()), ..Options::default() };
            if let Ok(l) =
                lower_with(sources, &claim_opts).or_else(|_| lower_with(single_file, &claim_opts))
            {
                digests.insert(single_module_spec_manifest_sha256("Spec", &l.spec_lean));
            }
            let target_opts = Options { targets: vec![target.clone()], ..Options::default() };
            if let Ok(l) =
                lower_with(sources, &target_opts).or_else(|_| lower_with(single_file, &target_opts))
            {
                digests.insert(single_module_spec_manifest_sha256("Spec", &l.spec_lean));
            }
            targets.push(target.clone());
            bindings.insert(target, (claim, digests));
        }
        SpecSource { file_idx, targets, bindings, sources: Some(Arc::clone(sources)) }
    }

    /// The `rust-path-v1` paths (without scheme) specified in this file.
    pub fn target_paths(&self) -> &[String] {
        &self.targets
    }

    /// Allowed `specification_manifest_sha256` digests for `target` under
    /// `crate_name` (including `Format::V2Module` `Specs.<crate>.<claim>` when
    /// `crate_name` is known, falling back to single-file lowering if another
    /// `--spec` file fails whole-set analysis).
    pub(crate) fn digests_for_target(
        &self,
        target: &str,
        crate_name: Option<&str>,
        v2_cache: &mut BTreeMap<(usize, usize, String, String), Option<String>>,
    ) -> BTreeSet<String> {
        let Some((claim, base_digests)) = self.bindings.get(target) else {
            return BTreeSet::new();
        };
        let mut out = base_digests.clone();
        if let (Some(sources), Some(slug)) = (&self.sources, crate_name) {
            let cache_key = (
                Arc::as_ptr(sources) as *const Source as usize,
                self.file_idx,
                slug.to_owned(),
                claim.clone(),
            );
            let v2 = v2_cache.entry(cache_key).or_insert_with(|| {
                let opts = Options {
                    targets: Vec::new(),
                    claim: Some(claim.clone()),
                    format: Format::V2Module,
                    crate_slug: Some(slug.to_owned()),
                };
                lower_with(sources, &opts)
                    .or_else(|_| lower_with(&sources[self.file_idx..=self.file_idx], &opts))
                    .ok()
                    .map(|lowered| {
                        let module = format!("Specs.{slug}.{claim}");
                        single_module_spec_manifest_sha256(&module, &lowered.spec_lean)
                    })
            });
            if let Some(d) = v2 {
                out.insert(d.clone());
            }
        }
        out
    }
}

impl From<Vec<String>> for SpecSource {
    fn from(targets: Vec<String>) -> Self {
        SpecSource::targets(targets)
    }
}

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

    let proof_fields: Vec<(&str, CanonicalField)> = vec![
        ("source_root", CanonicalField::Json(json!(proof_source_root))),
        ("specification", CanonicalField::Json(json!(specification))),
        ("theorem", CanonicalField::Json(json!(theorem))),
        ("specification_module", CanonicalField::Json(specification_module)),
        ("theorem_module", CanonicalField::Json(theorem_module)),
        ("sources", CanonicalField::Raw(format_raw_array(&rendered_sources, 2))),
    ];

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

/// Validates and parses `/scope/instantiations` on a selected-unit receipt.
pub(crate) fn parse_receipt_instantiations(
    scope: &Map<String, Value>,
) -> Result<Vec<(String, Vec<String>)>, String> {
    let Some(val) = scope.get("instantiations") else {
        return Ok(Vec::new());
    };
    let arr = val.as_array().ok_or("/scope/instantiations must be an array")?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let ptr = format!("/scope/instantiations/{i}");
        let obj = item.as_object().ok_or_else(|| format!("{ptr} must be an object"))?;
        for k in obj.keys() {
            if !matches!(k.as_str(), "path" | "args") {
                return Err(format!("unexpected field `{ptr}/{k}`"));
            }
        }
        let path = obj
            .get("path")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .ok_or_else(|| format!("{ptr}/path must be a non-empty string"))?;
        let args: Vec<String> = obj
            .get("args")
            .and_then(Value::as_array)
            .and_then(|a| a.iter().map(|x| x.as_str().map(str::to_owned)).collect())
            .ok_or_else(|| format!("{ptr}/args must be an array of strings"))?;
        out.push((path.to_owned(), args));
    }
    Ok(out)
}

/// Optional crate and compiler-census metadata from a receipt used to refine
/// generic-argument matching.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct MatchContext<'a> {
    /// Crate name from `/configuration/crate_name` or unified ledger crate.
    pub(crate) crate_name: Option<&'a str>,
    /// Census paths with `kind == "TyAlias"`, which `rustc` expands to their
    /// underlying types in `selected[].path`.
    pub(crate) ty_aliases: Option<&'a BTreeSet<String>>,
    /// Census paths with `kind` in `{"Struct", "Enum", "Union"}`.
    pub(crate) concrete_types: Option<&'a BTreeSet<String>>,
}

/// Returns `true` when `args` is non-empty and every argument is an allowed
/// lifetime (`'static` or `'_'`).
pub(crate) fn is_region_only_args(args: &[String]) -> bool {
    !args.is_empty() && args.iter().all(|a| matches!(a.trim(), "'static" | "'_"))
}

/// Splits a callable census path into `(enclosing_owner, leaf_ident)` when it
/// has at least two top-level segments (for example,
/// `"<W<T> as Tr>::m"` -> `Some(("<W<T> as Tr>", "m"))`).
pub(crate) fn split_callable_owner(path: &str) -> Option<(&str, &str)> {
    let raw_segs = split_raw_segments(path)?;
    if raw_segs.len() < 2 {
        return None;
    }
    let last = *raw_segs.last()?;
    let prefix_len = path.len().checked_sub(last.len() + 2)?;
    if path.get(prefix_len..prefix_len + 2) != Some("::") {
        return None;
    }
    Some((&path[..prefix_len], last))
}

/// Checks whether `selected_path` is `extract::instance_path`'s rendering of
/// the monomorphic census definition `census_path` itself (as opposed to a
/// type- or const-instantiated generic instance).
///
/// `anneal-rustc-capture` prints `census[].path` via `tcx.def_path_str(def)`
/// and `selected[].path` for `scope.instantiations` entries via
/// `with_no_trimmed_paths!` and `with_no_visible_paths!`. On a non-generic or
/// lifetime-only function, `with_no_visible_paths!` may expand re-exported
/// module paths inside `<impl ...>` / `<... as ...>` (such as
/// `core::num::NonZero<u8>` to `core::num::nonzero::NonZero<u8>` or
/// `core::ops::Deref` to `core::ops::deref::Deref`), expand standard-library
/// prelude types, and erase or render `'static`/`'_` regions (such as
/// `f::<'_>`), while preserving every concrete type, trait, and const literal
/// without substituting any generic type or const parameter.
pub(crate) fn same_monomorphic_def(census_path: &str, selected_path: &str) -> bool {
    let Some(cen_segs) = parse_callable_segments(census_path) else {
        return false;
    };
    let Some(sel_segs) = parse_callable_segments(selected_path) else {
        return false;
    };
    if census_path == selected_path {
        return true;
    }
    if cen_segs.len() != sel_segs.len() {
        return false;
    }
    cen_segs.iter().zip(&sel_segs).all(|(c, s)| match (c, s) {
        (
            PathSegment::Ident { base: cb, generic_args: ca },
            PathSegment::Ident { base: sb, generic_args: sa },
        ) => cb == sb && non_region_args(ca).is_empty() && non_region_args(sa).is_empty(),
        (PathSegment::ImplInherent { self_ty: cs }, PathSegment::ImplInherent { self_ty: ss }) => {
            monomorphic_arg_eq(cs, ss)
        }
        (
            PathSegment::ImplTrait { trait_base: ct, trait_args: cta, self_ty: cs },
            PathSegment::ImplTrait { trait_base: st, trait_args: sta, self_ty: ss },
        )
        | (
            PathSegment::QualifiedAs { trait_base: ct, trait_args: cta, self_ty: cs },
            PathSegment::QualifiedAs { trait_base: st, trait_args: sta, self_ty: ss },
        ) => {
            trait_bases_compatible(ct, st)
                && monomorphic_slice_eq(&non_region_slice(cta), &non_region_slice(sta))
                && monomorphic_arg_eq(cs, ss)
        }
        _ => false,
    })
}

/// Checks whether a `/selected` entry `(census_path, selected_path)` can be
/// produced by one of the validated `instantiations`
/// (`(inst_path, inst_args)`).
#[cfg(test)]
pub(crate) fn matches_instantiation(
    census_path: &str,
    selected_path: &str,
    instantiations: &[(String, Vec<String>)],
) -> bool {
    matches_instantiation_with_ctx(
        census_path,
        selected_path,
        instantiations,
        &MatchContext::default(),
    )
}

/// Checks whether `(census_path, selected_path)` can be produced by one of
/// `instantiations` under `ctx`.
///
/// Matches `anneal-rustc-capture`'s `mono::instantiate_body`:
/// - Zero-argument (`inst_args.is_empty()`) and lifetime-only
///   ([`is_region_only_args`]) entries carry no type or const arguments, so
///   `inst_path == census_path` and [`same_monomorphic_def`] holds on
///   `(census_path, selected_path)`.
/// - Entries with type or const arguments and `inst_path == census_path`
///   instantiate a generic free function, generic `impl` method, or default
///   trait method in place (`resolved_def == target_def`), so `selected_path`
///   must carry concrete `<...>` arguments structurally matching `inst_args`
///   and must not collapse to the uninstantiated `census_path` skeleton.
/// - Entries with type or const arguments and `inst_path != census_path` arise
///   when `Instance::try_resolve` dispatches `[mod::...::]Trait::method` to a
///   concrete or generic trait `impl` method `census_path` for the same trait
///   and method, with `inst_args[0]` matching the resolved `Self` type.
pub(crate) fn matches_instantiation_with_ctx(
    census_path: &str,
    selected_path: &str,
    instantiations: &[(String, Vec<String>)],
    ctx: &MatchContext<'_>,
) -> bool {
    instantiations
        .iter()
        .any(|(ip, args)| matches_single_instantiation(census_path, selected_path, ip, args, ctx))
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum PathSegment {
    Ident { base: String, generic_args: Option<Vec<CheckedArg>> },
    ImplTrait { trait_base: Vec<String>, trait_args: Vec<CheckedArg>, self_ty: CheckedArg },
    ImplInherent { self_ty: CheckedArg },
    QualifiedAs { trait_base: Vec<String>, trait_args: Vec<CheckedArg>, self_ty: CheckedArg },
}

fn non_region_args(args: &Option<Vec<CheckedArg>>) -> Vec<&CheckedArg> {
    match args {
        None => Vec::new(),
        Some(list) => non_region_slice(list),
    }
}

fn non_region_slice(args: &[CheckedArg]) -> Vec<&CheckedArg> {
    args.iter().filter(|a| !matches!(a, CheckedArg::Region)).collect()
}

fn matches_single_instantiation(
    census_path: &str,
    selected_path: &str,
    ip: &str,
    args: &[String],
    ctx: &MatchContext<'_>,
) -> bool {
    let Some(cen_segs) = parse_callable_segments(census_path) else {
        return false;
    };
    let Some(sel_segs) = parse_callable_segments(selected_path) else {
        return false;
    };
    if args.is_empty() || is_region_only_args(args) {
        return ip == census_path && same_monomorphic_def(census_path, selected_path);
    }
    let Some(parsed_args) =
        args.iter().map(|a| parse_arg_str(a, ArgMode::Request)).collect::<Option<Vec<_>>>()
    else {
        return false;
    };
    let req_non_region = non_region_slice(&parsed_args);
    if req_non_region.is_empty() {
        return false;
    }

    if ip == census_path {
        if let Some((sel_self, sel_trait_args, sel_method_args)) =
            extract_default_trait_method_parts(&cen_segs, &sel_segs)
        {
            return match_trait_dispatch_args(
                &req_non_region,
                sel_self,
                &sel_trait_args,
                &sel_method_args,
                ctx,
            );
        }
        if !selected_path.contains('<')
            || same_monomorphic_def(census_path, selected_path)
            || !segments_match_same_def(&cen_segs, &sel_segs)
        {
            return false;
        }
        return direct_args_match_segments(&req_non_region, &cen_segs, &sel_segs, ctx);
    }

    if ip.contains('<') {
        return false;
    }
    let Some(ip_segs) = parse_callable_segments(ip) else {
        return false;
    };
    if ip_segs.len() < 2 {
        return false;
    }
    let mut ip_idents = Vec::with_capacity(ip_segs.len());
    for seg in &ip_segs {
        match seg {
            PathSegment::Ident { base, generic_args: None } => ip_idents.push(base.clone()),
            _ => return false,
        }
    }
    let (ip_method, ip_trait) = ip_idents.split_last().expect("len >= 2");
    if cen_segs.len() < 2 || !segments_match_same_def(&cen_segs, &sel_segs) {
        return false;
    }
    let cen_method = match cen_segs.last() {
        Some(PathSegment::Ident { base, .. }) => base,
        _ => return false,
    };
    if cen_method != ip_method {
        return false;
    }
    let cen_impl_trait = match &cen_segs[cen_segs.len() - 2] {
        PathSegment::ImplTrait { trait_base, .. } | PathSegment::QualifiedAs { trait_base, .. } => {
            trait_base
        }
        _ => return false,
    };
    if !trait_bases_compatible(ip_trait, cen_impl_trait) {
        return false;
    }
    let Some((sel_self, sel_trait_args, sel_method_args)) = extract_impl_trait_parts(&sel_segs)
    else {
        return false;
    };
    match_trait_dispatch_args(&req_non_region, sel_self, &sel_trait_args, &sel_method_args, ctx)
}

/// Extracts `(self_ty, trait_args, method_args)` when `(cen_segs, sel_segs)`
/// represents a default trait method (`[mod::...::]Trait::method` in `census`,
/// rendered as `<SelfTy as [mod::...::]Trait>::method` by
/// `def_path_str_with_args`).
fn extract_default_trait_method_parts<'a>(
    cen_segs: &[PathSegment],
    sel_segs: &'a [PathSegment],
) -> Option<(&'a CheckedArg, Vec<&'a CheckedArg>, Vec<&'a CheckedArg>)> {
    let [PathSegment::QualifiedAs { trait_base: sel_trait, trait_args: sel_targs, self_ty }, PathSegment::Ident { base: sel_m, generic_args: sel_margs }] =
        sel_segs
    else {
        return None;
    };
    if cen_segs.len() < 2 {
        return None;
    }
    let mut cen_idents = Vec::with_capacity(cen_segs.len());
    for seg in cen_segs {
        match seg {
            PathSegment::Ident { base, generic_args: None } => cen_idents.push(base.clone()),
            _ => return None,
        }
    }
    let (cen_m, cen_trait) = cen_idents.split_last()?;
    if cen_m != sel_m || !trait_bases_compatible(cen_trait, sel_trait) {
        return None;
    }
    Some((self_ty, non_region_slice(sel_targs), non_region_args(sel_margs)))
}

fn extract_impl_trait_parts(
    sel_segs: &[PathSegment],
) -> Option<(&CheckedArg, Vec<&CheckedArg>, Vec<&CheckedArg>)> {
    if sel_segs.len() < 2 {
        return None;
    }
    let method_args = match sel_segs.last()? {
        PathSegment::Ident { generic_args, .. } => non_region_args(generic_args),
        _ => return None,
    };
    match &sel_segs[sel_segs.len() - 2] {
        PathSegment::ImplTrait { trait_args, self_ty, .. }
        | PathSegment::QualifiedAs { trait_args, self_ty, .. } => {
            Some((self_ty, non_region_slice(trait_args), method_args))
        }
        _ => None,
    }
}

fn match_trait_dispatch_args(
    req_non_region: &[&CheckedArg],
    sel_self: &CheckedArg,
    sel_trait_args: &[&CheckedArg],
    sel_method_args: &[&CheckedArg],
    ctx: &MatchContext<'_>,
) -> bool {
    let m = sel_method_args.len();
    if req_non_region.len() < 1 + sel_trait_args.len() + m {
        return false;
    }
    if !arg_compatible(req_non_region[0], sel_self, ctx) {
        return false;
    }
    let req_method_start = req_non_region.len() - m;
    for (req_m, sel_m) in req_non_region[req_method_start..].iter().zip(sel_method_args) {
        if !arg_compatible(req_m, sel_m, ctx) {
            return false;
        }
    }
    let req_trait_args = &req_non_region[1..req_method_start];
    // `rustc` may elide trailing default type arguments on `Trait<...>` in
    // `selected_path`, while `mono::instantiate_body` requires all arguments.
    sel_trait_args
        .iter()
        .zip(req_trait_args)
        .all(|(sel_t, req_t)| arg_compatible(req_t, sel_t, ctx))
}

fn direct_args_match_segments(
    req_non_region: &[&CheckedArg],
    cen_segs: &[PathSegment],
    sel_segs: &[PathSegment],
    ctx: &MatchContext<'_>,
) -> bool {
    let Some(PathSegment::Ident { generic_args: sel_last_args, .. }) = sel_segs.last() else {
        return false;
    };
    let sel_method_args = non_region_args(sel_last_args);
    let has_impl = cen_segs.len() >= 2
        && matches!(
            cen_segs[cen_segs.len() - 2],
            PathSegment::ImplTrait { .. }
                | PathSegment::ImplInherent { .. }
                | PathSegment::QualifiedAs { .. }
        );
    if !has_impl {
        // Free function: `rustc` forbids default type/const parameters on `fn`
        // items, so non-region generic arguments align 1-for-1 with the
        // trailing `::<...>` on `selected_path`.
        return req_non_region.len() == sel_method_args.len()
            && req_non_region.iter().zip(&sel_method_args).all(|(r, s)| arg_compatible(r, s, ctx));
    }

    let m = sel_method_args.len();
    if req_non_region.len() < m {
        return false;
    }
    let impl_req_args = &req_non_region[..req_non_region.len() - m];
    for (req_m, sel_m) in req_non_region[req_non_region.len() - m..].iter().zip(&sel_method_args) {
        if !arg_compatible(req_m, sel_m, ctx) {
            return false;
        }
    }
    if impl_req_args.is_empty() {
        // Only the method itself had generic parameters; the enclosing `impl`
        // header must remain uninstantiated.
        return match (&cen_segs[cen_segs.len() - 2], &sel_segs[sel_segs.len() - 2]) {
            (
                PathSegment::ImplInherent { self_ty: cs },
                PathSegment::ImplInherent { self_ty: ss },
            ) => monomorphic_arg_eq(cs, ss),
            (
                PathSegment::ImplTrait { trait_args: cta, self_ty: cs, .. },
                PathSegment::ImplTrait { trait_args: sta, self_ty: ss, .. },
            )
            | (
                PathSegment::QualifiedAs { trait_args: cta, self_ty: cs, .. },
                PathSegment::QualifiedAs { trait_args: sta, self_ty: ss, .. },
            ) => {
                monomorphic_slice_eq(&non_region_slice(cta), &non_region_slice(sta))
                    && monomorphic_arg_eq(cs, ss)
            }
            _ => false,
        };
    }

    let (cen_self, cen_targs) = match &cen_segs[cen_segs.len() - 2] {
        PathSegment::ImplInherent { self_ty } => (self_ty, &[][..]),
        PathSegment::ImplTrait { trait_args, self_ty, .. }
        | PathSegment::QualifiedAs { trait_args, self_ty, .. } => (self_ty, trait_args.as_slice()),
        PathSegment::Ident { .. } => return false,
    };
    let (sel_self, sel_targs) = match &sel_segs[sel_segs.len() - 2] {
        PathSegment::ImplInherent { self_ty } => (self_ty, &[][..]),
        PathSegment::ImplTrait { trait_args, self_ty, .. }
        | PathSegment::QualifiedAs { trait_args, self_ty, .. } => (self_ty, trait_args.as_slice()),
        PathSegment::Ident { .. } => return false,
    };

    let mut bindings: BTreeMap<String, CheckedArg> = BTreeMap::new();
    let mut wildcard_seen = false;
    let cen_tnr = non_region_slice(cen_targs);
    let sel_tnr = non_region_slice(sel_targs);
    if sel_tnr.len() > cen_tnr.len() {
        return false;
    }
    for (cp, sp) in cen_tnr.iter().zip(&sel_tnr) {
        if !unify_impl_pattern(cp, sp, &mut bindings, &mut wildcard_seen, ctx) {
            return false;
        }
    }
    if sel_tnr.len() < cen_tnr.len() {
        wildcard_seen = true;
    }
    if !unify_impl_pattern(cen_self, sel_self, &mut bindings, &mut wildcard_seen, ctx) {
        return false;
    }

    match_impl_bindings(impl_req_args, &bindings, wildcard_seen, ctx)
}

fn segments_match_same_def(cen: &[PathSegment], sel: &[PathSegment]) -> bool {
    if cen.is_empty() || sel.is_empty() {
        return false;
    }
    if !matches!(cen.last(), Some(PathSegment::Ident { .. }))
        || !matches!(sel.last(), Some(PathSegment::Ident { .. }))
    {
        return false;
    }
    if cen.len() == sel.len() {
        return cen.iter().zip(sel).all(|(c, s)| match (c, s) {
            (PathSegment::Ident { base: cb, .. }, PathSegment::Ident { base: sb, .. }) => cb == sb,
            (PathSegment::ImplInherent { .. }, PathSegment::ImplInherent { .. }) => true,
            (
                PathSegment::ImplTrait { trait_base: ct, .. },
                PathSegment::ImplTrait { trait_base: st, .. },
            )
            | (
                PathSegment::QualifiedAs { trait_base: ct, .. },
                PathSegment::QualifiedAs { trait_base: st, .. },
            )
            | (
                PathSegment::ImplTrait { trait_base: ct, .. },
                PathSegment::QualifiedAs { trait_base: st, .. },
            ) => trait_bases_compatible(ct, st),
            _ => false,
        });
    }
    // When a blanket `impl` inside a submodule (`m::<impl Tr for T>::f`) is
    // instantiated at a type in that module (`m::Foo`), `rustc` switches from
    // module-prefixed `<impl Tr for ...>` to root-level `<m::Foo as Tr>::f`.
    if cen.len() >= 3 {
        if let (
            [mod_segs @ .., PathSegment::ImplTrait { trait_base: ct, .. }, PathSegment::Ident { base: cm, .. }],
            [PathSegment::QualifiedAs { trait_base: st, self_ty, .. }, PathSegment::Ident { base: sm, .. }],
        ) = (cen, sel)
        {
            if cm != sm || !trait_bases_compatible(ct, st) {
                return false;
            }
            let mut mod_prefix = Vec::with_capacity(mod_segs.len());
            for seg in mod_segs {
                match seg {
                    PathSegment::Ident { base, generic_args: None } if base != "_" => {
                        mod_prefix.push(base.as_str());
                    }
                    _ => return false,
                }
            }
            return ty_mentions_module_prefix(self_ty, &mod_prefix);
        }
    }
    false
}

fn ty_mentions_module_prefix(ty: &CheckedArg, prefix: &[&str]) -> bool {
    match ty {
        CheckedArg::Adt { leading_colons: false, path, args } => {
            (path.len() > prefix.len()
                && path.iter().take(prefix.len()).map(String::as_str).eq(prefix.iter().copied()))
                || args.iter().any(|a| ty_mentions_module_prefix(a, prefix))
        }
        CheckedArg::Adt { args, .. } | CheckedArg::Tuple(args) => {
            args.iter().any(|a| ty_mentions_module_prefix(a, prefix))
        }
        CheckedArg::Array(elem, _)
        | CheckedArg::Slice(elem)
        | CheckedArg::Ref { elem, .. }
        | CheckedArg::RawPtr { elem, .. } => ty_mentions_module_prefix(elem, prefix),
        CheckedArg::FnPtr { inputs, output, .. } => {
            inputs.iter().any(|a| ty_mentions_module_prefix(a, prefix))
                || ty_mentions_module_prefix(output, prefix)
        }
        _ => false,
    }
}

fn trait_bases_compatible(a: &[String], b: &[String]) -> bool {
    let [.., a_leaf] = a else { return false };
    let [.., b_leaf] = b else { return false };
    if a_leaf != b_leaf {
        return false;
    }
    if a.ends_with(b) || b.ends_with(a) {
        return true;
    }
    // Re-exported traits (`core::ops::Deref` vs `core::ops::deref::Deref`,
    // `core::iter::Iterator` vs `core::iter::traits::iterator::Iterator`,
    // `std::ops::Deref` vs `core::ops::deref::Deref`, or sibling
    // `dep::api::Trait` vs `dep::imp::Trait`) preserve the root namespace and
    // leaf trait identifier while expanding private intermediate modules under
    // `with_no_visible_paths!`. Distinct top-level local modules
    // (`mod_a::TraitA` vs `mod_c::TraitA`) disagree at index 0.
    matches!(
        (a[0].as_str(), b[0].as_str()),
        (x, y) if x == y || matches!((x, y), ("std", "core" | "alloc") | ("core" | "alloc", "std"))
    )
}

fn parse_callable_segments(path: &str) -> Option<Vec<PathSegment>> {
    let raw_segs = split_raw_segments(path)?;
    let mut out = Vec::with_capacity(raw_segs.len());
    for raw in raw_segs {
        out.push(parse_segment(raw)?);
    }
    if !matches!(out.last(), Some(PathSegment::Ident { .. })) {
        return None;
    }
    Some(out)
}

fn parse_segment(raw: &str) -> Option<PathSegment> {
    if raw.starts_with('<') {
        if !raw.ends_with('>') || skip_angle_group(raw, 0) != Some(raw.len()) {
            return None;
        }
        let inner = raw[1..raw.len() - 1].trim();
        if let Some(after_impl) =
            inner.strip_prefix("impl").filter(|rest| rest.starts_with(' ') || rest.starts_with('<'))
        {
            let rest = if after_impl.starts_with('<') {
                let end = skip_angle_group(after_impl, 0)?;
                &after_impl[end..]
            } else {
                after_impl
            }
            .trim();
            if rest.is_empty() {
                return None;
            }
            if let Some(for_idx) = find_top_level_keyword(rest, " for ") {
                let trait_str = rest[..for_idx].trim();
                let self_str = rest[for_idx + 5..].trim();
                if trait_str.is_empty() || self_str.is_empty() {
                    return None;
                }
                let (trait_base, trait_args) = parse_trait_header(trait_str)?;
                let self_ty = parse_ty_str(self_str, ArgMode::Compiler)?;
                return Some(PathSegment::ImplTrait { trait_base, trait_args, self_ty });
            }
            let self_ty = parse_ty_str(rest, ArgMode::Compiler)?;
            return Some(PathSegment::ImplInherent { self_ty });
        }
        let as_idx = find_top_level_keyword(inner, " as ")?;
        let self_str = inner[..as_idx].trim();
        let trait_str = inner[as_idx + 4..].trim();
        if self_str.is_empty() || trait_str.is_empty() {
            return None;
        }
        let self_ty = parse_ty_str(self_str, ArgMode::Compiler)?;
        let (trait_base, trait_args) = parse_trait_header(trait_str)?;
        return Some(PathSegment::QualifiedAs { trait_base, trait_args, self_ty });
    }
    if let Some(lt_idx) = raw.find('<') {
        let prefix = &raw[..lt_idx];
        let base = prefix.strip_suffix("::").unwrap_or(prefix);
        if base.is_empty() || base.contains(':') || base.contains('>') {
            return None;
        }
        if skip_angle_group(raw, lt_idx) != Some(raw.len()) {
            return None;
        }
        let generic_args = parse_angle_args_str(&raw[lt_idx..], ArgMode::Compiler)?;
        Some(PathSegment::Ident {
            base: strip_raw_ident(base).to_owned(),
            generic_args: Some(generic_args),
        })
    } else {
        if raw.is_empty() || raw.contains(':') || raw.contains('>') {
            return None;
        }
        Some(PathSegment::Ident { base: strip_raw_ident(raw).to_owned(), generic_args: None })
    }
}

fn strip_raw_ident(s: &str) -> &str {
    s.strip_prefix("r#")
        .filter(|rest| rest.chars().next().is_some_and(|c| c.is_alphabetic() || c == '_'))
        .unwrap_or(s)
}

fn parse_trait_header(trait_str: &str) -> Option<(Vec<String>, Vec<CheckedArg>)> {
    let s = trait_str.strip_prefix("::").unwrap_or(trait_str);
    let raw_segs = split_raw_segments(s)?;
    let mut idents = Vec::with_capacity(raw_segs.len());
    let mut last_args = Vec::new();
    for (idx, raw) in raw_segs.iter().enumerate() {
        let is_last = idx + 1 == raw_segs.len();
        match parse_segment(raw)? {
            PathSegment::Ident { base, generic_args } => {
                idents.push(base);
                if let Some(args) = generic_args {
                    if !is_last {
                        return None;
                    }
                    last_args = args;
                }
            }
            _ => return None,
        }
    }
    if idents.is_empty() {
        None
    } else {
        Some((idents, last_args))
    }
}

fn split_raw_segments(s: &str) -> Option<Vec<&str>> {
    if s.is_empty() {
        return None;
    }
    let bytes = s.as_bytes();
    let mut segs = Vec::new();
    let mut seg_start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'<' {
            i = skip_angle_group(s, i)?;
        } else if i + 2 <= bytes.len() && &bytes[i..i + 2] == b"::" {
            let after = &s[i + 2..];
            let turbofish_end = if after.starts_with('<') && i > seg_start && bytes[i - 1] != b'>' {
                let group_end = skip_angle_group(after, 0)?;
                let inner = after[1..group_end - 1].trim();
                let is_impl = inner
                    .strip_prefix("impl")
                    .is_some_and(|r| r.starts_with(' ') || r.starts_with('<'));
                let is_qualified_as = !is_impl && find_top_level_keyword(inner, " as ").is_some();
                (!is_impl && !is_qualified_as).then_some(i + 2 + group_end)
            } else {
                None
            };
            if let Some(next_i) = turbofish_end {
                i = next_i;
            } else {
                if i == seg_start {
                    return None;
                }
                segs.push(&s[seg_start..i]);
                i += 2;
                seg_start = i;
                if seg_start == bytes.len() {
                    return None;
                }
            }
        } else if bytes[i] == b'>' {
            return None;
        } else {
            let ch = s[i..].chars().next()?;
            i += ch.len_utf8();
        }
    }
    if seg_start == bytes.len() {
        return None;
    }
    segs.push(&s[seg_start..]);
    Some(segs)
}

fn find_top_level_keyword(s: &str, kw: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let kw_bytes = kw.as_bytes();
    let mut depth = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\'' {
            if let Some((_, next)) = parse_char_lit_at(s, i) {
                i = next;
                continue;
            }
        }
        if i + 2 <= bytes.len() && &bytes[i..i + 2] == b"->" {
            i += 2;
            continue;
        }
        match bytes[i] {
            b'<' => {
                depth += 1;
                i += 1;
            }
            b'>' => {
                depth = depth.checked_sub(1)?;
                i += 1;
            }
            _ => {
                if depth == 0
                    && i + kw_bytes.len() <= bytes.len()
                    && &bytes[i..i + kw_bytes.len()] == kw_bytes
                {
                    return Some(i);
                }
                let ch = s[i..].chars().next()?;
                i += ch.len_utf8();
            }
        }
    }
    None
}

fn parse_char_lit_at(s: &str, pos: usize) -> Option<(char, usize)> {
    let rest = s.get(pos..)?;
    if !rest.starts_with('\'') {
        return None;
    }
    let mut chars = rest[1..].char_indices();
    let (_, ch0) = chars.next()?;
    if ch0 == '\'' {
        return None;
    }
    let (decoded, after_idx) = if ch0 == '\\' {
        let (_, esc) = chars.next()?;
        match esc {
            'n' => ('\n', 3),
            'r' => ('\r', 3),
            't' => ('\t', 3),
            '\\' => ('\\', 3),
            '\'' => ('\'', 3),
            '"' => ('"', 3),
            '0' => ('\0', 3),
            'x' => {
                let (_, h1) = chars.next()?;
                let (_, h2) = chars.next()?;
                let byte = u8::from_str_radix(&format!("{h1}{h2}"), 16).ok()?;
                if byte > 0x7f {
                    return None;
                }
                (char::from(byte), 5)
            }
            'u' => {
                let (_, open) = chars.next()?;
                if open != '{' {
                    return None;
                }
                let mut hex = String::new();
                let mut close_off = None;
                for (off, c) in chars {
                    if c == '}' {
                        close_off = Some(1 + off + 1);
                        break;
                    }
                    if hex.len() >= 6 || !c.is_ascii_hexdigit() {
                        return None;
                    }
                    hex.push(c);
                }
                let end_brace = close_off?;
                if hex.is_empty() {
                    return None;
                }
                let code = u32::from_str_radix(&hex, 16).ok()?;
                (char::from_u32(code)?, end_brace)
            }
            _ => return None,
        }
    } else {
        (ch0, 1 + ch0.len_utf8())
    };
    rest.get(after_idx..)?.starts_with('\'').then_some((decoded, pos + after_idx + 1))
}

fn skip_angle_group(s: &str, start_lt: usize) -> Option<usize> {
    let bytes = s.as_bytes();
    if bytes.get(start_lt) != Some(&b'<') {
        return None;
    }
    let mut depth = 0usize;
    let mut i = start_lt;
    while i < bytes.len() {
        if bytes[i] == b'\'' {
            if let Some((_, next)) = parse_char_lit_at(s, i) {
                i = next;
                continue;
            }
        }
        if depth > 0 && i + 2 <= bytes.len() && &bytes[i..i + 2] == b"->" {
            i += 2;
            continue;
        }
        match bytes[i] {
            b'<' => {
                depth += 1;
                i += 1;
            }
            b'>' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(i + 1);
                }
                i += 1;
            }
            _ => {
                let ch = s[i..].chars().next()?;
                i += ch.len_utf8();
            }
        }
    }
    None
}

#[cfg(test)]
pub(crate) fn normalize_uint_word(word: &str) -> String {
    let Some(first) = word.bytes().next() else {
        return word.to_owned();
    };
    if !first.is_ascii_digit() {
        return word.to_owned();
    }
    let mut p = ArgParser { src: word, pos: 0, mode: ArgMode::Request };
    match p.parse_uint_lit() {
        Some(n) if p.rest().is_empty() => n.to_string(),
        _ => word.to_owned(),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ArgMode {
    /// Strict `scope.instantiations` argument grammar from
    /// `anneal-rustc-capture`'s `mono::Parser`.
    Request,
    /// Compiler-formatted paths (`census[].path` and `selected[].path`).
    Compiler,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum ArrayLen {
    Const(u64),
    Param(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum CheckedArg {
    Region,
    ConstBool(bool),
    ConstChar(char),
    ConstInt {
        negative: bool,
        magnitude: u128,
    },
    Unit,
    Never,
    Prim(&'static str),
    Tuple(Vec<CheckedArg>),
    Array(Box<CheckedArg>, ArrayLen),
    Slice(Box<CheckedArg>),
    Ref {
        mutable: bool,
        elem: Box<CheckedArg>,
    },
    RawPtr {
        mutable: bool,
        elem: Box<CheckedArg>,
    },
    FnPtr {
        is_unsafe: bool,
        abi: String,
        inputs: Vec<CheckedArg>,
        c_variadic: bool,
        output: Box<CheckedArg>,
    },
    Adt {
        leading_colons: bool,
        path: Vec<String>,
        args: Vec<CheckedArg>,
    },
    CompilerOnly(String),
}

fn monomorphic_slice_eq(a: &[&CheckedArg], b: &[&CheckedArg]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| monomorphic_arg_eq(x, y))
}

fn monomorphic_arg_eq(cen: &CheckedArg, sel: &CheckedArg) -> bool {
    match (cen, sel) {
        (CheckedArg::Region, CheckedArg::Region)
        | (CheckedArg::Unit, CheckedArg::Unit)
        | (CheckedArg::Never, CheckedArg::Never) => true,
        (CheckedArg::ConstBool(a), CheckedArg::ConstBool(b)) => a == b,
        (CheckedArg::ConstChar(a), CheckedArg::ConstChar(b)) => a == b,
        (
            CheckedArg::ConstInt { negative: na, magnitude: ma },
            CheckedArg::ConstInt { negative: nb, magnitude: mb },
        ) => na == nb && ma == mb,
        (CheckedArg::Prim(a), CheckedArg::Prim(b)) => a == b,
        (CheckedArg::Tuple(ca), CheckedArg::Tuple(sa)) => {
            ca.len() == sa.len() && ca.iter().zip(sa).all(|(x, y)| monomorphic_arg_eq(x, y))
        }
        (CheckedArg::Slice(ce), CheckedArg::Slice(se)) => monomorphic_arg_eq(ce, se),
        (CheckedArg::Array(ce, ArrayLen::Const(m)), CheckedArg::Array(se, ArrayLen::Const(n))) => {
            m == n && monomorphic_arg_eq(ce, se)
        }
        (CheckedArg::Array(ce, ArrayLen::Param(a)), CheckedArg::Array(se, ArrayLen::Param(b))) => {
            a == b && monomorphic_arg_eq(ce, se)
        }
        (CheckedArg::Ref { mutable: cm, elem: ce }, CheckedArg::Ref { mutable: sm, elem: se })
        | (
            CheckedArg::RawPtr { mutable: cm, elem: ce },
            CheckedArg::RawPtr { mutable: sm, elem: se },
        ) => cm == sm && monomorphic_arg_eq(ce, se),
        (
            CheckedArg::FnPtr { is_unsafe: cu, abi: ca, inputs: ci, c_variadic: cv, output: co },
            CheckedArg::FnPtr { is_unsafe: su, abi: sa, inputs: si, c_variadic: sv, output: so },
        ) => {
            cu == su
                && ca == sa
                && cv == sv
                && ci.len() == si.len()
                && ci.iter().zip(si).all(|(x, y)| monomorphic_arg_eq(x, y))
                && monomorphic_arg_eq(co, so)
        }
        (
            CheckedArg::Adt { path: cp, args: ca, .. },
            CheckedArg::Adt { path: sp, args: sa, .. },
        ) => {
            let ca_nr = non_region_slice(ca);
            let sa_nr = non_region_slice(sa);
            monomorphic_adt_paths_compatible(cp, sp, !ca_nr.is_empty())
                && monomorphic_slice_eq(&ca_nr, &sa_nr)
        }
        (CheckedArg::CompilerOnly(a), CheckedArg::CompilerOnly(b)) => a == b,
        _ => false,
    }
}

fn monomorphic_adt_paths_compatible(cp: &[String], sp: &[String], has_args: bool) -> bool {
    let ([.., c_leaf], [.., s_leaf]) = (cp, sp) else {
        return false;
    };
    if c_leaf != s_leaf {
        return false;
    }
    if cp == sp {
        return true;
    }
    if cp.len() >= 2 && sp.len() >= 2 {
        return cp[0] == sp[0] || (is_stdlib_root(&cp[0]) && is_stdlib_root(&sp[0]));
    }
    // `tcx.def_path_str` trims standard-library prelude types (`Option<T>`,
    // `Result<T, E>`, `Box<T>`, `Vec<T>`, `String`), while
    // `with_no_trimmed_paths!` expands them under `core`/`alloc`/`std`. Crate-
    // local submodule types (`x::T`) are never trimmed to bare `T` by
    // `def_path_str`, so bare type parameters (`T`) never collide with `x::T`.
    cp.len() == 1
        && sp.len() >= 2
        && is_stdlib_root(&sp[0])
        && (has_args || matches!(c_leaf.as_str(), "String" | "Infallible" | "Ordering"))
}

fn is_stdlib_root(seg: &str) -> bool {
    matches!(seg, "core" | "alloc" | "std")
}

/// Checks whether a parsed `scope.instantiations` argument `req` can produce
/// the concrete argument `sel` printed in `selected_path`.
fn arg_compatible(req: &CheckedArg, sel: &CheckedArg, ctx: &MatchContext<'_>) -> bool {
    if let CheckedArg::Adt { leading_colons, path, .. } = req {
        if is_known_ty_alias(*leading_colons, path, ctx) {
            return true;
        }
    }
    if matches!(sel, CheckedArg::CompilerOnly(_)) {
        return true;
    }
    match (req, sel) {
        (CheckedArg::Region, CheckedArg::Region)
        | (CheckedArg::Unit, CheckedArg::Unit)
        | (CheckedArg::Never, CheckedArg::Never) => true,
        (CheckedArg::ConstBool(a), CheckedArg::ConstBool(b)) => a == b,
        (CheckedArg::ConstChar(a), CheckedArg::ConstChar(b)) => a == b,
        (
            CheckedArg::ConstInt { negative: na, magnitude: ma },
            CheckedArg::ConstInt { negative: nb, magnitude: mb },
        ) => na == nb && ma == mb,
        (CheckedArg::Prim(a), CheckedArg::Prim(b)) => a == b,
        (CheckedArg::Tuple(ra), CheckedArg::Tuple(sa)) => {
            ra.len() == sa.len() && ra.iter().zip(sa).all(|(r, s)| arg_compatible(r, s, ctx))
        }
        (CheckedArg::Slice(re), CheckedArg::Slice(se)) => arg_compatible(re, se, ctx),
        (CheckedArg::Array(re, ArrayLen::Const(m)), CheckedArg::Array(se, ArrayLen::Const(n))) => {
            m == n && arg_compatible(re, se, ctx)
        }
        (CheckedArg::Ref { mutable: rm, elem: re }, CheckedArg::Ref { mutable: sm, elem: se })
        | (
            CheckedArg::RawPtr { mutable: rm, elem: re },
            CheckedArg::RawPtr { mutable: sm, elem: se },
        ) => rm == sm && arg_compatible(re, se, ctx),
        (
            CheckedArg::FnPtr { is_unsafe: ru, abi: ra, inputs: ri, c_variadic: rv, output: ro },
            CheckedArg::FnPtr { is_unsafe: su, abi: sa, inputs: si, c_variadic: sv, output: so },
        ) => {
            ru == su
                && ra == sa
                && rv == sv
                && ri.len() == si.len()
                && ri.iter().zip(si).all(|(r, s)| arg_compatible(r, s, ctx))
                && arg_compatible(ro, so, ctx)
        }
        (
            CheckedArg::Adt { leading_colons: rl, path: rp, args: ra },
            CheckedArg::Adt { leading_colons: sl, path: sp, args: sa },
        ) => {
            if !adt_paths_compatible(*rl, rp, *sl, sp, ctx) {
                return false;
            }
            let ra_nr = non_region_slice(ra);
            let sa_nr = non_region_slice(sa);
            // `rustc` elides trailing default type arguments in
            // `selected_path`, while `mono::instantiate_body` requires all
            // arguments explicitly.
            sa_nr.len() <= ra_nr.len()
                && sa_nr.iter().zip(&ra_nr).all(|(s, r)| arg_compatible(r, s, ctx))
        }
        _ => false,
    }
}

fn is_known_ty_alias(leading_colons: bool, path: &[String], ctx: &MatchContext<'_>) -> bool {
    let Some(aliases) = ctx.ty_aliases else {
        return false;
    };
    if aliases.is_empty() || path.is_empty() {
        return false;
    }
    let normalized = strip_local_crate_prefix(leading_colons, path, ctx.crate_name);
    let Some(rel) = normalized else {
        return false;
    };
    if rel.len() >= 2 && is_stdlib_root(&rel[0]) && ctx.crate_name != Some(rel[0].as_str()) {
        return false;
    }
    let joined = rel.join("::");
    if aliases.contains(&joined) {
        return true;
    }
    // A `pub use sub::MyAlias;` re-export at crate root lets a relative request
    // path spell `MyAlias` while `census` records `sub::MyAlias`, provided the
    // crate root does not define a distinct concrete ADT of that name.
    if rel.len() == 1 && !ctx.concrete_types.is_some_and(|types| types.contains(&joined)) {
        let suffix = format!("::{}", rel[0]);
        return aliases.iter().any(|a| a.ends_with(&suffix));
    }
    false
}

fn strip_local_crate_prefix<'a>(
    leading_colons: bool,
    path: &'a [String],
    crate_name: Option<&str>,
) -> Option<&'a [String]> {
    if path.is_empty() {
        return None;
    }
    if path[0] == "crate" {
        return (!leading_colons && path.len() >= 2).then_some(&path[1..]);
    }
    if let Some(krate) = crate_name {
        if path[0] == krate && path.len() >= 2 {
            return Some(&path[1..]);
        }
    }
    (!leading_colons).then_some(path)
}

fn adt_paths_compatible(
    req_leading: bool,
    req_path: &[String],
    sel_leading: bool,
    sel_path: &[String],
    ctx: &MatchContext<'_>,
) -> bool {
    let ([.., req_leaf], [.., sel_leaf]) = (req_path, sel_path) else {
        return false;
    };
    if req_leaf != sel_leaf {
        return false;
    }
    let stripped_local = strip_local_crate_prefix(req_leading, req_path, ctx.crate_name);
    let (norm_req, req_is_ext_abs) = match stripped_local {
        Some(stripped)
            if req_leading || req_path[0] == "crate" || sel_path.first() != req_path.first() =>
        {
            (stripped, false)
        }
        Some(_) => (req_path, false),
        None => (req_path, true),
    };
    let norm_sel = sel_path;
    if norm_req == norm_sel && (!req_is_ext_abs || sel_leading || norm_req.len() >= 2) {
        return true;
    }
    let is_distinct_local_adt = || {
        let joined = norm_req.join("::");
        ctx.concrete_types.is_some_and(|types| types.contains(&joined))
    };
    if !req_is_ext_abs && norm_sel.ends_with(norm_req) {
        return !is_distinct_local_adt();
    }
    if norm_req.len() >= 2 && norm_sel.len() >= 2 {
        if is_stdlib_root(&norm_req[0]) && is_stdlib_root(&norm_sel[0]) {
            return true;
        }
        if norm_req[0] == norm_sel[0] {
            return !is_distinct_local_adt();
        }
    }
    false
}

fn unify_impl_pattern(
    pat: &CheckedArg,
    concrete: &CheckedArg,
    bindings: &mut BTreeMap<String, CheckedArg>,
    wildcard_seen: &mut bool,
    ctx: &MatchContext<'_>,
) -> bool {
    if matches!(pat, CheckedArg::CompilerOnly(_)) || matches!(concrete, CheckedArg::CompilerOnly(_))
    {
        *wildcard_seen = true;
        return true;
    }
    if let CheckedArg::Adt { leading_colons: false, path, args } = pat {
        if path.len() == 1 && args.is_empty() {
            let name = &path[0];
            if let Some(prev) = bindings.get(name) {
                return prev == concrete;
            }
            bindings.insert(name.clone(), concrete.clone());
            return true;
        }
    }
    match (pat, concrete) {
        (CheckedArg::Region, CheckedArg::Region)
        | (CheckedArg::Unit, CheckedArg::Unit)
        | (CheckedArg::Never, CheckedArg::Never) => true,
        (CheckedArg::ConstBool(a), CheckedArg::ConstBool(b)) => a == b,
        (CheckedArg::ConstChar(a), CheckedArg::ConstChar(b)) => a == b,
        (
            CheckedArg::ConstInt { negative: na, magnitude: ma },
            CheckedArg::ConstInt { negative: nb, magnitude: mb },
        ) => na == nb && ma == mb,
        (CheckedArg::Prim(a), CheckedArg::Prim(b)) => a == b,
        (CheckedArg::Tuple(pa), CheckedArg::Tuple(sa)) => {
            pa.len() == sa.len()
                && pa
                    .iter()
                    .zip(sa)
                    .all(|(p, s)| unify_impl_pattern(p, s, bindings, wildcard_seen, ctx))
        }
        (CheckedArg::Slice(pe), CheckedArg::Slice(se)) => {
            unify_impl_pattern(pe, se, bindings, wildcard_seen, ctx)
        }
        (CheckedArg::Array(pe, plen), CheckedArg::Array(se, slen)) => {
            if !unify_impl_pattern(pe, se, bindings, wildcard_seen, ctx) {
                return false;
            }
            match (plen, slen) {
                (ArrayLen::Const(m), ArrayLen::Const(n)) => m == n,
                (ArrayLen::Param(name), ArrayLen::Const(n)) => {
                    let val = CheckedArg::ConstInt { negative: false, magnitude: u128::from(*n) };
                    if let Some(prev) = bindings.get(name) {
                        prev == &val
                    } else {
                        bindings.insert(name.clone(), val);
                        true
                    }
                }
                (ArrayLen::Param(a), ArrayLen::Param(b)) => a == b,
                (ArrayLen::Const(_), ArrayLen::Param(_)) => false,
            }
        }
        (CheckedArg::Ref { mutable: pm, elem: pe }, CheckedArg::Ref { mutable: sm, elem: se })
        | (
            CheckedArg::RawPtr { mutable: pm, elem: pe },
            CheckedArg::RawPtr { mutable: sm, elem: se },
        ) => pm == sm && unify_impl_pattern(pe, se, bindings, wildcard_seen, ctx),
        (
            CheckedArg::FnPtr { is_unsafe: pu, abi: pa, inputs: pi, c_variadic: pv, output: po },
            CheckedArg::FnPtr { is_unsafe: su, abi: sa, inputs: si, c_variadic: sv, output: so },
        ) => {
            pu == su
                && pa == sa
                && pv == sv
                && pi.len() == si.len()
                && pi
                    .iter()
                    .zip(si)
                    .all(|(p, s)| unify_impl_pattern(p, s, bindings, wildcard_seen, ctx))
                && unify_impl_pattern(po, so, bindings, wildcard_seen, ctx)
        }
        (
            CheckedArg::Adt { leading_colons: pl, path: pp, args: pa },
            CheckedArg::Adt { leading_colons: sl, path: sp, args: sa },
        ) => {
            if !adt_paths_compatible(*pl, pp, *sl, sp, ctx) {
                return false;
            }
            let pa_nr = non_region_slice(pa);
            let sa_nr = non_region_slice(sa);
            if sa_nr.len() > pa_nr.len() {
                return false;
            }
            if sa_nr.len() < pa_nr.len() {
                *wildcard_seen = true;
            }
            sa_nr
                .iter()
                .zip(&pa_nr)
                .all(|(s, p)| unify_impl_pattern(p, s, bindings, wildcard_seen, ctx))
        }
        _ => false,
    }
}

fn match_impl_bindings(
    impl_req_args: &[&CheckedArg],
    bindings: &BTreeMap<String, CheckedArg>,
    wildcard_seen: bool,
    ctx: &MatchContext<'_>,
) -> bool {
    let mut mandatory = Vec::new();
    let mut optional = Vec::new();
    for (name, val) in bindings {
        let is_unchanged_unit_adt = matches!(
            val,
            CheckedArg::Adt { leading_colons: false, path, args }
                if path.len() == 1 && &path[0] == name && args.is_empty()
        );
        let is_stdlib_prelude_expansion = matches!(
            val,
            CheckedArg::Adt { path, args, .. }
                if path.len() >= 2
                    && is_stdlib_root(&path[0])
                    && path.last() == Some(name)
                    && args.is_empty()
        );
        if is_unchanged_unit_adt || is_stdlib_prelude_expansion {
            optional.push(val);
        } else {
            mandatory.push(val);
        }
    }
    if wildcard_seen {
        return mandatory
            .iter()
            .all(|val| impl_req_args.iter().any(|req| arg_compatible(req, val, ctx)));
    }
    let slots: Vec<&CheckedArg> = mandatory.iter().chain(&optional).copied().collect();
    let s = slots.len();
    let r = impl_req_args.len();
    if r < mandatory.len() || r > s {
        return false;
    }
    // Every `impl_req_args` entry must match a distinct slot, and every
    // mandatory slot (`0..mandatory.len()`) must be covered. Adding `s - r`
    // dummy left nodes connected only to optional slots (`mandatory.len()..s`)
    // reduces both constraints to a size-`s` perfect bipartite matching solved
    // in O(s^3) via Kuhn's augmenting-path algorithm (avoiding k! backtracking
    // on high-arity impls with repeated bound types).
    let mut adj: Vec<Vec<usize>> = Vec::with_capacity(s);
    for req in impl_req_args {
        let edges: Vec<usize> = (0..s).filter(|&j| arg_compatible(req, slots[j], ctx)).collect();
        if edges.is_empty() {
            return false;
        }
        adj.push(edges);
    }
    let optional_edges: Vec<usize> = (mandatory.len()..s).collect();
    for _ in r..s {
        adj.push(optional_edges.clone());
    }
    let mut match_right: Vec<Option<usize>> = vec![None; s];
    for u in 0..s {
        let mut visited = vec![false; s];
        if !kuhn_augment(u, &adj, &mut match_right, &mut visited) {
            return false;
        }
    }
    true
}

fn kuhn_augment(
    u: usize,
    adj: &[Vec<usize>],
    match_right: &mut [Option<usize>],
    visited: &mut [bool],
) -> bool {
    for &v in &adj[u] {
        if visited[v] {
            continue;
        }
        visited[v] = true;
        if match_right[v].is_none_or(|prev_u| kuhn_augment(prev_u, adj, match_right, visited)) {
            match_right[v] = Some(u);
            return true;
        }
    }
    false
}

fn parse_arg_str(s: &str, mode: ArgMode) -> Option<CheckedArg> {
    let mut p = ArgParser { src: s, pos: 0, mode };
    let out = p.parse_arg(0)?;
    p.skip_ws();
    p.rest().is_empty().then_some(out)
}

fn parse_ty_str(s: &str, mode: ArgMode) -> Option<CheckedArg> {
    let mut p = ArgParser { src: s, pos: 0, mode };
    let out = p.parse_ty(0)?;
    p.skip_ws();
    p.rest().is_empty().then_some(out)
}

fn parse_angle_args_str(s: &str, mode: ArgMode) -> Option<Vec<CheckedArg>> {
    let mut p = ArgParser { src: s, pos: 0, mode };
    let out = p.parse_angle_args(0)?;
    p.skip_ws();
    p.rest().is_empty().then_some(out)
}

struct ArgParser<'a> {
    src: &'a str,
    pos: usize,
    mode: ArgMode,
}

impl<'a> ArgParser<'a> {
    fn rest(&self) -> &'a str {
        &self.src[self.pos..]
    }

    fn skip_ws(&mut self) {
        while let Some(ch) = self.rest().chars().next() {
            if ch.is_whitespace() {
                self.pos += ch.len_utf8();
            } else {
                break;
            }
        }
    }

    fn eat(&mut self, prefix: &str) -> bool {
        self.skip_ws();
        if self.rest().starts_with(prefix) {
            self.pos += prefix.len();
            true
        } else {
            false
        }
    }

    fn peek_kw(&mut self, kw: &str) -> bool {
        self.skip_ws();
        let Some(after) = self.rest().strip_prefix(kw) else {
            return false;
        };
        !after.chars().next().is_some_and(|c| c.is_alphanumeric() || c == '_')
    }

    fn eat_kw(&mut self, kw: &str) -> bool {
        if self.peek_kw(kw) {
            self.pos += kw.len();
            true
        } else {
            false
        }
    }

    fn eat_ident(&mut self) -> Option<String> {
        self.skip_ws();
        let rest = self.rest();
        if let Some(after_raw) = rest.strip_prefix("r#") {
            let mut chars = after_raw.char_indices();
            let (_, first) = chars.next()?;
            if !(first.is_alphabetic() || first == '_') {
                return None;
            }
            let mut end = first.len_utf8();
            for (idx, ch) in chars {
                if ch.is_alphanumeric() || ch == '_' {
                    end = idx + ch.len_utf8();
                } else {
                    break;
                }
            }
            self.pos += 2 + end;
            return Some(after_raw[..end].to_owned());
        }
        let mut chars = rest.char_indices();
        let (_, first) = chars.next()?;
        if !(first.is_alphabetic() || first == '_') {
            return None;
        }
        let mut end = first.len_utf8();
        for (idx, ch) in chars {
            if ch.is_alphanumeric() || ch == '_' {
                end = idx + ch.len_utf8();
            } else {
                break;
            }
        }
        self.pos += end;
        Some(rest[..end].to_owned())
    }

    fn eat_region(&mut self) -> Option<()> {
        self.skip_ws();
        let rest = self.rest();
        if !rest.starts_with('\'') || parse_char_lit_at(self.src, self.pos).is_some() {
            return None;
        }
        match self.mode {
            ArgMode::Request => {
                for kw in ["'static", "'_"] {
                    if let Some(after) = rest.strip_prefix(kw) {
                        if !after.chars().next().is_some_and(|c| c.is_alphanumeric() || c == '_') {
                            self.pos += kw.len();
                            return Some(());
                        }
                    }
                }
                None
            }
            ArgMode::Compiler => {
                let after_quote = &rest[1..];
                let mut chars = after_quote.char_indices();
                let (_, first) = chars.next()?;
                if !(first.is_alphabetic() || first == '_') {
                    return None;
                }
                let mut end = first.len_utf8();
                for (idx, ch) in chars {
                    if ch.is_alphanumeric() || ch == '_' {
                        end = idx + ch.len_utf8();
                    } else {
                        break;
                    }
                }
                self.pos += 1 + end;
                Some(())
            }
        }
    }

    fn parse_angle_args(&mut self, depth: usize) -> Option<Vec<CheckedArg>> {
        if depth > 32 || !self.eat("<") {
            return None;
        }
        let mut args = Vec::new();
        self.skip_ws();
        if self.eat(">") {
            return Some(args);
        }
        loop {
            args.push(self.parse_arg(depth + 1)?);
            self.skip_ws();
            if self.eat(",") {
                self.skip_ws();
                if self.eat(">") {
                    break;
                }
                continue;
            }
            if self.eat(">") {
                break;
            }
            return None;
        }
        Some(args)
    }

    fn parse_arg(&mut self, depth: usize) -> Option<CheckedArg> {
        if depth > 32 {
            return None;
        }
        self.skip_ws();
        if self.eat_region().is_some() {
            return Some(CheckedArg::Region);
        }
        if let Some((ch, next)) = parse_char_lit_at(self.src, self.pos) {
            self.pos = next;
            return Some(CheckedArg::ConstChar(ch));
        }
        if self.rest().starts_with('-')
            || self.rest().chars().next().is_some_and(|c| c.is_ascii_digit())
        {
            let negative = self.eat("-");
            let mag = self.parse_uint_lit()?;
            return Some(CheckedArg::ConstInt { negative: negative && mag != 0, magnitude: mag });
        }
        if self.mode == ArgMode::Compiler && self.rest().starts_with('{') {
            return self.eat_compiler_only_expr();
        }
        let saved = self.pos;
        if let Some(id) = self.eat_ident() {
            self.skip_ws();
            if !self.rest().starts_with("::") && !self.rest().starts_with('<') {
                match id.as_str() {
                    "true" => return Some(CheckedArg::ConstBool(true)),
                    "false" => return Some(CheckedArg::ConstBool(false)),
                    _ => {}
                }
            }
            self.pos = saved;
        }
        self.parse_ty(depth + 1)
    }

    fn parse_uint_lit(&mut self) -> Option<u128> {
        self.skip_ws();
        let rest = self.rest();
        let (radix, digit_start) = if rest.starts_with("0x") || rest.starts_with("0X") {
            (16u32, 2)
        } else if rest.starts_with("0b") || rest.starts_with("0B") {
            (2u32, 2)
        } else if rest.starts_with("0o") || rest.starts_with("0O") {
            (8u32, 2)
        } else {
            (10u32, 0)
        };
        let mut idx = digit_start;
        let mut digits = String::new();
        for (off, ch) in rest[digit_start..].char_indices() {
            if ch == '_' {
                idx = digit_start + off + 1;
            } else if ch.is_digit(radix) {
                digits.push(ch);
                idx = digit_start + off + ch.len_utf8();
            } else {
                break;
            }
        }
        if digits.is_empty() {
            return None;
        }
        let magnitude = u128::from_str_radix(&digits, radix).ok()?;
        self.pos += idx;
        if self.rest().chars().next().is_some_and(|c| c.is_alphanumeric() || c == '_') {
            let suffix = self.eat_ident()?;
            if !matches!(
                suffix.as_str(),
                "u8" | "u16"
                    | "u32"
                    | "u64"
                    | "u128"
                    | "usize"
                    | "i8"
                    | "i16"
                    | "i32"
                    | "i64"
                    | "i128"
                    | "isize"
            ) {
                return None;
            }
        }
        Some(magnitude)
    }

    fn parse_ty(&mut self, depth: usize) -> Option<CheckedArg> {
        if depth > 32 {
            return None;
        }
        self.skip_ws();
        if self.eat("!") {
            return Some(CheckedArg::Never);
        }
        if self.eat("(") {
            self.skip_ws();
            if self.eat(")") {
                return Some(CheckedArg::Unit);
            }
            let first = self.parse_ty(depth + 1)?;
            self.skip_ws();
            if self.eat(")") {
                return Some(first);
            }
            if !self.eat(",") {
                return None;
            }
            let mut elems = vec![first];
            loop {
                self.skip_ws();
                if self.eat(")") {
                    break;
                }
                elems.push(self.parse_ty(depth + 1)?);
                self.skip_ws();
                if self.eat(")") {
                    break;
                }
                if !self.eat(",") {
                    return None;
                }
            }
            return Some(CheckedArg::Tuple(elems));
        }
        if self.eat("[") {
            let elem = self.parse_ty(depth + 1)?;
            self.skip_ws();
            if self.eat(";") {
                self.skip_ws();
                let len = if self.rest().chars().next().is_some_and(|c| c.is_ascii_digit()) {
                    let saved = self.pos;
                    let n = u64::try_from(self.parse_uint_lit()?).ok()?;
                    let lit_raw = &self.src[saved..self.pos];
                    if let Some(suf) = [
                        "u128", "i128", "isize", "u64", "i64", "u32", "i32", "u16", "i16", "u8",
                        "i8",
                    ]
                    .into_iter()
                    .find(|suf| lit_raw.ends_with(suf))
                    {
                        let _ = suf;
                        if self.mode == ArgMode::Request {
                            return None;
                        }
                    }
                    ArrayLen::Const(n)
                } else if self.mode == ArgMode::Compiler {
                    let saved = self.pos;
                    let param_opt = self.eat_ident().filter(|_| {
                        self.skip_ws();
                        self.rest().starts_with(']')
                    });
                    if let Some(param) = param_opt {
                        ArrayLen::Param(param)
                    } else {
                        self.pos = saved;
                        let _ = self.eat_compiler_only_expr()?;
                        if !self.eat("]") {
                            return None;
                        }
                        return Some(CheckedArg::CompilerOnly("[array; expr]".into()));
                    }
                } else {
                    return None;
                };
                if !self.eat("]") {
                    return None;
                }
                return Some(CheckedArg::Array(Box::new(elem), len));
            }
            if !self.eat("]") {
                return None;
            }
            return Some(CheckedArg::Slice(Box::new(elem)));
        }
        if self.eat("&") {
            let _ = self.eat_region();
            let mutable = self.eat_kw("mut");
            let elem = self.parse_ty(depth + 1)?;
            return Some(CheckedArg::Ref { mutable, elem: Box::new(elem) });
        }
        if self.eat("*") {
            let mutable = if self.eat_kw("const") {
                false
            } else if self.eat_kw("mut") {
                true
            } else {
                return None;
            };
            let elem = self.parse_ty(depth + 1)?;
            return Some(CheckedArg::RawPtr { mutable, elem: Box::new(elem) });
        }
        if let Some(fn_ptr) = self.try_parse_fn_ptr(depth + 1) {
            return Some(fn_ptr);
        }
        if self.mode == ArgMode::Compiler
            && (self.rest().starts_with('<')
                || self.peek_kw("dyn")
                || self.peek_kw("impl")
                || self.rest().starts_with('{'))
        {
            return self.eat_compiler_only_expr();
        }
        let leading_colons = self.eat("::");
        let first = self.eat_ident()?;
        self.skip_ws();
        if !leading_colons && !self.rest().starts_with("::") && !self.rest().starts_with('<') {
            let prim = match first.as_str() {
                "bool" => Some("bool"),
                "char" => Some("char"),
                "str" => Some("str"),
                "u8" => Some("u8"),
                "u16" => Some("u16"),
                "u32" => Some("u32"),
                "u64" => Some("u64"),
                "u128" => Some("u128"),
                "usize" => Some("usize"),
                "i8" => Some("i8"),
                "i16" => Some("i16"),
                "i32" => Some("i32"),
                "i64" => Some("i64"),
                "i128" => Some("i128"),
                "isize" => Some("isize"),
                "f16" => Some("f16"),
                "f32" => Some("f32"),
                "f64" => Some("f64"),
                "f128" => Some("f128"),
                _ => None,
            };
            if let Some(kw) = prim {
                return Some(CheckedArg::Prim(kw));
            }
        }
        let mut path = vec![first];
        while self.eat("::") {
            self.skip_ws();
            if self.mode == ArgMode::Compiler && self.rest().starts_with('<') {
                break;
            }
            path.push(self.eat_ident()?);
        }
        self.skip_ws();
        let args = if self.rest().starts_with('<') {
            self.parse_angle_args(depth + 1)?
        } else {
            Vec::new()
        };
        if args.is_empty() {
            if let Some(prim) = stdlib_nonzero_alias_prim(leading_colons, &path) {
                return Some(CheckedArg::Adt {
                    leading_colons: false,
                    path: vec!["core".into(), "num".into(), "NonZero".into()],
                    args: vec![CheckedArg::Prim(prim)],
                });
            }
        }
        Some(CheckedArg::Adt { leading_colons, path, args })
    }

    fn try_parse_fn_ptr(&mut self, depth: usize) -> Option<CheckedArg> {
        let saved = self.pos;
        let saved_mode = self.mode;
        let has_hrtbs = if self.eat_kw("for") {
            self.skip_ws();
            let Some(end) = skip_angle_group(self.src, self.pos) else {
                self.pos = saved;
                return None;
            };
            self.pos = end;
            true
        } else {
            false
        };
        let is_unsafe = self.eat_kw("unsafe");
        let abi = if self.eat_kw("extern") {
            self.skip_ws();
            if self.rest().starts_with('"') {
                let Some(parsed_abi) = self.eat_abi_str() else {
                    self.pos = saved;
                    return None;
                };
                parsed_abi
            } else {
                "C".to_owned()
            }
        } else {
            "Rust".to_owned()
        };
        if !self.eat_kw("fn") || !self.eat("(") {
            self.pos = saved;
            return None;
        }
        if has_hrtbs {
            self.mode = ArgMode::Compiler;
        }
        let parsed = (|| {
            let mut inputs = Vec::new();
            let mut c_variadic = false;
            self.skip_ws();
            if !self.eat(")") {
                loop {
                    if abi != "Rust" && self.eat("...") {
                        c_variadic = true;
                        if !self.eat(")") {
                            return None;
                        }
                        break;
                    }
                    inputs.push(self.parse_ty(depth + 1)?);
                    self.skip_ws();
                    if self.eat(",") {
                        self.skip_ws();
                        if self.eat(")") {
                            break;
                        }
                        continue;
                    }
                    if self.eat(")") {
                        break;
                    }
                    return None;
                }
            }
            let output = if self.eat("->") { self.parse_ty(depth + 1)? } else { CheckedArg::Unit };
            Some(CheckedArg::FnPtr { is_unsafe, abi, inputs, c_variadic, output: Box::new(output) })
        })();
        self.mode = saved_mode;
        if parsed.is_none() {
            self.pos = saved;
        }
        parsed
    }

    fn eat_abi_str(&mut self) -> Option<String> {
        let rest = self.rest();
        if !rest.starts_with('"') {
            return None;
        }
        let mut chars = rest[1..].char_indices();
        let mut out = String::new();
        let mut end_off = None;
        while let Some((off, ch)) = chars.next() {
            if ch == '"' {
                end_off = Some(1 + off + 1);
                break;
            }
            if ch == '\\' {
                let (_, esc) = chars.next()?;
                match esc {
                    '\\' => out.push('\\'),
                    '"' => out.push('"'),
                    'x' => {
                        let (_, h1) = chars.next()?;
                        let (_, h2) = chars.next()?;
                        let byte = u8::from_str_radix(&format!("{h1}{h2}"), 16).ok()?;
                        if byte > 0x7f {
                            return None;
                        }
                        out.push(char::from(byte));
                    }
                    'u' => {
                        let (_, open) = chars.next()?;
                        if open != '{' {
                            return None;
                        }
                        let mut hex = String::new();
                        let mut closed = false;
                        for (_, c) in chars.by_ref() {
                            if c == '}' {
                                closed = true;
                                break;
                            }
                            if hex.len() >= 6 || !c.is_ascii_hexdigit() {
                                return None;
                            }
                            hex.push(c);
                        }
                        if !closed || hex.is_empty() {
                            return None;
                        }
                        let code = u32::from_str_radix(&hex, 16).ok()?;
                        out.push(char::from_u32(code)?);
                    }
                    _ => return None,
                }
            } else {
                out.push(ch);
            }
        }
        let consumed = end_off?;
        if out.is_empty() || !out.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-') {
            return None;
        }
        self.pos += consumed;
        Some(out)
    }

    fn eat_compiler_only_expr(&mut self) -> Option<CheckedArg> {
        let start = self.pos;
        let mut angle = 0usize;
        let mut paren = 0usize;
        let mut bracket = 0usize;
        let mut brace = 0usize;
        while !self.rest().is_empty() {
            if let Some((_, next)) = parse_char_lit_at(self.src, self.pos) {
                self.pos = next;
                continue;
            }
            if self.rest().starts_with("->") {
                self.pos += 2;
                continue;
            }
            let ch = self.rest().chars().next()?;
            match ch {
                '<' => angle += 1,
                '>' => {
                    if angle == 0 && paren == 0 && bracket == 0 && brace == 0 {
                        break;
                    }
                    angle = angle.checked_sub(1)?;
                }
                '(' => paren += 1,
                ')' => {
                    if angle == 0 && paren == 0 && bracket == 0 && brace == 0 {
                        break;
                    }
                    paren = paren.checked_sub(1)?;
                }
                '[' => bracket += 1,
                ']' => {
                    if angle == 0 && paren == 0 && bracket == 0 && brace == 0 {
                        break;
                    }
                    bracket = bracket.checked_sub(1)?;
                }
                '{' => brace += 1,
                '}' => {
                    brace = brace.checked_sub(1)?;
                }
                ',' if angle == 0 && paren == 0 && bracket == 0 && brace == 0 => break,
                _ => {}
            }
            self.pos += ch.len_utf8();
        }
        if angle != 0 || paren != 0 || bracket != 0 || brace != 0 {
            return None;
        }
        let raw = self.src[start..self.pos].trim();
        (!raw.is_empty()).then(|| CheckedArg::CompilerOnly(raw.to_owned()))
    }
}

fn stdlib_nonzero_alias_prim(leading_colons: bool, path: &[String]) -> Option<&'static str> {
    let leaf = match path {
        [root, m, leaf] if matches!(root.as_str(), "core" | "std") && m == "num" => leaf.as_str(),
        [leaf] if !leading_colons => leaf.as_str(),
        _ => return None,
    };
    Some(match leaf {
        "NonZeroU8" => "u8",
        "NonZeroU16" => "u16",
        "NonZeroU32" => "u32",
        "NonZeroU64" => "u64",
        "NonZeroU128" => "u128",
        "NonZeroUsize" => "usize",
        "NonZeroI8" => "i8",
        "NonZeroI16" => "i16",
        "NonZeroI32" => "i32",
        "NonZeroI64" => "i64",
        "NonZeroI128" => "i128",
        "NonZeroIsize" => "isize",
        _ => return None,
    })
}
