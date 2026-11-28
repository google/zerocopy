// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The manifest schema, its loading and validation, and fixture path
//! confinement.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Component, Path, PathBuf},
};

use serde::Deserialize;

use super::{
    LitmusCase, LoadedCorpus,
    value::{RawValueSpec, record_enum_bijection, validate_ident},
};
use crate::verdict::{Expectation, ExpectedMiriOutcome, MirValue};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawManifest {
    schema_version: u32,
    mir_dialect: String,
    #[serde(default)]
    case: Vec<RawCase>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawCase {
    id: String,
    source: String,
    function: String,
    category: String,
    expected: Expectation,
    miri_ub_contains: Option<String>,
    expected_miri: Option<ExpectedMiriOutcome>,
    #[serde(default)]
    args: Vec<RawValueSpec>,
    expected_return: Option<RawValueSpec>,
    #[serde(default = "default_fuel")]
    fuel: usize,
}

const fn default_fuel() -> usize {
    500
}

fn validate_slug(label: &str, raw: &str) -> Result<(), String> {
    let ok = !raw.is_empty() && raw.bytes().all(|b| matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'_'));
    if !ok {
        return Err(format!("{label} {raw:?} must match `[a-z0-9_]+`"));
    }
    Ok(())
}

fn validate_category(raw: &str) -> Result<(), String> {
    validate_slug("corpus category", raw)
}

fn validate_case_id(raw: &str) -> Result<(), String> {
    validate_slug("corpus case id", raw)
}

/// Load and validate a differential corpus manifest from disk.
pub fn load_manifest(manifest_path: &Path) -> Result<LoadedCorpus, String> {
    let manifest_canon = fs::canonicalize(manifest_path)
        .map_err(|e| format!("cannot resolve manifest {}: {e}", manifest_path.display()))?;
    if fs::symlink_metadata(manifest_path)
        .map_err(|e| format!("stat manifest {}: {e}", manifest_path.display()))?
        .file_type()
        .is_symlink()
    {
        return Err(format!("manifest path must not be a symlink: {}", manifest_path.display()));
    }
    let root_dir = manifest_canon
        .parent()
        .ok_or_else(|| format!("manifest has no parent directory: {}", manifest_canon.display()))?
        .to_path_buf();
    let content = fs::read_to_string(&manifest_canon)
        .map_err(|e| format!("read manifest {}: {e}", manifest_canon.display()))?;
    parse_manifest_str(&content, &manifest_canon, &root_dir)
}

/// Parse manifest TOML against a known `root_dir`, confining every fixture path
/// strictly inside `root_dir` with zero symlinks or parent escapes.
pub fn parse_manifest_str(
    toml_text: &str,
    manifest_path: &Path,
    root_dir: &Path,
) -> Result<LoadedCorpus, String> {
    let raw: RawManifest = toml::from_str(toml_text)
        .map_err(|e| format!("parse TOML manifest {}: {e}", manifest_path.display()))?;
    if raw.schema_version != 1 {
        return Err(format!(
            "unsupported manifest schema_version {} (expected 1)",
            raw.schema_version
        ));
    }
    if raw.mir_dialect != "profile_v1" {
        return Err(format!(
            "unsupported mir_dialect {:?} (expected \"profile_v1\")",
            raw.mir_dialect
        ));
    }
    if raw.case.is_empty() {
        return Err("corpus manifest must declare at least one [[case]]".to_owned());
    }

    let root_canon = fs::canonicalize(root_dir)
        .map_err(|e| format!("canonicalize corpus root {}: {e}", root_dir.display()))?;
    let mut seen_ids = BTreeSet::new();
    let mut enum_variant_to_idx: BTreeMap<String, BTreeMap<String, usize>> = BTreeMap::new();
    let mut enum_idx_to_variant: BTreeMap<String, BTreeMap<usize, String>> = BTreeMap::new();
    let mut cases = Vec::with_capacity(raw.case.len());

    for item in raw.case {
        validate_case_id(&item.id)?;
        if !seen_ids.insert(item.id.clone()) {
            return Err(format!("duplicate corpus case id {:?}", item.id));
        }
        if item.fuel == 0 {
            return Err(format!("case {:?}: fuel must be > 0", item.id));
        }
        validate_ident(&item.function, "function")
            .map_err(|e| format!("case {:?}: {e}", item.id))?;
        validate_category(&item.category).map_err(|e| format!("case {:?}: {e}", item.id))?;
        let (source_rel, source_abs) = confine_relative_source(&root_canon, &item.source)
            .map_err(|e| format!("case {:?}: {e}", item.id))?;

        let args = item
            .args
            .into_iter()
            .map(RawValueSpec::into_mir_value)
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| format!("case {:?} args: {e}", item.id))?;

        let expected_return = item
            .expected_return
            .map(RawValueSpec::into_mir_value)
            .transpose()
            .map_err(|e| format!("case {:?} expected_return: {e}", item.id))?;

        for val in args.iter().chain(expected_return.iter()) {
            record_enum_bijection(&mut enum_variant_to_idx, &mut enum_idx_to_variant, val)
                .map_err(|e| format!("case {:?}: {e}", item.id))?;
        }

        let miri_ub_contains = match item.miri_ub_contains {
            Some(s) => {
                if s.trim().is_empty() || s.contains('\0') {
                    return Err(format!(
                        "case {:?}: miri_ub_contains must be non-empty without NUL",
                        item.id
                    ));
                }
                Some(s)
            }
            None => None,
        };

        match item.expected {
            Expectation::Pass => {
                let Some(exp) = &expected_return else {
                    return Err(format!(
                        "case {:?}: expected = \"pass\" requires `expected_return`",
                        item.id
                    ));
                };
                if matches!(exp, MirValue::Enum { .. }) {
                    return Err(format!(
                        "case {:?}: enum `expected_return` is not supported in Stage 1",
                        item.id
                    ));
                }
                if miri_ub_contains.is_some() {
                    return Err(format!(
                        "case {:?}: non-UB case must not set `miri_ub_contains`",
                        item.id
                    ));
                }
                if item.expected_miri.is_some() {
                    return Err(format!(
                        "case {:?}: `expected_miri` is only supported on `unsupported_control` cases",
                        item.id
                    ));
                }
            }
            Expectation::Ub => {
                if expected_return.is_some() {
                    return Err(format!(
                        "case {:?}: expected = \"ub\" forbids `expected_return`",
                        item.id
                    ));
                }
                if miri_ub_contains.is_none() {
                    return Err(format!(
                        "case {:?}: expected = \"ub\" requires `miri_ub_contains`",
                        item.id
                    ));
                }
                if item.expected_miri.is_some() {
                    return Err(format!(
                        "case {:?}: `expected_miri` is only supported on `unsupported_control` cases",
                        item.id
                    ));
                }
            }
            Expectation::UnsupportedControl => {
                if expected_return.is_some() {
                    return Err(format!(
                        "case {:?}: {:?} forbids `expected_return`",
                        item.id, item.expected
                    ));
                }
                if miri_ub_contains.is_some() {
                    return Err(format!(
                        "case {:?}: {:?} forbids `miri_ub_contains`",
                        item.id, item.expected
                    ));
                }
                if item.expected_miri.is_none() {
                    return Err(format!(
                        "case {:?}: unsupported_control requires expected_miri",
                        item.id
                    ));
                }
            }
        }

        cases.push(LitmusCase {
            id: item.id,
            source_rel,
            source_abs,
            function: item.function,
            category: item.category,
            expected: item.expected,
            miri_ub_contains,
            expected_miri: item.expected_miri,
            args,
            expected_return,
            fuel: item.fuel,
        });
    }

    Ok(LoadedCorpus {
        manifest_path: manifest_path.to_path_buf(),
        root_dir: root_canon,
        mir_dialect: raw.mir_dialect,
        cases,
    })
}

fn confine_relative_source(root_canon: &Path, raw: &str) -> Result<(PathBuf, PathBuf), String> {
    let rel = Path::new(raw);
    if raw.is_empty() || rel.is_absolute() {
        return Err(format!("source must be non-empty relative path, got {raw:?}"));
    }
    let mut cur = root_canon.to_path_buf();
    for comp in rel.components() {
        match comp {
            Component::Normal(seg) => {
                cur.push(seg);
                let meta = fs::symlink_metadata(&cur)
                    .map_err(|e| format!("source component {}: {e}", cur.display()))?;
                if meta.file_type().is_symlink() {
                    return Err(format!(
                        "symlink forbidden in corpus source path: {}",
                        cur.display()
                    ));
                }
            }
            Component::ParentDir
            | Component::CurDir
            | Component::RootDir
            | Component::Prefix(_) => {
                return Err(format!("disallowed path component in corpus source {raw:?}"));
            }
        }
    }
    let abs = fs::canonicalize(&cur)
        .map_err(|e| format!("canonicalize source {}: {e}", cur.display()))?;
    if !abs.starts_with(root_canon) || !abs.is_file() {
        return Err(format!(
            "corpus source {} escapes root or is not a regular file",
            abs.display()
        ));
    }
    Ok((rel.to_path_buf(), abs))
}
