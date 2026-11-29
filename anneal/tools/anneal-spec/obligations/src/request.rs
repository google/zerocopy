// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Parsing of the `request.json` fields that the ledger uses.

use super::*;

/// Which obligations a `cargo anneal verify` `request.json` covers
/// (`scope.kind`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum ScopeKind {
    /// `"selected_unit"`: covers [`Request::roots`] and
    /// [`Request::instantiated`].
    #[default]
    SelectedUnit,
    /// `"crate"`: covers every function in the crate.
    Crate,
}

/// The parts of a `cargo anneal verify` `request.json` that the ledger uses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    /// `compilation.crate_name`, when present.
    pub crate_name: Option<String>,
    /// `scope.kind` (`"selected_unit"` or `"crate"`).
    pub scope_kind: ScopeKind,
    /// Canonical `request_sha256` matching `cargo anneal verify`, when the
    /// request includes complete compilation and proof sections.
    pub request_sha256: Option<String>,
    /// The concrete functions a selected-unit request states a specification
    /// for: its `scope.roots`, then the paths of its zero-argument and
    /// lifetime-only `scope.instantiations` entries, which name monomorphic
    /// functions that capture normalizes to their census paths. Empty for a
    /// crate request, which contracts every function in the crate instead.
    pub roots: Vec<String>,
    /// The `scope.instantiations` entries with type or const generic
    /// arguments, as path and arguments. The request states a specification
    /// for each listed instance only, so a receipt proves the instances as
    /// separate items named by their instance paths, and the generic function
    /// itself stays `deferred`.
    pub instantiated: Vec<(String, Vec<String>)>,
}

impl Request {
    /// Reads a request.
    pub fn from_json(value: &Value) -> Result<Request, String> {
        Request::parse(value).map_err(|e| escape_controls(&e))
    }

    fn parse(value: &Value) -> Result<Request, String> {
        let root = value.as_object().ok_or("request root must be a JSON object")?;
        match root.get("schema_version").and_then(Value::as_u64) {
            Some(1) => {}
            _ => return Err("request schema_version must be 1".into()),
        }
        let crate_name = match obj_field(root, "compilation", "")?.get("crate_name") {
            None => None,
            Some(Value::String(name)) => Some(name.clone()),
            Some(_) => return Err("/compilation/crate_name must be a string".into()),
        };
        let scope = obj_field(root, "scope", "")?;
        let (scope_kind, roots, instantiated) = match str_field(scope, "kind", "/scope")? {
            "crate" if scope.contains_key("roots") => {
                return Err("/scope/roots is not allowed on a crate request".into());
            }
            "crate" if scope.contains_key("instantiations") => {
                return Err("/scope/instantiations is not allowed on a crate request".into());
            }
            "crate" => (ScopeKind::Crate, Vec::new(), Vec::new()),
            "selected_unit" => {
                let mut roots = str_array(scope, "roots", "/scope")?;
                let mut instantiated = Vec::new();
                let mut any_instantiation = false;
                if let Some(insts) = scope.get("instantiations") {
                    let insts = insts.as_array().ok_or("/scope/instantiations must be an array")?;
                    for (i, inst) in insts.iter().enumerate() {
                        let ptr = format!("/scope/instantiations/{i}");
                        let inst =
                            inst.as_object().ok_or_else(|| format!("{ptr} must be an object"))?;
                        let args = str_array(inst, "args", &ptr)?;
                        let path = str_field(inst, "path", &ptr)?.to_owned();
                        any_instantiation = true;
                        if args.is_empty() || is_region_only_args(&args) {
                            if !roots.contains(&path) {
                                roots.push(path);
                            }
                        } else {
                            instantiated.push((path, args));
                        }
                    }
                }
                if roots.is_empty() && !any_instantiation {
                    return Err("/scope needs at least one root or instantiation".into());
                }
                (ScopeKind::SelectedUnit, roots, instantiated)
            }
            other => return Err(format!("unrecognized request scope kind `{other}`")),
        };
        let request_sha256 = canonical_request_sha256(root)?;
        Ok(Request { crate_name, scope_kind, request_sha256, roots, instantiated })
    }
}
