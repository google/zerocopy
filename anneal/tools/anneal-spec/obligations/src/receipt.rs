// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Parsing of the Receipt Schema v3 fields that the ledger uses.

use super::*;

mod discharge;
mod selection;

/// One `/selected` entry recorded on a verified receipt, preserving both the
/// ledger item path (`census_path` for monomorphic census items, or
/// `selected_path` for monomorphized generic instances) and the raw
/// `(census_path, selected_path)` pair so request `scope.instantiations`
/// contracts bind across alternative spellings and trait dispatch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SelectedItem {
    pub(crate) item_path: String,
    pub(crate) census_path: String,
    pub(crate) selected_path: String,
}

/// The parts of a Receipt Schema v3 document that the ledger uses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Receipt {
    /// The receipt's `status`.
    pub status: String,
    /// `configuration.crate_name`, which failure receipts do not record.
    pub crate_name: Option<String>,
    /// `request_sha256`, when recorded on a verified receipt.
    pub request_sha256: Option<String>,
    /// `specification_manifest_sha256`, when recorded on a verified receipt.
    pub specification_manifest_sha256: Option<String>,
    /// Census paths of the crate's functions with bodies.
    pub functions: BTreeSet<String>,
    /// The paths the receipt selects: members of [`Receipt::functions`], and
    /// the instance paths of bodies instantiated from `scope.instantiations`.
    pub selected: BTreeSet<String>,
    /// For each member of [`Receipt::selected`] selected through type- or
    /// const-parameterized `scope.instantiations`, the receipt's own
    /// `scope.instantiations` entries (path and generic arguments) that could
    /// have produced it.
    pub instances: BTreeMap<String, BTreeSet<(String, Vec<String>)>>,
    pub(crate) crate_scope: bool,
    pub(crate) selected_items: Vec<SelectedItem>,
    pub(crate) ty_aliases: BTreeSet<String>,
    pub(crate) concrete_types: BTreeSet<String>,
    /// What the receipt establishes for [`Receipt::selected`], or `None` for a
    /// failure receipt.
    pub discharge: Option<Discharge>,
}

impl Receipt {
    /// Reads a receipt, rejecting documents whose fields disagree in ways that
    /// would make the ledger overstate the evidence.
    pub fn from_json(value: &Value) -> Result<Receipt, String> {
        Receipt::parse(value).map_err(|e| escape_controls(&e))
    }

    fn parse(value: &Value) -> Result<Receipt, String> {
        let root = value.as_object().ok_or("receipt root must be a JSON object")?;
        match root.get("schema_version").and_then(Value::as_u64) {
            Some(3) => {}
            _ => return Err("receipt schema_version must be 3".into()),
        }
        let status = str_field(root, "status", "")?.to_owned();
        let taints = str_array(root, "taint_reasons", "")?;
        // Failure statuses have no `tainted_` form: a failed run records its
        // relaxations in `taint_reasons` alone.
        if FAILURE_STATUSES.contains(&status.as_str()) {
            return Ok(Receipt {
                status,
                crate_name: None,
                request_sha256: None,
                specification_manifest_sha256: None,
                functions: BTreeSet::new(),
                selected: BTreeSet::new(),
                instances: BTreeMap::new(),
                crate_scope: false,
                selected_items: Vec::new(),
                ty_aliases: BTreeSet::new(),
                concrete_types: BTreeSet::new(),
                discharge: None,
            });
        }
        if !SUCCESS_STATUSES.contains(&status.as_str()) {
            return Err(format!("unrecognized receipt status `{status}`"));
        }
        if status.starts_with("tainted_") == taints.is_empty() {
            return Err(format!(
                "receipt status `{status}` disagrees with taint_reasons {taints:?}"
            ));
        }

        let request_sha256 = opt_sha256_field(root, "request_sha256", "")?;
        let specification_manifest_sha256 =
            opt_sha256_field(root, "specification_manifest_sha256", "")?;
        let crate_name =
            str_field(obj_field(root, "configuration", "")?, "crate_name", "/configuration")?;
        let scope = obj_field(root, "scope", "")?;
        let scope_kind = str_field(scope, "kind", "/scope")?;
        let crate_scope = match scope_kind {
            "crate" => true,
            "selected_unit" => false,
            other => return Err(format!("unrecognized receipt scope kind `{other}`")),
        };
        if status.ends_with("crate_verified") != crate_scope {
            return Err(format!(
                "receipt status `{status}` disagrees with scope kind `{scope_kind}`"
            ));
        }
        let (declared_roots, instantiations) = if crate_scope {
            if scope.contains_key("roots") {
                return Err("/scope/roots is not allowed on a crate receipt".into());
            }
            if scope.contains_key("instantiations") {
                return Err("/scope/instantiations is not allowed on a crate receipt".into());
            }
            (BTreeSet::new(), Vec::new())
        } else {
            let roots: BTreeSet<String> =
                str_array(scope, "roots", "/scope")?.into_iter().collect();
            if roots.iter().any(String::is_empty) {
                return Err("/scope/roots entries must be non-empty".into());
            }
            let insts = parse_receipt_instantiations(scope)?;
            if roots.is_empty() && insts.is_empty() {
                return Err("/scope needs at least one root or instantiation".into());
            }
            (roots, insts)
        };

        let census = selection::scan_census(root, crate_scope, &declared_roots)?;
        let selection =
            selection::bind_selected(root, crate_name, crate_scope, &instantiations, &census)?;
        let discharge = discharge::parse_discharge(root, scope_kind, crate_scope, &taints)?;

        Ok(Receipt {
            status,
            crate_name: Some(crate_name.to_owned()),
            request_sha256,
            specification_manifest_sha256,
            functions: census.functions,
            selected: selection.selected,
            instances: selection.instances,
            crate_scope,
            selected_items: selection.selected_items,
            ty_aliases: census.ty_aliases,
            concrete_types: census.concrete_types,
            discharge: Some(discharge),
        })
    }
}
