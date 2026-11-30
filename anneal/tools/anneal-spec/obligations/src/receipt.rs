// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Parsing of the Receipt Schema v3 fields that the ledger uses.

use super::*;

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

        // Census functions with bodies, by `def_id`, with their `selected`
        // flags. Other census kinds are neither tracked nor listed in
        // `selected`, although whole-crate capture flags them as selected.
        let mut functions = BTreeSet::new();
        let mut duplicates = BTreeSet::new();
        let mut by_def: BTreeMap<u64, (&str, &str, bool)> = BTreeMap::new();
        let mut ty_aliases = BTreeSet::new();
        let mut concrete_types = BTreeSet::new();
        let mut generic_param_owners = BTreeSet::new();
        for (i, entry) in array_field(root, "census", "")?.iter().enumerate() {
            let ptr = format!("/census/{i}");
            let entry = entry.as_object().ok_or_else(|| format!("{ptr} must be an object"))?;
            let path = str_field(entry, "path", &ptr)?;
            let kind = str_field(entry, "kind", &ptr)?;
            let has_body = bool_field(entry, "has_body", &ptr)?;
            let census_selected = bool_field(entry, "selected", &ptr)?;
            if kind == "TyAlias" {
                ty_aliases.insert(path.to_owned());
            } else if matches!(kind, "Struct" | "Enum" | "Union") {
                concrete_types.insert(path.to_owned());
            } else if kind == "TyParam" || kind.starts_with("ConstParam") {
                if let Some((owner, _)) = split_callable_owner(path) {
                    generic_param_owners.insert(owner.to_owned());
                }
            }
            if !(has_body && FUNCTION_KINDS.contains(&kind)) {
                continue;
            }
            if crate_scope && !census_selected {
                return Err(format!("crate receipt census leaves function `{path}` unselected"));
            }
            let def_id = u64_field(entry, "def_id", &ptr)?;
            if by_def.insert(def_id, (path, kind, census_selected)).is_some() {
                return Err(format!("receipt census lists def_id {def_id} twice"));
            }
            if !functions.insert(path.to_owned()) {
                duplicates.insert(path.to_owned());
            }
        }
        let census_roots: BTreeSet<&str> = by_def
            .values()
            .filter(|(_, _, selected)| *selected)
            .map(|(path, _, _)| *path)
            .collect();
        if !crate_scope {
            let expected_roots: BTreeSet<&str> =
                declared_roots.iter().map(String::as_str).collect();
            if census_roots != expected_roots {
                return Err(
                    "receipt `/scope/roots` disagrees with the census `selected` flags".into()
                );
            }
        }

        // Capture lists each selected root under its census path, and each
        // body instantiated from `scope.instantiations` under
        // `extract::instance_path` (which expands re-exported paths under
        // `with_no_visible_paths!`) and the `def_id` of the function it
        // instantiates. Monomorphic and lifetime-only census items normalize
        // to `census_path` so they share one item ID with census,
        // `scope.roots`, requests, and `--spec`; generic instances keep their
        // `instance_path` because proving `f::<u8>` says nothing about `f::<T>`
        // for other `T`.
        let match_ctx = MatchContext {
            crate_name: Some(crate_name),
            ty_aliases: Some(&ty_aliases),
            concrete_types: Some(&concrete_types),
        };
        let mut roots = BTreeSet::new();
        let mut selected = BTreeSet::new();
        let mut instances: BTreeMap<String, BTreeSet<(String, Vec<String>)>> = BTreeMap::new();
        let mut selected_items: Vec<SelectedItem> = Vec::new();
        let mut raw_selected_pairs: Vec<(&str, &str)> = Vec::new();
        let mut instantiated_selected = 0usize;
        for (i, entry) in array_field(root, "selected", "")?.iter().enumerate() {
            let ptr = format!("/selected/{i}");
            let entry = entry.as_object().ok_or_else(|| format!("{ptr} must be an object"))?;
            let path = str_field(entry, "path", &ptr)?;
            let def_id = u64_field(entry, "def_id", &ptr)?;
            let &(census_path, census_kind, census_selected) =
                by_def.get(&def_id).ok_or_else(|| {
                    format!(
                        "{ptr} names def_id {def_id}, which is not a census function with a body"
                    )
                })?;
            let item_path = if census_selected && path == census_path {
                roots.insert(path);
                census_path
            } else if matches_instantiation_with_ctx(census_path, path, &instantiations, &match_ctx)
            {
                instantiated_selected += 1;
                // Only `AssocFn` items inherit generic parameters from their
                // enclosing `trait` or `impl` owner; nested `Fn` items
                // (`fn outer<T>() { fn inner() {} }`) never inherit outer
                // generics.
                let has_census_ty_or_const_param = generic_param_owners.contains(census_path)
                    || (census_kind == "AssocFn"
                        && split_callable_owner(census_path)
                            .is_some_and(|(owner, _)| generic_param_owners.contains(owner)));
                let has_direct_generic_producer = instantiations.iter().any(|inst| {
                    inst.0 == census_path
                        && !inst.1.is_empty()
                        && !is_region_only_args(&inst.1)
                        && matches_instantiation_with_ctx(
                            census_path,
                            path,
                            std::slice::from_ref(inst),
                            &match_ctx,
                        )
                });
                let is_generic_def = has_census_ty_or_const_param || has_direct_generic_producer;
                if is_generic_def && path == census_path {
                    return Err(format!(
                        "{ptr} `{path}` collides with generic census function `{census_path}`"
                    ));
                }
                let item_path = if !is_generic_def && same_monomorphic_def(census_path, path) {
                    census_path
                } else {
                    path
                };
                // Zero-argument and lifetime-only entries name monomorphic
                // functions, which a request covers as it covers a root.
                let producers: BTreeSet<(String, Vec<String>)> = instantiations
                    .iter()
                    .filter(|(_, args)| !args.is_empty() && !is_region_only_args(args))
                    .filter(|inst| {
                        matches_instantiation_with_ctx(
                            census_path,
                            path,
                            std::slice::from_ref(*inst),
                            &match_ctx,
                        )
                    })
                    .cloned()
                    .collect();
                if !producers.is_empty() {
                    instances.entry(item_path.to_owned()).or_default().extend(producers);
                }
                item_path
            } else {
                return Err(format!(
                    "{ptr} `{path}` is neither a selected census function nor an instantiation \
                     of `{census_path}`"
                ));
            };
            raw_selected_pairs.push((census_path, path));
            selected.insert(item_path.to_owned());
            selected_items.push(SelectedItem {
                item_path: item_path.to_owned(),
                census_path: census_path.to_owned(),
                selected_path: path.to_owned(),
            });
        }
        if roots != census_roots {
            return Err("receipt `selected` disagrees with the census `selected` flags".into());
        }
        if instantiated_selected > instantiations.len() {
            return Err(
                "receipt `selected` lists more instantiations than `/scope/instantiations`".into(),
            );
        }
        if !crate_scope
            && instantiations.iter().any(|inst| {
                !raw_selected_pairs.iter().any(|&(census_path, path)| {
                    matches_instantiation_with_ctx(
                        census_path,
                        path,
                        std::slice::from_ref(inst),
                        &match_ctx,
                    )
                })
            })
        {
            return Err("receipt `selected` omits `/scope/instantiations`".into());
        }
        // Capture refuses two captured functions with one identity, so this
        // only fires on a malformed receipt; unselected duplicates are merged.
        if let Some(path) = selected.intersection(&duplicates).next() {
            return Err(format!("receipt census lists selected function `{path}` twice"));
        }

        let audit = obj_field(root, "audit", "")?;
        let canonical_root = str_field(audit, "canonicalRoot", "/audit")?;
        let axioms = str_array(audit, "axioms", "/audit")?;
        let mut sorry = str_array(audit, "sorryDeclarations", "/audit")?;
        if let Some(top) = root.get("sorry_declarations") {
            if !top.is_null() {
                sorry.extend(value_str_array(top, "/sorry_declarations")?);
            }
        }

        let mut reasons = BTreeSet::new();
        if !sorry.is_empty()
            || taints.iter().any(|t| t == SORRY_TAINT)
            || axioms.iter().any(|a| a == SORRY_AXIOM)
        {
            reasons.insert(SORRY_TAINT.to_owned());
        }
        for axiom in &axioms {
            if axiom != SORRY_AXIOM && !FOUNDATION_AXIOMS.contains(&axiom.as_str()) {
                reasons.insert(format!("nonfoundation_axiom:{axiom}"));
            }
        }
        if !bool_field(audit, "replay", "/audit")? {
            reasons.insert("no_kernel_replay".to_owned());
        }
        if !bool_field(audit, "exactType", "/audit")? {
            reasons.insert("inexact_theorem_type".to_owned());
        }
        let (spec_lint_ran, spec_warning_codes) = spec_warning_codes(root, audit)?;
        // A theorem for the other scope would misstate what was proved, and a
        // theorem the ledger does not know says nothing it can interpret.
        let (scope_roots, other_roots) =
            if crate_scope { (CRATE_ROOTS, UNIT_ROOTS) } else { (UNIT_ROOTS, CRATE_ROOTS) };
        if other_roots.contains(&canonical_root) {
            return Err(format!(
                "audit.canonicalRoot `{canonical_root}` disagrees with scope kind `{scope_kind}`"
            ));
        }
        if !scope_roots.contains(&canonical_root) {
            reasons.insert("unrecognized_canonical_root".to_owned());
        }

        let mut conditions = BTreeSet::new();
        let profile_v2 = if canonical_root == scope_roots[2] {
            if opt_sha256_field(root, "spec_closure_sha256", "")?.is_none() {
                return Err("envelope receipt requires `spec_closure_sha256`".into());
            }
            let env_obj = obj_field(audit, "specificationEnvelope", "/audit")?;
            let refutations = str_array(env_obj, "refutations", "/audit/specificationEnvelope")?;
            if !refutations.is_empty() {
                return Err(format!(
                    "envelope receipt carries non-empty `/audit/specificationEnvelope/refutations`: \
                     {refutations:?}"
                ));
            }
            for stub in str_array(env_obj, "stubs", "/audit/specificationEnvelope")? {
                conditions.insert(format!("assumed_external_callee:{stub}"));
            }
            let entries = env_obj
                .get("entries")
                .and_then(Value::as_array)
                .ok_or("/audit/specificationEnvelope/entries must be an array")?;
            for (i, entry) in entries.iter().enumerate() {
                let ptr = format!("/audit/specificationEnvelope/entries/{i}");
                let entry_obj =
                    entry.as_object().ok_or_else(|| format!("{ptr} must be an object"))?;
                let id = str_field(entry_obj, "identity", &ptr)?;
                if !bool_field(entry_obj, "require_inhabited", &ptr)? {
                    conditions.insert(format!("waived_inhabitation:{id}"));
                }
            }
            for gap in str_array(env_obj, "gaps", "/audit/specificationEnvelope")? {
                if gap == "selectedUnitScope" {
                    conditions.insert("selected_unit_scope".to_owned());
                } else if gap == "rawLegacySpec" {
                    conditions.insert("raw_legacy_spec".to_owned());
                } else if let Some(id) =
                    gap.strip_prefix("waivedInhabitation(").and_then(|s| s.strip_suffix(')'))
                {
                    conditions.insert(format!("waived_inhabitation:{id}"));
                } else if let Some(id) =
                    gap.strip_prefix("assumedExternalCallee(").and_then(|s| s.strip_suffix(')'))
                {
                    conditions.insert(format!("assumed_external_callee:{id}"));
                } else if let Some(id) =
                    gap.strip_prefix("configuredReferenceScope(").and_then(|s| s.strip_suffix(')'))
                {
                    conditions.insert(format!("configured_reference_scope:{id}"));
                } else if gap.starts_with("unbridgedSemantics(") && gap.ends_with(')') {
                    conditions.insert("unbridged_semantics".to_owned());
                } else if gap.starts_with("callerMemoryThreadIsolation(") && gap.ends_with(')') {
                    conditions.insert("caller_memory_thread_isolation".to_owned());
                } else if gap.starts_with("callerRawPtrAliasing(") && gap.ends_with(')') {
                    conditions.insert("caller_raw_ptr_aliasing".to_owned());
                } else if gap.starts_with("unverifiedDownstream(") && gap.ends_with(')') {
                    // Standard downstream toolchain assumptions; not a proof
                    // condition.
                } else {
                    conditions.insert(format!("envelope_gap:{gap}"));
                }
            }
            match audit.get("mirProfileVersion").and_then(Value::as_u64) {
                Some(1) => false,
                Some(2) => true,
                _ => return Err("envelope receipt `audit.mirProfileVersion` must be 1 or 2".into()),
            }
        } else {
            canonical_root == scope_roots[1]
        };
        for taint in &taints {
            if taint != SORRY_TAINT {
                conditions.insert(format!("taint:{taint}"));
            }
        }
        if !crate_scope {
            conditions.insert("selected_unit_scope".to_owned());
        }
        if profile_v2 {
            conditions.insert("unbridged_semantics".to_owned());
            conditions.insert("caller_memory_thread_isolation".to_owned());
        }
        match root.get("experimental") {
            Some(Value::Bool(false)) => {}
            Some(Value::Bool(true)) => {
                conditions.insert("candidate_tier_model".to_owned());
            }
            _ => return Err("receipt `experimental` must be a boolean".into()),
        }
        shim_conditions(root, "", "tcb_shim", &mut conditions)?;
        if let Some(horizon) = root.get("horizon") {
            let horizon = horizon.as_object().ok_or("/horizon must be an object")?;
            match str_field(horizon, "kind", "/horizon")? {
                "unbounded" => {}
                "bounded" => {
                    let k = u64_field(horizon, "k", "/horizon")?;
                    conditions.insert(format!("bounded_horizon:{k}"));
                }
                other => {
                    conditions.insert(format!("horizon:{other}"));
                }
            }
        }
        relation_condition(root, "", "model_system_relation", &mut conditions)?;
        // The anti-vacuity lint does not block verification, so a property
        // weakened to `True` still verifies; surface its warnings from both
        // `spec_warnings` and `audit.specWarnings`, plus `spec_lint_not_run`
        // when top-level `spec_warnings` is absent, so that they show up in
        // the tier and the ratchet.
        if !spec_lint_ran {
            conditions.insert("spec_lint_not_run".to_owned());
        }
        conditions
            .extend(spec_warning_codes.into_iter().map(|code| format!("spec_warning:{code}")));
        let provenance = obj_field(root, "correspondence_provenance", "")?;
        // Profile v2 never has correspondence, which `unbridged_semantics`
        // already discloses; a Profile v1 receipt may instead leave it to a
        // repository check that the receipt does not record.
        match provenance.get("applicable") {
            None | Some(Value::Bool(true)) => {}
            Some(Value::Bool(false)) => {
                if !profile_v2 {
                    conditions.insert("correspondence_not_bound".to_owned());
                }
            }
            Some(_) => return Err("/correspondence_provenance/applicable must be a boolean".into()),
        }
        let provenance_ptr = "/correspondence_provenance";
        shim_conditions(provenance, provenance_ptr, "correspondence_tcb_shim", &mut conditions)?;
        if let Some(taints) = provenance.get("taint_reasons") {
            for taint in value_str_array(taints, "/correspondence_provenance/taint_reasons")? {
                conditions.insert(format!("correspondence_taint:{taint}"));
            }
        }
        // `taint_reasons` summarizes some qualifiers but not a partial gate,
        // so read the qualifiers themselves, deriving the same taint atoms
        // that `cargo anneal inspect` expects them to imply.
        if let Some(qualifiers) = provenance.get("qualifiers") {
            let ptr = "/correspondence_provenance/qualifiers";
            let qualifiers =
                qualifiers.as_object().ok_or_else(|| format!("{ptr} must be an object"))?;
            match str_field(qualifiers, "scope_kind", ptr)? {
                "full_gate" => {}
                other => {
                    conditions.insert(format!("correspondence_scope:{other}"));
                }
            }
            if !bool_field(qualifiers, "choice_total", ptr)? {
                conditions.insert("correspondence_taint:choice_total_false".to_owned());
            }
            if !str_array(qualifiers, "assumed_seams", ptr)?.is_empty() {
                conditions.insert("correspondence_taint:assumed_seams_present".to_owned());
            }
        }
        // `exact_refines` is the strongest claim; `cargo anneal inspect diff`
        // treats any move away from it as a regression.
        match provenance.get("claim_kind") {
            None => {}
            Some(Value::String(kind)) if kind == "exact_refines" => {}
            Some(Value::String(kind)) => {
                conditions.insert(format!("correspondence_claim:{kind}"));
            }
            Some(_) => return Err("/correspondence_provenance/claim_kind must be a string".into()),
        }
        relation_condition(
            provenance,
            provenance_ptr,
            "correspondence_model_system_relation",
            &mut conditions,
        )?;
        let discharge = if reasons.is_empty() {
            Discharge::Proven(conditions)
        } else {
            Discharge::Incomplete(reasons)
        };

        Ok(Receipt {
            status,
            crate_name: Some(crate_name.to_owned()),
            request_sha256,
            specification_manifest_sha256,
            functions,
            selected,
            instances,
            crate_scope,
            selected_items,
            ty_aliases,
            concrete_types,
            discharge: Some(discharge),
        })
    }
}

/// Returns `(spec_lint_ran, warning_codes)`, collecting every anti-vacuity
/// warning `code` in both `audit.specWarnings` and top-level `spec_warnings`,
/// while recording `spec_lint_ran = false` whenever top-level `spec_warnings`
/// is absent (as on the NDJSON comparator route).
fn spec_warning_codes(
    root: &Map<String, Value>,
    audit: &Map<String, Value>,
) -> Result<(bool, BTreeSet<String>), String> {
    let collect = |value: &Value, ptr: &str, codes: &mut BTreeSet<String>| {
        let entries = value.as_array().ok_or_else(|| format!("{ptr} must be an array"))?;
        for (i, entry) in entries.iter().enumerate() {
            let entry_ptr = format!("{ptr}/{i}");
            let entry =
                entry.as_object().ok_or_else(|| format!("{entry_ptr} must be an object"))?;
            let code = str_field(entry, "code", &entry_ptr)?;
            if code.is_empty() {
                return Err(format!("{entry_ptr}/code must be non-empty"));
            }
            codes.insert(code.to_owned());
        }
        Ok::<(), String>(())
    };
    let mut codes = BTreeSet::new();
    if let Some(raw) = audit.get("specWarnings") {
        collect(raw, "/audit/specWarnings", &mut codes)?;
    }
    match root.get("spec_warnings") {
        None => Ok((false, codes)),
        Some(raw) => {
            collect(raw, "/spec_warnings", &mut codes)?;
            Ok((true, codes))
        }
    }
}
