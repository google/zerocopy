// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Proof audit, taint/condition extraction, and provenance discharge.

use super::super::*;

pub(super) fn parse_discharge(
    root: &Map<String, Value>,
    scope_kind: &str,
    crate_scope: bool,
    taints: &[String],
) -> Result<Discharge, String> {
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

    let profile_v2 = canonical_root == scope_roots[1];
    let mut conditions = BTreeSet::new();
    for taint in taints {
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
    conditions.extend(spec_warning_codes.into_iter().map(|code| format!("spec_warning:{code}")));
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
    Ok(discharge)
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
