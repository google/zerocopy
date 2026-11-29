// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Baselines read back from ledger JSON, and the `--ratchet` comparison.

use super::*;

/// A ledger read back from [`SCHEMA`] JSON for `--ratchet`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Baseline {
    pub crate_name: Option<String>,
    pub audit_assumptions: bool,
    /// Each item's tier and conditions. A hand-written baseline may omit
    /// `conditions`, which then default to none.
    pub items: BTreeMap<String, (Tier, BTreeSet<String>)>,
}

impl Baseline {
    /// Reads a baseline, recomputing its counts from its items rather than
    /// trusting its summary.
    pub fn from_json(value: &Value) -> Result<Baseline, String> {
        Baseline::parse(value).map_err(|e| escape_controls(&e))
    }

    fn parse(value: &Value) -> Result<Baseline, String> {
        let root = value.as_object().ok_or("baseline root must be a JSON object")?;
        if root.get("schema").and_then(Value::as_str) != Some(SCHEMA) {
            return Err(format!("baseline schema must be `{SCHEMA}`"));
        }
        let crate_name = match root.get("crate") {
            Some(Value::Null) => None,
            Some(Value::String(name)) => Some(name.clone()),
            _ => return Err("baseline `crate` must be a string or null".into()),
        };
        let audit_assumptions = bool_field(root, "audit_assumptions", "")?;
        let mut items = BTreeMap::new();
        for (i, item) in array_field(root, "items", "")?.iter().enumerate() {
            let ptr = format!("/items/{i}");
            let item = item.as_object().ok_or_else(|| format!("{ptr} must be an object"))?;
            let id = str_field(item, "id", &ptr)?;
            let name = str_field(item, "tier", &ptr)?;
            let tier = Tier::from_name(name)
                .ok_or_else(|| format!("{ptr}/tier: unrecognized tier `{name}`"))?;
            let conditions = match item.get("conditions") {
                None => BTreeSet::new(),
                Some(c) => value_str_array(c, &format!("{ptr}/conditions"))?.into_iter().collect(),
            };
            if items.insert(id.to_owned(), (tier, conditions)).is_some() {
                return Err(format!("baseline lists `{id}` twice"));
            }
        }
        Ok(Baseline { crate_name, audit_assumptions, items })
    }

    /// The number of items that are not proven.
    pub fn unproven(&self) -> usize {
        self.items.values().filter(|(t, _)| !t.is_proven()).count()
    }
}

/// Compares `current` with `baseline`, returning one finding per regression.
///
/// An item regresses when its tier falls, when a `proven_conditional` or
/// `assumed` item gains a condition, or when it disappears from the ledger,
/// since a missing receipt would otherwise make a proven item vanish
/// silently; regenerate the baseline after deleting a function. The total
/// number of unproven items may not grow. Ledgers for different crates or
/// different `--audit-assumptions` views are not comparable, which is an
/// error rather than a finding.
pub fn ratchet(baseline: &Baseline, current: &Ledger) -> Result<Vec<String>, String> {
    if baseline.audit_assumptions != current.audit_assumptions {
        return Err(format!(
            "baseline was built {} --audit-assumptions; build the ledger the same way",
            if baseline.audit_assumptions { "with" } else { "without" }
        ));
    }
    if baseline.crate_name != current.crate_name {
        return Err(format!(
            "baseline is for crate {}, but the ledger is for crate {}",
            describe_crate(&baseline.crate_name),
            describe_crate(&current.crate_name)
        ));
    }
    let mut findings = Vec::new();
    for (raw_id, (old, old_conditions)) in &baseline.items {
        let id = escape_controls(raw_id);
        let id = id.as_str();
        let Some(entry) = current.items.get(raw_id) else {
            findings.push(format!("missing: {id} (was {})", old.name()));
            continue;
        };
        if entry.tier < *old {
            findings.push(format!("regressed: {id}: {} -> {}", old.name(), entry.tier.name()));
        } else if entry.tier == *old && matches!(old, Tier::ProvenConditional | Tier::Assumed) {
            let added: Vec<String> =
                entry.conditions.difference(old_conditions).map(|c| escape_controls(c)).collect();
            if !added.is_empty() {
                findings.push(format!("weakened: {id}: new conditions [{}]", added.join(", ")));
            }
        }
    }
    let (old, new) = (baseline.unproven(), current.unproven());
    if new > old {
        findings.push(format!("unproven items increased: {old} -> {new}"));
    }
    Ok(findings)
}
