// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The ledger types and `build`.

use super::*;

/// One item of a [`Ledger`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Entry {
    pub tier: Tier,
    /// For a proven tier, the conditions its receipt discloses; for a deferred
    /// item with an incomplete proof, the reasons the proof is incomplete.
    pub conditions: BTreeSet<String>,
    /// The receipt that supplied the tier, if any.
    pub evidence: Option<String>,
    /// `<kind>:<path>` of every request or source that states a specification
    /// for the item.
    pub contracts: BTreeSet<String>,
}

/// An input the ledger was built from.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SourceInfo {
    pub kind: &'static str,
    pub path: String,
    /// A receipt's `status`.
    pub status: Option<String>,
}

/// A per-function evidence ledger.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ledger {
    pub crate_name: Option<String>,
    pub audit_assumptions: bool,
    pub sources: Vec<SourceInfo>,
    /// Items keyed by ID ([`ID_PREFIX`] followed by the census path).
    pub items: BTreeMap<String, Entry>,
}

/// A receipt's claim about one function, used to pick the strongest one.
#[derive(Clone)]
struct Candidate {
    tier: Tier,
    conditions: BTreeSet<String>,
    evidence: String,
    crate_scope: bool,
    request_sha256: Option<String>,
    specification_manifest_sha256: Option<String>,
}

impl Candidate {
    /// Whether `self` is stronger evidence than `other`: a higher tier, then
    /// fewer conditions, then the first by conditions and path, so the choice
    /// never depends on input order. Conditions from different receipts are
    /// never combined for one obligation, because no single proof would support
    /// the result.
    fn beats(&self, other: &Candidate) -> bool {
        if self.tier != other.tier {
            return self.tier > other.tier;
        }
        (self.conditions.len(), &self.conditions, &self.evidence)
            < (other.conditions.len(), &other.conditions, &other.evidence)
    }

    fn satisfies_contract(&self, req: &ContractBinding) -> bool {
        match req {
            ContractBinding::Request { sha256: Some(expected), scope_kind } => {
                let scope_matches = match scope_kind {
                    ScopeKind::Crate => self.crate_scope,
                    ScopeKind::SelectedUnit => !self.crate_scope,
                };
                scope_matches && self.request_sha256.as_deref() == Some(expected.as_str())
            }
            ContractBinding::Spec(allowed) if !allowed.is_empty() => self
                .specification_manifest_sha256
                .as_deref()
                .is_some_and(|actual| allowed.contains(actual)),
            ContractBinding::Request { sha256: None, .. }
            | ContractBinding::Spec(_)
            | ContractBinding::UnprovenGeneric => false,
        }
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum ContractBinding {
    Request {
        sha256: Option<String>,
        scope_kind: ScopeKind,
    },
    Spec(BTreeSet<String>),
    /// Generic function named by `scope.instantiations` in a request: receipts
    /// prove concrete instances, while the unquantified generic stays deferred.
    UnprovenGeneric,
}

/// Builds the ledger for `inputs`.
///
/// Every input must agree on the crate, as must `crate_name` when given.
/// Under `audit_assumptions`, every [`Tier::ProvenConditional`] item is
/// reported as [`Tier::Assumed`].
pub fn build(
    inputs: &[LabeledInput],
    crate_name: Option<&str>,
    audit_assumptions: bool,
) -> Result<Ledger, String> {
    let mut crate_name = crate_name.map(str::to_owned);
    for LabeledInput { label, input } in inputs {
        match input {
            Input::Receipt(receipt) => {
                if let Some(name) = &receipt.crate_name {
                    unify_crate(&mut crate_name, name, label)?;
                }
            }
            Input::Request(request) => {
                if let Some(name) = &request.crate_name {
                    unify_crate(&mut crate_name, name, label)?;
                }
            }
            Input::Spec(_) => {}
        }
    }

    let mut items: BTreeMap<String, Entry> = BTreeMap::new();
    let mut item_contracts: BTreeMap<String, BTreeSet<(String, ContractBinding)>> = BTreeMap::new();
    let mut candidates_by_id: BTreeMap<String, Vec<Candidate>> = BTreeMap::new();
    let mut v2_cache: BTreeMap<(usize, usize, String, String), Option<String>> = BTreeMap::new();
    let mut crate_requests: Vec<(&str, Option<String>)> = Vec::new();
    let mut sources = Vec::new();
    for LabeledInput { label, input } in inputs {
        let kind = input.kind();
        let mut add_contract = |path: &str, binding: ContractBinding| {
            let id = item_id(path);
            let contract_key = format!("{kind}:{label}");
            items.entry(id.clone()).or_default().contracts.insert(contract_key.clone());
            item_contracts.entry(id).or_default().insert((contract_key, binding));
        };
        match input {
            Input::Receipt(receipt) => {
                for path in &receipt.functions {
                    items.entry(item_id(path)).or_default();
                }
                let (tier, conditions) = match &receipt.discharge {
                    None => (None, BTreeSet::new()),
                    Some(Discharge::Proven(c)) if c.is_empty() => {
                        (Some(Tier::ProvenClosed), c.clone())
                    }
                    Some(Discharge::Proven(c)) => (Some(Tier::ProvenConditional), c.clone()),
                    Some(Discharge::Incomplete(r)) => (Some(Tier::Deferred), r.clone()),
                };
                if let Some(tier) = tier {
                    for path in &receipt.selected {
                        let id = item_id(path);
                        items.entry(id.clone()).or_default();
                        candidates_by_id.entry(id).or_default().push(Candidate {
                            tier,
                            conditions: conditions.clone(),
                            evidence: label.clone(),
                            crate_scope: receipt.crate_scope,
                            request_sha256: receipt.request_sha256.clone(),
                            specification_manifest_sha256: receipt
                                .specification_manifest_sha256
                                .clone(),
                        });
                    }
                }
            }
            Input::Request(request) => {
                if request.scope_kind == ScopeKind::Crate {
                    crate_requests.push((label.as_str(), request.request_sha256.clone()));
                }
                for path in &request.roots {
                    add_contract(
                        path,
                        ContractBinding::Request {
                            sha256: request.request_sha256.clone(),
                            scope_kind: request.scope_kind,
                        },
                    );
                }
                for (path, args) in &request.instantiated {
                    if args.is_empty() || is_region_only_args(args) {
                        add_contract(
                            path,
                            ContractBinding::Request {
                                sha256: request.request_sha256.clone(),
                                scope_kind: request.scope_kind,
                            },
                        );
                    } else {
                        add_contract(path, ContractBinding::UnprovenGeneric);
                    }
                }
            }
            Input::Spec(spec_src) => {
                for path in spec_src.target_paths() {
                    let digests =
                        spec_src.digests_for_target(path, crate_name.as_deref(), &mut v2_cache);
                    add_contract(path, ContractBinding::Spec(digests));
                }
            }
        }
        let status = match input {
            Input::Receipt(r) => Some(r.status.clone()),
            _ => None,
        };
        sources.push(SourceInfo { kind, path: label.clone(), status });
    }
    // A request that lists a `scope.instantiations` entry states a
    // specification for every selected item (generic instance or concrete
    // trait-dispatched `impl` method) that entry can produce, bound to its
    // `request_sha256` across whitespace, literal, re-export, and
    // trait-dispatch spellings. Receipts name the selected items, so bind them
    // here, after every request has been read.
    for LabeledInput { input, .. } in inputs {
        let Input::Receipt(receipt) = input else { continue };
        let match_ctx = MatchContext {
            crate_name: crate_name.as_deref().or(receipt.crate_name.as_deref()),
            ty_aliases: Some(&receipt.ty_aliases),
            concrete_types: Some(&receipt.concrete_types),
        };
        for sel in &receipt.selected_items {
            for LabeledInput { label, input } in inputs {
                let Input::Request(request) = input else { continue };
                if matches_instantiation_with_ctx(
                    &sel.census_path,
                    &sel.selected_path,
                    &request.instantiated,
                    &match_ctx,
                ) {
                    let id = item_id(&sel.item_path);
                    let contract_key = format!("request:{label}");
                    items.entry(id.clone()).or_default().contracts.insert(contract_key.clone());
                    item_contracts.entry(id).or_default().insert((
                        contract_key,
                        ContractBinding::Request {
                            sha256: request.request_sha256.clone(),
                            scope_kind: request.scope_kind,
                        },
                    ));
                }
            }
        }
    }
    // A crate-scoped `request.json` states a specification for every function
    // in the crate, bound to its `request_sha256` and requiring a whole-crate
    // receipt (`scope.kind == "crate"`).
    for (req_label, req_sha) in crate_requests {
        let contract_key = format!("request:{req_label}");
        for (id, entry) in &mut items {
            entry.contracts.insert(contract_key.clone());
            item_contracts.entry(id.clone()).or_default().insert((
                contract_key.clone(),
                ContractBinding::Request { sha256: req_sha.clone(), scope_kind: ScopeKind::Crate },
            ));
        }
    }
    sources.sort();
    sources.dedup();

    for (id, entry) in &mut items {
        let candidates = candidates_by_id.remove(id).unwrap_or_default();
        let Some(contracts) = item_contracts.get(id) else {
            // Uncontracted census item (or instantiated body without an
            // item-level contract): pick the strongest single receipt.
            let mut best: Option<Candidate> = None;
            for cand in candidates {
                if best.as_ref().is_none_or(|cur| cand.beats(cur)) {
                    best = Some(cand);
                }
            }
            if let Some(best) = best {
                entry.tier = best.tier;
                entry.conditions = best.conditions;
                entry.evidence = Some(best.evidence);
            }
            continue;
        };

        // When one or more contracts are stated for this item, every contract
        // must be discharged by a verified receipt bound to that contract; if
        // any stated contract lacks a verified proof, the item stays
        // `Deferred`.
        entry.tier = Tier::Deferred;
        let mut all_proven = true;
        let mut weakest_proven: Option<Candidate> = None;
        let mut combined_conditions = BTreeSet::new();
        let mut incomplete_reasons = BTreeSet::new();
        let mut incomplete_evidence: Option<String> = None;
        for (_, binding) in contracts {
            let mut contract_best: Option<Candidate> = None;
            for cand in candidates.iter().filter(|c| c.satisfies_contract(binding)) {
                if contract_best.as_ref().is_none_or(|cur| cand.beats(cur)) {
                    contract_best = Some(cand.clone());
                }
            }
            match contract_best {
                Some(best) if best.tier.is_proven() => {
                    combined_conditions.extend(best.conditions.iter().cloned());
                    if weakest_proven.as_ref().is_none_or(|cur| cur.beats(&best)) {
                        weakest_proven = Some(best);
                    }
                }
                Some(inc) => {
                    all_proven = false;
                    incomplete_reasons.extend(inc.conditions);
                    if incomplete_evidence.as_ref().is_none_or(|e| &inc.evidence < e) {
                        incomplete_evidence = Some(inc.evidence);
                    }
                }
                None => {
                    all_proven = false;
                }
            }
        }
        if all_proven {
            if let Some(weakest) = weakest_proven {
                entry.tier = if combined_conditions.is_empty() {
                    Tier::ProvenClosed
                } else {
                    Tier::ProvenConditional
                };
                entry.conditions = combined_conditions;
                entry.evidence = Some(weakest.evidence);
            }
        } else {
            entry.conditions = incomplete_reasons;
            entry.evidence = incomplete_evidence;
        }
    }
    if audit_assumptions {
        for entry in items.values_mut() {
            if entry.tier == Tier::ProvenConditional {
                entry.tier = Tier::Assumed;
            }
        }
    }
    Ok(Ledger { crate_name, audit_assumptions, sources, items })
}

impl Ledger {
    /// The number of items in `tier`.
    pub fn count(&self, tier: Tier) -> usize {
        self.items.values().filter(|e| e.tier == tier).count()
    }

    /// The number of items that are not proven.
    pub fn unproven(&self) -> usize {
        self.items.values().filter(|e| !e.tier.is_proven()).count()
    }

    /// Renders the ledger as [`SCHEMA`] JSON.
    pub fn to_json(&self) -> Value {
        let mut tiers = Map::new();
        for tier in Tier::ALL {
            tiers.insert(tier.name().into(), json!(self.count(tier)));
        }
        let sources: Vec<Value> = self
            .sources
            .iter()
            .map(|s| {
                let mut obj = Map::new();
                obj.insert("kind".into(), json!(s.kind));
                obj.insert("path".into(), json!(s.path));
                if let Some(status) = &s.status {
                    obj.insert("status".into(), json!(status));
                }
                Value::Object(obj)
            })
            .collect();
        let items: Vec<Value> = self
            .items
            .iter()
            .map(|(id, e)| {
                json!({
                    "id": id,
                    "tier": e.tier.name(),
                    "conditions": e.conditions,
                    "evidence": e.evidence,
                    "contracts": e.contracts,
                })
            })
            .collect();
        json!({
            "schema": SCHEMA,
            "crate": self.crate_name,
            "audit_assumptions": self.audit_assumptions,
            "sources": sources,
            "summary": {
                "items": self.items.len(),
                "unproven": self.unproven(),
                "tiers": tiers,
            },
            "items": items,
        })
    }

    /// Renders the ledger as text: one line per item, then a summary.
    pub fn to_text(&self) -> String {
        let mut out = String::new();
        for (id, e) in &self.items {
            out.push_str(&format!("{:<18}  {}", e.tier.name(), escape_controls(id)));
            if !e.conditions.is_empty() {
                let conditions: Vec<String> =
                    e.conditions.iter().map(|c| escape_controls(c)).collect();
                out.push_str(&format!("  [{}]", conditions.join(", ")));
            }
            out.push('\n');
        }
        if !self.items.is_empty() {
            out.push('\n');
        }
        if let Some(name) = &self.crate_name {
            out.push_str(&format!("crate: {}\n", escape_controls(name)));
        }
        if self.audit_assumptions {
            out.push_str("view: --audit-assumptions (conditional proofs count as assumed)\n");
        }
        out.push_str(&format!("{} items, {} unproven\n", self.items.len(), self.unproven()));
        for tier in Tier::ALL {
            out.push_str(&format!("  {:<18}  {}\n", tier.name(), self.count(tier)));
        }
        out
    }
}
