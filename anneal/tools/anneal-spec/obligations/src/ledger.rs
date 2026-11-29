// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The ledger types and `build`.

mod build;
mod render;

pub use self::build::build;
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
