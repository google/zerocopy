// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Ledger summary counts and JSON/text rendering.

use super::*;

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
