// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The `InspectorRequest::CorrespondenceAudit` request builder.

use super::*;

/// Concise builder for [`InspectorRequest::CorrespondenceAudit`] inputs,
/// defaulting `candidate:mir_semantics` tiers cleanly without boilerplate.
#[derive(Clone, Debug)]
pub struct CorrAuditRequestBuilder {
    pub search_path: Vec<PathBuf>,
    pub trusted: Vec<String>,
    pub corr_trusted: Vec<String>,
    pub theory: Vec<String>,
    pub corr_theory: Vec<String>,
    pub vendor_miri: Vec<String>,
    pub module_tiers: BTreeMap<String, TrustTier>,
}

impl CorrAuditRequestBuilder {
    pub fn empty(search_path: Vec<PathBuf>) -> Self {
        Self {
            search_path,
            trusted: Vec::new(),
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: Vec::new(),
            vendor_miri: Vec::new(),
            module_tiers: BTreeMap::new(),
        }
    }

    pub fn mir_semantics_tier() -> TrustTier {
        TrustTier::Candidate(CandidateFeature::MirSemantics)
    }

    pub fn with_trusted_vetted(mut self, module: &str) -> Self {
        self.trusted.push(module.to_string());
        self.module_tiers.insert(module.to_string(), TrustTier::Vetted);
        self
    }

    pub fn with_trusted_candidate(mut self, module: &str) -> Self {
        self.trusted.push(module.to_string());
        self.module_tiers.insert(module.to_string(), Self::mir_semantics_tier());
        self
    }

    pub fn with_corr_trusted_candidate(mut self, module: &str) -> Self {
        self.corr_trusted.push(module.to_string());
        self.module_tiers.insert(module.to_string(), Self::mir_semantics_tier());
        self
    }

    pub fn with_corr_theory(mut self, module: &str) -> Self {
        self.corr_theory.push(module.to_string());
        self
    }

    pub fn with_vendor_miri(mut self, module: &str) -> Self {
        self.vendor_miri.push(module.to_string());
        self
    }

    pub fn build(self) -> InspectorRequest {
        InspectorRequest::CorrespondenceAudit {
            search_path: self.search_path,
            trusted: self.trusted,
            corr_trusted: self.corr_trusted,
            theory: self.theory,
            corr_theory: self.corr_theory,
            vendor_miri: self.vendor_miri,
            module_tiers: self.module_tiers,
        }
    }
}
