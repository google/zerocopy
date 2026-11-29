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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_and_mir_semantics_tier_initialize_defaults() {
        assert_eq!(
            CorrAuditRequestBuilder::mir_semantics_tier(),
            TrustTier::Candidate(CandidateFeature::MirSemantics)
        );

        let search_path = vec![PathBuf::from("/tmp/sp1"), PathBuf::from("/tmp/sp2")];
        let builder = CorrAuditRequestBuilder::empty(search_path.clone());
        assert_eq!(builder.search_path, search_path);
        assert!(builder.trusted.is_empty());
        assert!(builder.corr_trusted.is_empty());
        assert!(builder.theory.is_empty());
        assert!(builder.corr_theory.is_empty());
        assert!(builder.vendor_miri.is_empty());
        assert!(builder.module_tiers.is_empty());

        match builder.build() {
            InspectorRequest::CorrespondenceAudit {
                search_path: built_search_path,
                trusted,
                corr_trusted,
                theory,
                corr_theory,
                vendor_miri,
                module_tiers,
            } => {
                assert_eq!(built_search_path, search_path);
                assert!(trusted.is_empty());
                assert!(corr_trusted.is_empty());
                assert!(theory.is_empty());
                assert!(corr_theory.is_empty());
                assert!(vendor_miri.is_empty());
                assert!(module_tiers.is_empty());
            }
            other => panic!("expected CorrespondenceAudit request, got {other:?}"),
        }
    }

    #[test]
    fn builder_methods_populate_buckets_and_build_request() {
        let search_path = vec![PathBuf::from("/tmp/root")];
        let mut builder = CorrAuditRequestBuilder::empty(search_path.clone())
            .with_trusted_vetted("Anneal.TrustedVetted")
            .with_trusted_candidate("Anneal.TrustedCand")
            .with_corr_trusted_candidate("Anneal.CorrTrustedCand")
            .with_corr_theory("Anneal.CorrTheory")
            .with_vendor_miri("Anneal.VendorMiri");
        builder.theory.push("Anneal.Theory".to_string());

        match builder.build() {
            InspectorRequest::CorrespondenceAudit {
                search_path: built_search_path,
                trusted,
                corr_trusted,
                theory,
                corr_theory,
                vendor_miri,
                module_tiers,
            } => {
                assert_eq!(built_search_path, search_path);
                assert_eq!(trusted, vec!["Anneal.TrustedVetted", "Anneal.TrustedCand"]);
                assert_eq!(corr_trusted, vec!["Anneal.CorrTrustedCand"]);
                assert_eq!(theory, vec!["Anneal.Theory"]);
                assert_eq!(corr_theory, vec!["Anneal.CorrTheory"]);
                assert_eq!(vendor_miri, vec!["Anneal.VendorMiri"]);
                assert_eq!(
                    module_tiers,
                    BTreeMap::from([
                        ("Anneal.TrustedVetted".to_string(), TrustTier::Vetted),
                        (
                            "Anneal.TrustedCand".to_string(),
                            TrustTier::Candidate(CandidateFeature::MirSemantics),
                        ),
                        (
                            "Anneal.CorrTrustedCand".to_string(),
                            TrustTier::Candidate(CandidateFeature::MirSemantics),
                        ),
                    ])
                );
            }
            other => panic!("expected CorrespondenceAudit request, got {other:?}"),
        }
    }

    #[test]
    fn readding_module_overrides_existing_tier() {
        let vetted_then_candidate = CorrAuditRequestBuilder::empty(Vec::new())
            .with_trusted_vetted("Anneal.Mod")
            .with_trusted_candidate("Anneal.Mod");
        assert_eq!(vetted_then_candidate.trusted, vec!["Anneal.Mod", "Anneal.Mod"]);
        assert_eq!(
            vetted_then_candidate.module_tiers.get("Anneal.Mod"),
            Some(&TrustTier::Candidate(CandidateFeature::MirSemantics))
        );

        let candidate_then_vetted = CorrAuditRequestBuilder::empty(Vec::new())
            .with_trusted_candidate("Anneal.Mod")
            .with_trusted_vetted("Anneal.Mod");
        assert_eq!(candidate_then_vetted.trusted, vec!["Anneal.Mod", "Anneal.Mod"]);
        assert_eq!(candidate_then_vetted.module_tiers.get("Anneal.Mod"), Some(&TrustTier::Vetted));

        let vetted_then_corr_candidate = CorrAuditRequestBuilder::empty(Vec::new())
            .with_trusted_vetted("Anneal.Mod")
            .with_corr_trusted_candidate("Anneal.Mod");
        assert_eq!(vetted_then_corr_candidate.trusted, vec!["Anneal.Mod"]);
        assert_eq!(vetted_then_corr_candidate.corr_trusted, vec!["Anneal.Mod"]);
        assert_eq!(
            vetted_then_corr_candidate.module_tiers.get("Anneal.Mod"),
            Some(&TrustTier::Candidate(CandidateFeature::MirSemantics))
        );
    }
}
