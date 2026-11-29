// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The stateful Pass 2 correspondence harness and its policy-rejection
//! assertion.

use super::*;

/// Assert that `outcome` failed with policy exit code `1`, `expected_phase`,
/// and a message containing `expected_substr`.
pub fn assert_policy_rejection(
    outcome: Result<Json, Failure>,
    expected_phase: &str,
    expected_substr: &str,
) {
    let err = outcome.unwrap_err();
    assert_eq!(err.code, 1, "expected policy code 1, got {err}");
    assert_eq!(err.phase, expected_phase, "unexpected phase for {err}");
    assert!(
        err.message.contains(expected_substr),
        "expected substring {expected_substr:?}, got: {err}"
    );
}

/// Stateful Pass 2 synthetic correspondence harness pre-seeded with
/// `Miri.FakeStubs`, `Trusted.MirSemantics`, `Trusted.MirSemantics.SubHelper`,
/// `Trusted.MirModel`, and `Trusted.MirHelper`.
pub struct CorrespondenceHarness {
    pub _fix: TempFixture,
    pub checker: Checker,
    pub trusted_lib: PathBuf,
    pub corr_src: PathBuf,
    pub corr_lib: PathBuf,
    pub vendor_src: PathBuf,
    pub vendor_lib: PathBuf,
    pub search_paths: Vec<PathBuf>,
}

impl CorrespondenceHarness {
    pub fn new() -> Self {
        let fix = TempFixture::new(None);
        let mut checker = fix.checker();
        checker.set_require_mir_wp(false);
        checker.run().unwrap();
        let trusted_lib = checker.stage().join("lib");
        let corr_src = checker.stage().join("src/fake-corr");
        let corr_lib = checker.stage().join("fake-corr-lib");
        let vendor_src = checker.stage().join("src/fake-vendor");
        let vendor_lib = checker.stage().join("fake-vendor-lib");
        let search_paths = vec![trusted_lib.clone(), vendor_lib.clone(), corr_lib.clone()];

        compile_forged_module(
            &mut checker,
            &vendor_src,
            &vendor_lib,
            &[],
            "Miri.FakeStubs",
            MIRI_FAKE_STUBS_SRC,
        );
        compile_forged_module(
            &mut checker,
            &corr_src,
            &trusted_lib,
            &[],
            "Trusted.MirSemantics",
            TRUSTED_MIR_SEMANTICS_SRC,
        );
        compile_forged_module(
            &mut checker,
            &corr_src,
            &trusted_lib,
            &[],
            "Trusted.MirSemantics.SubHelper",
            TRUSTED_MIR_SEMANTICS_SUB_HELPER_SRC,
        );
        compile_forged_module(
            &mut checker,
            &corr_src,
            &trusted_lib,
            &[],
            "Trusted.MirModel",
            TRUSTED_MIR_MODEL_SRC,
        );
        compile_forged_module(
            &mut checker,
            &corr_src,
            &trusted_lib,
            &[],
            "Trusted.MirHelper",
            TRUSTED_MIR_HELPER_SRC,
        );

        Self {
            _fix: fix,
            checker,
            trusted_lib,
            corr_src,
            corr_lib,
            vendor_src,
            vendor_lib,
            search_paths,
        }
    }

    pub fn base_request(&self) -> CorrAuditRequestBuilder {
        CorrAuditRequestBuilder::empty(self.search_paths.clone())
            .with_trusted_vetted("Trusted")
            .with_trusted_candidate("Trusted.MirModel")
            .with_trusted_candidate("Trusted.MirHelper")
            .with_trusted_candidate("Trusted.MirSemantics")
            .with_trusted_candidate("Trusted.MirSemantics.SubHelper")
            .with_corr_trusted_candidate("Trusted.Correspondence")
            .with_corr_theory("Anneal.MirCorrespondenceProof")
            .with_vendor_miri("Miri.FakeStubs")
    }

    pub fn compile_trusted(&mut self, imports: &[&str], module: &str, body: &str) {
        let corr_src = self.corr_src.clone();
        let trusted_lib = self.trusted_lib.clone();
        compile_forged_module(&mut self.checker, &corr_src, &trusted_lib, imports, module, body);
    }

    pub fn compile_corr_proof(&mut self, imports: &[&str], module: &str, body: &str) {
        let corr_src = self.corr_src.clone();
        let corr_lib = self.corr_lib.clone();
        compile_forged_module(&mut self.checker, &corr_src, &corr_lib, imports, module, body);
    }

    pub fn publish(&mut self, claims: &ClaimsSpec, proofs: &ProofsSpec) {
        self.compile_trusted(&CORR_DEPS, "Trusted.Correspondence", &claims.render());
        self.compile_corr_proof(
            &["Trusted.Correspondence"],
            "Anneal.MirCorrespondenceProof",
            &proofs.render(),
        );
    }

    pub fn run_audit(&mut self, req: InspectorRequest) -> Result<Json, Failure> {
        self.checker.inspect(req)
    }

    pub fn assert_default_rejected(&mut self, expected_substr: &str) {
        let req = self.base_request().build();
        assert_policy_rejection(self.run_audit(req), "correspondence-audit", expected_substr);
    }
}

#[cfg(test)]
mod tests {
    use std::{
        panic::{AssertUnwindSafe, catch_unwind},
        path::Path,
    };

    use super::*;

    #[test]
    fn assert_policy_rejection_accepts_matching_failure() {
        let failure = Failure::policy("correspondence-audit", "forbidden import of theory");
        assert_policy_rejection(Err(failure), "correspondence-audit", "forbidden import");
    }

    #[test]
    fn assert_policy_rejection_panics_on_ok_or_mismatches() {
        for (label, outcome) in [
            ("Ok", Ok(Json::Null)),
            ("code != 1", Err(Failure::operational("correspondence-audit", "forbidden import"))),
            ("phase mismatch", Err(Failure::policy("target-audit", "forbidden import"))),
            ("missing substr", Err(Failure::policy("correspondence-audit", "unrelated message"))),
        ] {
            let res = catch_unwind(AssertUnwindSafe(|| {
                assert_policy_rejection(outcome, "correspondence-audit", "forbidden import");
            }));
            assert!(res.is_err(), "expected {label} to panic");
        }
    }

    #[test]
    fn base_request_populates_search_paths_buckets_and_tiers() {
        let fix = TempFixture::isolated(None);
        let checker = fix.checker_with_lean(Some(Path::new("/bin/true")));
        let trusted_lib = checker.stage().join("lib");
        let corr_src = checker.stage().join("src/fake-corr");
        let corr_lib = checker.stage().join("fake-corr-lib");
        let vendor_src = checker.stage().join("src/fake-vendor");
        let vendor_lib = checker.stage().join("fake-vendor-lib");
        let search_paths = vec![trusted_lib.clone(), vendor_lib.clone(), corr_lib.clone()];
        let harness = CorrespondenceHarness {
            _fix: fix,
            checker,
            trusted_lib,
            corr_src,
            corr_lib,
            vendor_src,
            vendor_lib,
            search_paths: search_paths.clone(),
        };

        match harness.base_request().build() {
            InspectorRequest::CorrespondenceAudit {
                search_path,
                trusted,
                corr_trusted,
                theory,
                corr_theory,
                vendor_miri,
                module_tiers,
            } => {
                assert_eq!(search_path, search_paths);
                assert_eq!(
                    trusted,
                    vec![
                        "Trusted",
                        "Trusted.MirModel",
                        "Trusted.MirHelper",
                        "Trusted.MirSemantics",
                        "Trusted.MirSemantics.SubHelper",
                    ]
                );
                assert_eq!(corr_trusted, vec!["Trusted.Correspondence"]);
                assert!(theory.is_empty());
                assert_eq!(corr_theory, vec!["Anneal.MirCorrespondenceProof"]);
                assert_eq!(vendor_miri, vec!["Miri.FakeStubs"]);
                let mut expected_tiers =
                    BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]);
                for module in [
                    "Trusted.MirModel",
                    "Trusted.MirHelper",
                    "Trusted.MirSemantics",
                    "Trusted.MirSemantics.SubHelper",
                    "Trusted.Correspondence",
                ] {
                    expected_tiers.insert(
                        module.to_string(),
                        TrustTier::Candidate(CandidateFeature::MirSemantics),
                    );
                }
                assert_eq!(module_tiers, expected_tiers);
            }
            other => panic!("expected CorrespondenceAudit request, got {other:?}"),
        }
    }
}
