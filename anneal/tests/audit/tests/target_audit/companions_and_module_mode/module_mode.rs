// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `module`-mode target units: end-to-end verification, boundary
//! invariants, and legacy non-`module` interoperability.

use super::*;

#[path = "module_mode/cross_module_imports.rs"]
mod cross_module_imports;
#[path = "module_mode/is_module_metadata.rs"]
mod is_module_metadata;

/// Lean 4 `module`-mode target units (`Model`, `Capture`, `Specification`,
/// `Expected`, and authored `Proof`) pass end-to-end verification, enforce
/// boundary invariants, and maintain legacy non-`module` interoperability:
/// - full `module`-mode pipeline compiles and audits with 3-part `.olean*`;
/// - legacy non-`module` `Spec` + `Expected` + `Proof` compose cleanly with
///   `module`-mode `Model` + `Captured`;
/// - `import all` in `Proof` (`module` mode) is rejected by `"headers"`;
/// - private `import Proof` in `Spec` (`module` mode) fails closed;
/// - omitting `public` on `Proof.verify` in `module` mode fails
///   `"target-audit"`;
/// - forged `isModule = false` `.olean` on a `module` target fails pre-import
///   `"target-audit"` when `"isModule"` expectation is `true`; and
/// - raw `"target-export"` / `"target-audit"` requests omitting `"isModule"`
///   fail closed;
/// - a `module` Proof regenerating an identical lazy equation helper
///   (`Option.map.eq_1`) passes `"target-audit"`; and
/// - duplicate non-helper declarations across Proof modules (`Shared.dup`)
///   fail closed in `"target-audit"` (forged helper copies are covered in
///   `headers_rejects_module_system_modifiers_and_lean_lake_and_allows_no_prelude`).
#[test]
fn module_mode_targets_verify_and_enforce_boundary_invariants() {
    let make_module_fixture = |spec_src: &str, proof_src: &str| -> Fixture {
        let mut f = Fixture::new(proof_src);
        f.set(
            "Model",
            TargetRole::Model,
            "module\nprelude\npublic import Init.Data.BitVec.Basic\n\
             @[expose] public section\n\
             namespace Trusted.MirSemantics\n\
             structure Crate where\n  program : BitVec 8\n  specs : BitVec 8 → Prop\n\
             def UnitTheorem (c : Crate) : Prop := c.program.toNat = 7 ∧ c.specs c.program\n\
             end Trusted.MirSemantics\nend\n",
        );
        f.set(
            "Captured",
            TargetRole::Capture,
            "module\nprelude\npublic import Model\n\
             @[expose] public section\n\
             def Captured.program : BitVec 8 := BitVec.ofNat 8 7\nend\n",
        );
        f.set("Spec", TargetRole::Specification, spec_src);
        f.set(
            "Expected",
            TargetRole::Expected,
            "module\nprelude\npublic import Model\npublic import Captured\npublic import Spec\n\
             @[expose] public section\n\
             def Expected.claim : Prop :=\n\
               Trusted.MirSemantics.UnitTheorem (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n\
             end\n",
        );
        f
    };

    let clean_spec = "module\nprelude\npublic import Model\n\
        @[expose] public section\n\
        def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n\
        end\n";
    let clean_proof = "module\nprelude\npublic import Expected\n\
        import Init.Data.BitVec.Lemmas\n\
        private theorem helper_ok : BitVec.and (BitVec.ofNat 8 7) (BitVec.ofNat 8 7) = BitVec.ofNat 8 7 := by exact BitVec.and_self\n\
        public theorem Proof.verify : Expected.claim := And.intro rfl helper_ok\n";

    // 1. Full `module`-mode pipeline compiles and passes `"target-audit"`.
    let mod_f = make_module_fixture(clean_spec, clean_proof);
    let mut checker = mod_f.cargo_checker();
    let report = checker.run_target(&mod_f.request).unwrap();
    assert_eq!(report["replay"], true);
    assert_eq!(report["exactType"], true);
    assert_eq!(report["sorryDeclarations"], serde_json::json!([]));
    for name in ["Model", "Captured", "Spec", "Expected", "Proof"] {
        let arts = &checker.admitted().unwrap().artifacts[name];
        assert!(
            arts.olean_parts.len() == 3
                && arts.olean_parts[1].ends_with(".olean.server")
                && arts.olean_parts[2].ends_with(".olean.private"),
            "expected 3-part module artifacts for {name}, got {:?}",
            arts.olean_parts
        );
    }

    // 2. Mixed backward compatibility: `module` Model and Captured with
    //    non-`module` Spec, Expected, and Proof pass cleanly.
    let mut mixed_f = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    mixed_f.set(
        "Model",
        TargetRole::Model,
        "module\nprelude\npublic import Init.Data.BitVec.Basic\n\
         @[expose] public section\n\
         namespace Trusted.MirSemantics\n\
         structure Crate where\n  program : BitVec 8\n  specs : BitVec 8 → Prop\n\
         def UnitTheorem (c : Crate) : Prop := c.program.toNat = 7 ∧ c.specs c.program\n\
         end Trusted.MirSemantics\nend\n",
    );
    mixed_f.set(
        "Captured",
        TargetRole::Capture,
        "module\nprelude\npublic import Model\n\
         @[expose] public section\n\
         def Captured.program : BitVec 8 := BitVec.ofNat 8 7\nend\n",
    );
    let mixed_report = mixed_f.run().unwrap();
    assert_eq!(mixed_report["replay"], true);
    assert_eq!(mixed_report["exactType"], true);

    // 3. `Proof` (`module`) using `import all` is rejected in `"headers"`.
    let bad_proof_all = make_module_fixture(
        clean_spec,
        "module\nprelude\nimport all Expected\n\
         public theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    let err = bad_proof_all.run().unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (1, "headers"), "{err}");
    assert!(err.message.contains("import modifiers"), "{err}");

    // 4. `Spec` (`module`) importing a `Proof` module (`Helper`) privately
    //    is rejected fail-closed without relying on cycle detection.
    let mut bad_spec_imp_proof = make_module_fixture(
        "module\nprelude\npublic import Model\nimport Helper\n\
         @[expose] public section\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\nend\n",
        clean_proof,
    );
    bad_spec_imp_proof.set(
        "Helper",
        TargetRole::Proof,
        "module\nprelude\npublic import Init.Core\npublic theorem Helper.ok : True := True.intro\n",
    );
    let err = bad_spec_imp_proof.run().unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (1, "target-role"), "{err}");
    assert!(err.message.contains("Spec cannot import Helper"), "{err}");

    // 5. Omitting `public` on `Proof.verify` in `module` mode fails
    //    `"target-audit"`.
    let private_verify_proof = make_module_fixture(
        clean_spec,
        "module\nprelude\npublic import Expected\n\
         import Init.Data.BitVec.Lemmas\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    let err = private_verify_proof.run().unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (1, "target-audit"), "{err}");
    assert!(err.message.contains("missing target dependency Proof.verify"), "{err}");

    is_module_metadata::check_is_module_expectations(&mod_f, &mut checker);
    cross_module_imports::check_cross_module_declarations(&make_module_fixture, clean_spec);
}
