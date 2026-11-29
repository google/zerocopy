// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Lazy helper regeneration, duplicate export, and private import checks.

use super::*;

pub(super) fn check_cross_module_declarations(
    make_module_fixture: &dyn Fn(&str, &str) -> Fixture,
    clean_spec: &str,
) {
    // 8. A `module` Proof that regenerates an identical lazy equation helper
    //    passes `"target-audit"`: `Model` privately imports
    //    `Init.Control.Lawful.Instances`, so `Option.map.eq_1` is already
    //    admitted, while `Proof` imports only `Init.Data.Option.Lemmas` and
    //    regenerates `Option.map.eq_1`.
    let opt_proof = "module\nprelude\npublic import Expected\n\
        import Init.Data.BitVec.Lemmas\nimport Init.Data.Option.Lemmas\n\
        private theorem opt_eq : Option.map Nat.succ (some 1) = some 2 := by simp [Option.map]\n\
        private theorem bv_ok : BitVec.and (BitVec.ofNat 8 7) (BitVec.ofNat 8 7) = BitVec.ofNat 8 7 := by exact BitVec.and_self\n\
        public theorem Proof.verify : Expected.claim := (fun _ => And.intro rfl bv_ok) opt_eq\n";
    let mut opt_f = make_module_fixture(clean_spec, opt_proof);
    opt_f.set(
        "Model",
        TargetRole::Model,
        "module\nprelude\npublic import Init.Data.BitVec.Basic\nimport Init.Control.Lawful.Instances\n\
         @[expose] public section\n\
         namespace Trusted.MirSemantics\n\
         structure Crate where\n  program : BitVec 8\n  specs : BitVec 8 → Prop\n\
         def UnitTheorem (c : Crate) : Prop := c.program.toNat = 7 ∧ c.specs c.program\n\
         end Trusted.MirSemantics\nend\n",
    );
    let opt_report = opt_f.run().unwrap();
    assert_eq!(opt_report["replay"], true);
    assert_eq!(opt_report["exactType"], true);

    // 9. Non-helper duplicate public declarations (`HelperB` privately imported
    //    by `HelperA` vs `Proof`) still fail closed before `"target-audit"`
    //    returns a verdict (direct `"target-audit"` forged-export deduplication
    //    is pinned by `forged_dup_export` in `headers_rejects_...`).
    let mut dup_nonhelper = make_module_fixture(
        clean_spec,
        "module\nprelude\npublic import Expected\nimport HelperA\n\
         import Init.Data.BitVec.Lemmas\n\
         public def Shared.dup : Nat := 2\n\
         public theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    dup_nonhelper.set(
        "HelperB",
        TargetRole::Proof,
        "module\nprelude\npublic import Init.Core\npublic def Shared.dup : Nat := 1\n",
    );
    dup_nonhelper.set(
        "HelperA",
        TargetRole::Proof,
        "module\nprelude\npublic import Init.Core\nimport HelperB\n",
    );
    let err = dup_nonhelper.run().unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (2, "target-audit"), "{err}");
    assert!(err.message.contains("already contains 'Shared.dup'"), "{err}");

    // 10. Private imports between `module` targets pass `"target-export"` and
    //     `"target-audit"`: `Spec` privately imports a `module` `SpecHelper`,
    //     and `Proof` privately imports a `module` `ExpectedClean`. Neither
    //     helper is imported publicly anywhere, so a `level := .server`
    //     re-import rooted at `Proof` or `Spec` would need their missing `.ir`.
    let mut private_imports = make_module_fixture(
        "module\nprelude\npublic import Model\nimport SpecHelper\n\
         @[expose] public section\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n\
         end\n",
        "module\nprelude\npublic import Expected\n\
         import ExpectedClean\nimport Init.Data.BitVec.Lemmas\n\
         public theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    private_imports.set(
        "SpecHelper",
        TargetRole::Specification,
        "module\nprelude\npublic import Model\n\
         public def SpecHelper.same (p : BitVec 8) : BitVec 8 := p\n",
    );
    private_imports.set(
        "ExpectedClean",
        TargetRole::Expected,
        "module\nprelude\npublic import Init.Core\n\
         public theorem ExpectedClean.ok : True := True.intro\n",
    );
    let private_report = private_imports.run().unwrap();
    assert_eq!(private_report["replay"], true);
    assert_eq!(private_report["exactType"], true);
}
