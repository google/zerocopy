// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `System.Platform.numBits` admission, `spec_declared_consts` escapes,
//! and `namespace Trusted` checks on Lean `v4.35.0`.

use super::*;

pub(super) fn run() {
    let Some(lean) = require_or_skip_v435_lean(
        "ndjson_comparator_admits_system_platform_and_blocks_namespace_escapes_on_v435",
    ) else {
        return;
    };
    let mut checker = new_v435_checker(&lean);

    // 1. Real `System.Platform.numBits` (referencing `Init.Prelude`
    // `opaque` `System.Platform.getNumBits`) in `Spec.lean` passes on v4.35.0
    // and records `"Init.Prelude"` provenance in `specificationClosure` and
    // `moduleIdentities`.
    let platform_spec = SCALAR_SPEC.replace(
        "⟨fun _ _ => True, returnsZero⟩",
        "⟨fun _ _ => System.Platform.numBits = 64 ∨ System.Platform.numBits = 32, returnsZero⟩",
    );
    assert!(platform_spec.contains("System.Platform.numBits"));
    {
        let tmp = TempDir::new().unwrap();
        let req = build_scalar_target_request(tmp.path(), &platform_spec, SCALAR_PROOF, false);
        let rep = checker
            .run_target(&req)
            .expect("System.Platform.numBits in Spec must pass on v4.35.0");
        assert_eq!(rep["auditMode"], json!("ndjson_comparator"));
        assert!(
            rep["moduleIdentities"].get("Init.Prelude").is_some(),
            "Init.Prelude provenance must appear in moduleIdentities: {}",
            rep["moduleIdentities"]
        );
        assert!(
            rep["specificationClosure"]
                .as_array()
                .expect("specificationClosure array")
                .iter()
                .any(|e| {
                    e["name"] == "System.Platform.getNumBits" && e["module"] == "Init.Prelude"
                }),
            "System.Platform.getNumBits must be attributed to Init.Prelude in specificationClosure: {}",
            rep["specificationClosure"]
        );
    }

    // 2. Unused `Spec` helper in a custom namespace referencing `runST`
    // (whose type transitively depends on `ST`) passes `SpecPreflight` and
    // fails closed in Action 5c via `spec_declared_consts` even though
    // `Spec.specs` does not use it; `System.FilePath` is blocked earlier in
    // `SpecPreflight`.
    let unused_sys_spec = SCALAR_SPEC.replace(
        "end Spec",
        "end Spec\nnamespace Contract\ndef unusedPath : System.FilePath := ⟨\"/etc/passwd\"⟩\nend Contract\nnamespace Spec\nend Spec",
    );
    {
        let tmp = TempDir::new().unwrap();
        let req = build_scalar_target_request(tmp.path(), &unused_sys_spec, SCALAR_PROOF, false);
        let err = checker.run_target(&req).unwrap_err();
        assert_eq!(err.code, 1, "unused Contract.unusedPath must fail with code 1: {err}");
        assert_eq!(err.phase, "spec-preflight", "{err}");
        assert!(err.message.contains("System.FilePath"), "{err}");
    }
    let unused_st_spec = SCALAR_SPEC
        .replace(
            "import Trusted.MirSemantics\n",
            "import Trusted.MirSemantics\npublic import Init.Control.StateRef\n",
        )
        .replace(
            "end Spec",
            "end Spec\nnamespace Contract\ndef unusedStHelper : Nat := runST (fun _ => pure 0)\nend Contract\nnamespace Spec\nend Spec",
        );
    {
        let tmp = TempDir::new().unwrap();
        let req = build_scalar_target_request(tmp.path(), &unused_st_spec, SCALAR_PROOF, false);
        let err = checker.run_target(&req).unwrap_err();
        assert_eq!(err.code, 1, "unused Contract.unusedStHelper must fail with code 1: {err}");
        assert_eq!(err.phase, "ndjson-comparator", "{err}");
        assert!(err.message.contains("ST"), "{err}");
    }

    // 2b. An unreferenced anonymous instance (whose name only elaboration
    // generates) calling `runST` is attributed to `Spec` by the
    // `"target-consts"` module index and fails closed in Action 5c.
    let anon_instance_spec = SCALAR_SPEC
        .replace(
            "import Trusted.MirSemantics\n",
            "import Trusted.MirSemantics\npublic import Init.Control.StateRef\n",
        )
        .replace(
            "end Spec",
            "end Spec\nnamespace Contract\nstructure Box where\n  n : Nat\ninstance : Inhabited Box := ⟨⟨runST (fun _ => pure 0)⟩⟩\nend Contract\nnamespace Spec\nend Spec",
        );
    {
        let tmp = TempDir::new().unwrap();
        let req = build_scalar_target_request(tmp.path(), &anon_instance_spec, SCALAR_PROOF, false);
        let err = checker.run_target(&req).unwrap_err();
        assert_eq!(err.code, 1, "anonymous runST instance must fail with code 1: {err}");
        assert_eq!(err.phase, "ndjson-comparator", "{err}");
        assert!(err.message.contains("ST"), "{err}");
    }

    // 2c. Compiler-generated specification constants (structure
    // constructors/projections, `deriving` instances, named and anonymous
    // instances, `where` and `let rec` auxiliaries) are exported and checked
    // without false rejections.
    let generated_spec = SCALAR_SPEC.replace(
        "end Spec",
        "structure Pair where\n  a : Nat\n  b : Nat\nderiving BEq, Repr, Inhabited\n\
         instance : Add Pair := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩\n\
         def sumTo (n : Nat) : Nat := go n 0\nwhere\n  go : Nat → Nat → Nat\n    | 0, acc => acc\n    | k + 1, acc => go k (acc + k + 1)\n\
         def twice (n : Nat) : Nat :=\n  let rec loop : Nat → Nat\n    | 0 => 0\n    | k + 1 => loop k + 2\n  loop n\n\
         end Spec",
    );
    {
        let tmp = TempDir::new().unwrap();
        let req = build_scalar_target_request(tmp.path(), &generated_spec, SCALAR_PROOF, false);
        let rep = checker
            .run_target(&req)
            .expect("generated specification constants must pass on v4.35.0");
        assert_eq!(rep["auditMode"], json!("ndjson_comparator"));
    }

    // 3. `namespace Trusted` in `Spec.lean` fails closed in `SpecPreflight`.
    let trusted_ns_spec = SCALAR_SPEC.replace(
        "end Spec",
        "end Spec\nnamespace Trusted\ndef hijack : Nat := 0\nend Trusted\nnamespace Spec\nend Spec",
    );
    {
        let tmp = TempDir::new().unwrap();
        let req = build_scalar_target_request(tmp.path(), &trusted_ns_spec, SCALAR_PROOF, false);
        let err = checker.run_target(&req).unwrap_err();
        assert_eq!(err.code, 1, "namespace Trusted in Spec must fail with code 1: {err}");
        assert_eq!(err.phase, "spec-preflight", "{err}");
        assert!(err.message.contains("Trusted"), "{err}");
    }
}
