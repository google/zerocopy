// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Module header admission: module-system modifiers, Lean and Lake
//! imports, and files without `prelude`.

use super::*;

/// `"headers"` admits Lean 4 module-system headers (`module`, `public import`)
/// while rejecting `import all`, `meta import`, non-module import modifiers,
/// and `Lean.*`/`Lake.*` imports with exit code 1, and accepts omitted
/// `prelude` (synthetic non-meta + meta `Init` pair) in unpinned mode.
#[test]
fn headers_rejects_module_system_modifiers_and_lean_lake_and_allows_no_prelude() {
    for (label, header, expected) in [
        ("module-import-all", "module\nprelude\nimport all Model\n", "import modifiers"),
        (
            "module-meta-import",
            "module\nprelude\nmeta import Model\n",
            "unsupported syntax kind Lean.Parser.Module.meta",
        ),
        (
            "module-lean-import",
            "module\nprelude\npublic import Lean.Elab\nimport Model\n",
            "disallowed sysroot import",
        ),
        ("import-all", "prelude\nimport all Model\n", "header parser error"),
        ("public-import", "prelude\npublic import Model\n", "header parser error"),
        ("meta-import", "prelude\nmeta import Model\n", "header parser error"),
        ("lean-import", "prelude\nimport Lean.Elab\nimport Model\n", "disallowed sysroot import"),
        ("lake-import", "prelude\nimport Lake.Build\nimport Model\n", "disallowed sysroot import"),
    ] {
        let mut f = Fixture::new(PROOF);
        f.set(
            "Spec",
            TargetRole::Specification,
            &format!("{header}def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n"),
        );
        let err = f.run().unwrap_err();
        assert_eq!(err.code, 1, "{label}: {err}");
        assert_eq!(err.phase, "headers", "{label}: {err}");
        assert!(err.message.contains(expected), "{label}: {err}");
    }

    import_probe::probe_validate_target_imports();

    // Unpinned mode: omitting `prelude` produces Lean 4's synthetic
    // `Init(isMeta = false)` + `Init(isMeta = true)` pair and must pass
    // `"headers"`, `"spec-preflight"`, and `"target-audit"` end-to-end.
    let mut f = Fixture::new(
        "import Expected\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    f.set(
        "Spec",
        TargetRole::Specification,
        "import Model\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    );
    let mut checker = f.cargo_checker();
    checker.set_allow_unpinned_lean(true);
    let report = checker.run_target(&f.request).unwrap();
    assert_eq!(report["replay"], true);
    assert_eq!(report["exactType"], true);
    assert_eq!(report["sorryDeclarations"], serde_json::json!([]));
}

#[path = "module_headers/import_probe.rs"]
mod import_probe;
