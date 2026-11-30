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

// `"headers"` rejects every forbidden sysroot root/prefix (`Init.System`,
// `Init.Meta.*`, `Std`, `Std.Internal`, `Std.Async.*`, `Std.Http.*`),
// non-`Anneal.*` `import all` on `Init.Data.Nat.Bitwise.Basic`, `_root_`
// import escapes (`isValidSourceIdent`), and malformed `module` headers.
#[test]
fn headers_rejects_forbidden_sysroot_roots_root_escapes_and_malformed_headers() {
    use anneal_audit::InspectorRequest;

    let (d, p) = ("disallowed sysroot import", "header parser error");
    let mut f = Fixture::new(PROOF);
    for (label, hdr, want) in [
        ("init-meta", "prelude\nimport Init.Meta\n", d),
        (
            "non-theory-all",
            "module\nprelude\nimport all Init.Data.Nat.Bitwise.Basic\n",
            "import modifiers",
        ),
        ("root-escape", "prelude\nimport _root_.Model\n", "invalid identifier"),
    ] {
        f.set(
            "Spec",
            TargetRole::Specification,
            &format!("{hdr}def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n"),
        );
        let err = f.run().unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "headers"), "{label}: {err}");
        assert!(err.message.contains(want), "{label}: {err}");
    }

    let mut checker = f.checker();
    checker.tool_admission().unwrap();
    for (label, hdr, want) in [
        ("init-sys", "prelude\nimport Init.System\n", d),
        ("init-meta-sub", "prelude\nimport Init.Meta.Slicing\n", d),
        ("std", "prelude\nimport Std\n", d),
        ("std-internal", "prelude\nimport Std.Internal\n", d),
        ("std-async", "prelude\nimport Std.Async\n", d),
        ("std-async-sub", "prelude\nimport Std.Async.Timer\n", d),
        ("std-http", "prelude\nimport Std.Http\n", d),
        ("std-http-sub", "prelude\nimport Std.Http.Client\n", d),
        ("mod-std-http", "module\nprelude\npublic import Std.Http.Client\n", d),
        ("mod-pub-all", "module\nprelude\npublic import all Init.Data.Nat.Bitwise.Basic\n", p),
        ("mod-pub-root", "module\nprelude\npublic import _root_.Model\n", "invalid identifier"),
        ("mod-dangling", "module\nprelude\nimport\n", p),
        ("mod-dangling-pub", "module\nprelude\npublic import\n", p),
        ("mod-swapped-pub", "module\nprelude\nimport public Model\n", p),
        ("mod-numeric", "module\nprelude\nimport 123\n", p),
    ] {
        let path = f.root.join(format!("hdr_{label}.lean"));
        fs::write(&path, format!("{hdr}def Spec.specs : Prop := True\n")).unwrap();
        let err = checker
            .inspect(InspectorRequest::Headers { sources: vec![("Spec".into(), path)] })
            .unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "headers"), "{label}: {err}");
        assert!(err.message.contains(want), "{label}: {err}");
    }
}

// `module` mode without `prelude` passes end-to-end in unpinned mode
// (exercising `allowModule` on synthetic non-exported `Init` edges), while
// pinned mode, `Mathlib.*`, and missing `public import` targets fail closed.
#[test]
fn module_headers_without_prelude_and_missing_or_foreign_imports() {
    let mut f = Fixture::new(
        "module\npublic import Expected\n\
         public theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    f.set("Model", TargetRole::Model, "module\nprelude\npublic import Init.Data.BitVec.Basic\n@[expose] public section\nnamespace Trusted.MirSemantics\nstructure Crate where\n  program : BitVec 8\n  specs : BitVec 8 → Prop\ndef UnitTheorem (c : Crate) : Prop := c.program.toNat = 7 ∧ c.specs c.program\nend Trusted.MirSemantics\nend\n");
    f.set("Captured", TargetRole::Capture, "module\nprelude\npublic import Model\n@[expose] public section\ndef Captured.program : BitVec 8 := BitVec.ofNat 8 7\nend\n");
    f.set("Spec", TargetRole::Specification, "module\npublic import Model\n@[expose] public section\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\nend\n");
    f.set("Expected", TargetRole::Expected, "module\nprelude\npublic import Model\npublic import Captured\npublic import Spec\n@[expose] public section\ndef Expected.claim : Prop := Trusted.MirSemantics.UnitTheorem (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\nend\n");
    let mut unpinned = f.cargo_checker();
    unpinned.set_allow_unpinned_lean(true);
    let report = unpinned.run_target(&f.request).unwrap();
    assert_eq!((&report["replay"], &report["exactType"]), (&Json::Bool(true), &Json::Bool(true)));
    assert_eq!(report["sorryDeclarations"], serde_json::json!([]));

    let pinned_err = f.run().unwrap_err();
    assert_eq!((pinned_err.code, pinned_err.phase.as_str()), (1, "target-import"), "{pinned_err}");
    assert!(pinned_err.message.contains("unsupported import Init in Proof"), "{pinned_err}");

    f.set("Proof", TargetRole::Proof, "module\nprelude\npublic import Expected\npublic theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n");
    for (label, imp) in [("mathlib", "Mathlib.Tactic"), ("missing", "Missing.TargetDep")] {
        f.set("Spec", TargetRole::Specification, &format!("module\nprelude\npublic import Model\npublic import {imp}\n@[expose] public section\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\nend\n"));
        let err = f.run().unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "target-import"), "{label}: {err}");
        assert!(
            err.message.contains(&format!("unsupported import {imp} in Spec")),
            "{label}: {err}"
        );
    }
}

// Verifies `InspectorRequest::Headers` JSON output (`module`, `isModule`,
// `imports`, and missing-file operational failure) and `SpecPreflight.lean`
// `"headers"` parity (including the `Anneal.*` `import all` exception).
#[test]
fn headers_json_contract_and_spec_preflight_parity() {
    use anneal_audit::InspectorRequest;

    let f = Fixture::new(PROOF);
    with_spec_preflight(&f);
    let mut checker = f.checker();
    checker.tool_admission().unwrap();
    let (mod_p, leg_p, nop_p, ann_p) = (
        f.root.join("HdrMod.lean"),
        f.root.join("HdrLeg.lean"),
        f.root.join("HdrNoP.lean"),
        f.root.join("HdrAnneal.lean"),
    );
    fs::write(&mod_p, "module\nprelude\npublic import Model\nimport Helper\n").unwrap();
    fs::write(&leg_p, "prelude\nimport Model\n").unwrap();
    fs::write(&nop_p, "module\npublic import Model\n").unwrap();
    fs::write(&ann_p, "module\nprelude\nimport all Init.Data.Nat.Bitwise.Basic\n").unwrap();

    let srcs = vec![("HdrMod".into(), mod_p), ("HdrLeg".into(), leg_p), ("HdrNoP".into(), nop_p)];
    let json = checker.inspect(InspectorRequest::Headers { sources: srcs }).unwrap();
    let hdrs = json["headers"].as_array().unwrap();
    let imps = hdrs[0]["imports"].as_array().unwrap();
    assert_eq!(
        (hdrs.len(), hdrs[0]["module"].as_str(), hdrs[0]["isModule"].as_bool()),
        (3, Some("HdrMod"), Some(true))
    );
    assert_eq!(
        (
            hdrs[1]["module"].as_str(),
            hdrs[1]["isModule"].as_bool(),
            hdrs[2]["imports"].as_array().unwrap().len()
        ),
        (Some("HdrLeg"), Some(false), 3)
    );
    assert_eq!(
        (
            imps.len(),
            imps[0]["module"].as_str(),
            imps[0]["isExported"].as_bool(),
            imps[1]["module"].as_str(),
            imps[1]["isExported"].as_bool()
        ),
        (2, Some("Model"), Some(true), Some("Helper"), Some(false))
    );

    let miss_src = vec![("Missing".into(), f.root.join("no_such.lean"))];
    let miss_err = checker.inspect(InspectorRequest::Headers { sources: miss_src }).unwrap_err();
    assert_eq!((miss_err.code, miss_err.phase.as_str()), (2, "headers"), "{miss_err}");

    let sysroot_lit =
        serde_json::to_string(&checker.admitted().unwrap().prefix.to_string_lossy().into_owned())
            .unwrap();
    let mut sp_probe = fs::read_to_string(f.root.join("trusted/audit/SpecPreflight.lean")).unwrap();
    let mut cases = Vec::new();
    for (tag, src, want) in [
        ("sp-meta", "prelude\nimport Init.Meta.Slicing\n", "disallowed sysroot import"),
        ("sp-async", "prelude\nimport Std.Async.Timer\n", "disallowed sysroot import"),
        ("sp-http", "prelude\nimport Std.Http\n", "disallowed sysroot import"),
        ("sp-std", "prelude\nimport Std\n", "disallowed sysroot import"),
        ("sp-all", "module\nprelude\nimport all Init.Data.Nat.Bitwise.Basic\n", "import modifiers"),
        ("sp-root", "prelude\nimport _root_.Model\n", "invalid identifier"),
        ("sp-err", "module\nprelude\nimport\n", "header parser error"),
    ] {
        let p = f.root.join(format!("{tag}.lean"));
        fs::write(&p, src).unwrap();
        let lit = serde_json::to_string(&p.to_string_lossy().into_owned()).unwrap();
        cases.push(format!("({tag:?}, {lit}, {want:?})"));
    }
    let ann_lit = serde_json::to_string(&ann_p.to_string_lossy().into_owned()).unwrap();
    sp_probe.push_str(&format!(
        "\n#eval do\n  SpecPreflight.initHermeticSearchPath {sysroot_lit}\n  \
           let ok ← SpecPreflight.inspectHeader `Anneal.NatBitwise {ann_lit}\n  \
           let .ok true := ok.getObjValAs? Bool \"isModule\" | throw <| IO.userError \"sp-ok\"\n  \
           for (t, p, w) in #[{}] do\n    \
             let rej ← try discard <| SpecPreflight.inspectHeader `Spec p; pure false catch e =>\n      \
               pure (e.toString.startsWith \"policy:\" && (e.toString.splitOn w).length > 1)\n    \
             unless rej do throw <| IO.userError s!\"{{t}} unexpectedly accepted\"\n",
        cases.join(", ")
    ));
    let sp_probe_p = checker.stage().join("SpecPreflightHeadersProbe.lean");
    fs::write(&sp_probe_p, sp_probe).unwrap();
    checker.process("sp-headers-unit", &[sp_probe_p.to_string_lossy().into_owned()]).unwrap();
}
