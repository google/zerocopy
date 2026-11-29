// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Compiler metadata overrides (`extern`, `csimp`, `export`, `init`,
//! and `builtin_init`).

use super::*;

/// Authored extern and csimp metadata, including a scoped csimp entry, is
/// refused on a logically reached helper. Each alternative root reaches only
/// its own helper through `have`, so the selected clean root is accepted.
#[test]
fn rejects_authored_extern_and_csimp_metadata() {
    let f = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         @[extern \"anneal_audit_extern_helper\"] def externHelper (n : Nat) : Nat := n\n\
         def globalSlow (n : Nat) : Nat := n\n\
         def globalFast (n : Nat) : Nat := n\n\
         @[csimp] theorem globalSlow_eq : @globalSlow = @globalFast := rfl\n\
         def scopedSlow (n : Nat) : Nat := n\n\
         def scopedFast (n : Nat) : Nat := n\n\
         namespace Replacement\n\
         @[scoped csimp] theorem scopedSlow_eq : @scopedSlow = @scopedFast := rfl\n\
         end Replacement\n\
         theorem Proof.verify : Expected.claim := by exact And.intro rfl BitVec.and_self\n\
         theorem Proof.usesExtern : Expected.claim := And.intro rfl (by have h : externHelper = externHelper := rfl; exact BitVec.and_self)\n\
         theorem Proof.usesGlobalCsimp : Expected.claim := And.intro rfl (by have h : globalSlow = globalSlow := rfl; exact BitVec.and_self)\n\
         theorem Proof.usesScopedCsimp : Expected.claim := And.intro rfl (by have h : scopedSlow = scopedSlow := rfl; exact BitVec.and_self)\n",
    );
    let mut checker = f.accepted_checker();
    for (theorem, text) in [
        (
            "Proof.usesExtern",
            "unchecked compiler override on logical dependency externHelper",
        ),
        (
            "Proof.usesGlobalCsimp",
            "authored compiler replacement on logical dependency globalSlow",
        ),
        (
            "Proof.usesScopedCsimp",
            "authored compiler replacement on logical dependency scopedSlow",
        ),
    ] {
        let mut request = f.request.clone();
        request.theorem_name = theorem.into();
        reject_inspected(&mut checker, request, text);
    }
}

/// Authored `@[export]`, `@[init]`, and `@[builtin_init]` hooks in `Proof` or
/// non-`Proof` target modules are refused even when logically unreached, while
/// legitimate baseline `Init` `@[init]`/`@[export]` entries remain accepted.
#[test]
fn rejects_authored_export_init_and_builtin_init_metadata() {
    // 1. Pinned `Fixture`: unreached `@[export]` in `Proof` fails closed
    //    through `"target-export"` -> `"target-audit"`.
    Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         @[export anneal_audit_export_helper] def exportHelper (n : Nat) : Nat := n\n\
         theorem Proof.verify : Expected.claim := by exact And.intro rfl BitVec.and_self\n",
    )
    .reject_audit("unchecked compiler export override on exportHelper");

    // 2. Unpinned target mode: baseline `Init.Data.Random` (`@[init]` on
    //    `IO.stdGenRef`, plus `Init.Prelude` `@[export]`) stays accepted,
    //    while authored `@[init]` and `@[builtin_init]` in unreached `Proof`
    //    or non-`Proof` target modules (`Spec`/`Captured`) fail closed.
    let mut f_ok = Fixture::new(
        "import Expected\nimport Init.Data.Random\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    let clean_spec = "import Model\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n";
    f_ok.set("Spec", TargetRole::Specification, clean_spec);
    let mut chk = cargo_anneal::Checker::new(&f_ok.root, None).unwrap();
    chk.set_allow_unpinned_lean(true);
    let report = chk.run_target(&f_ok.request).unwrap();
    assert_eq!(report["replay"], true);
    assert_eq!(report["exactType"], true);

    let recompile_and_inspect = |chk: &mut cargo_anneal::Checker,
                                 f: &mut Fixture,
                                 role: TargetRole,
                                 mod_name: &str,
                                 src: &str|
     -> Failure {
        f.set(mod_name, role, src);
        let m = f.request.modules.iter().find(|x| x.module == mod_name).unwrap();
        let staged_src = chk.stage().join("ro").join(format!("{mod_name}.lean"));
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(&staged_src, fs::Permissions::from_mode(0o600));
        }
        fs::copy(&m.source, &staged_src).unwrap();
        let hdr_json = chk.inspect_headers(&[(mod_name.to_string(), staged_src.clone())]).unwrap();
        let hdrs: cargo_anneal::PreflightResult = serde_json::from_value(hdr_json).unwrap();
        let header = hdrs.headers.into_iter().next().unwrap();
        let dest_olean = chk.stage().join("lib").join(format!("{mod_name}.olean"));
        if dest_olean.exists() {
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                let _ = fs::set_permissions(&dest_olean, fs::Permissions::from_mode(0o600));
            }
        }
        chk.compile_lean_module(
            mod_name,
            &staged_src,
            header.imports,
            header.is_module,
            "lib",
            false,
            true,
        )
        .unwrap();
        chk.inspect_target(&f.request).unwrap_err()
    };

    for (label, proof_decl, expected) in [
        (
            "proof-init",
            "@[init] def initHelper : IO Unit := pure ()\n",
            "unchecked compiler init override on initHelper",
        ),
        (
            "proof-builtin-init",
            "@[builtin_init] def builtinInitHelper : IO Unit := pure ()\n",
            "unchecked compiler builtin_init override on builtinInitHelper",
        ),
    ] {
        let proof_src = format!(
            "import Expected\n{proof_decl}\
             theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n"
        );
        let err =
            recompile_and_inspect(&mut chk, &mut f_ok, TargetRole::Proof, "Proof", &proof_src);
        assert_eq!((err.code, err.phase.as_str()), (1, "target-audit"), "{label}: {err}");
        assert!(err.message.contains(expected), "{label}: {err}");
    }
    // Restore clean `Proof` (and re-run headers-matched `Spec` / `Captured`)
    // before testing non-`Proof` target modules.
    f_ok.set(
        "Proof",
        TargetRole::Proof,
        "import Expected\ntheorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    chk.set_allow_unpinned_lean(true);
    chk.run_target(&f_ok.request).unwrap();

    // 3. Direct non-`Proof` target module check (`Spec` for `@[export]`,
    //    `Captured` for `@[init]` / `@[builtin_init]`) bypassing preflight.
    let err_spec_export = recompile_and_inspect(
        &mut chk,
        &mut f_ok,
        TargetRole::Specification,
        "Spec",
        "import Model\n\
         @[export anneal_spec_export] def Spec.badExport (n : Nat) : Nat := n\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    );
    assert_eq!(
        (err_spec_export.code, err_spec_export.phase.as_str()),
        (1, "target-audit"),
        "spec-export: {err_spec_export}"
    );
    assert!(
        err_spec_export
            .message
            .contains("unchecked compiler export override on Spec.badExport in Spec"),
        "spec-export: {err_spec_export}"
    );
    f_ok.set("Spec", TargetRole::Specification, clean_spec);
    chk.run_target(&f_ok.request).unwrap();

    for (label, decl, expected) in [
        (
            "capture-init",
            "@[init] def Captured.badInit : IO Unit := pure ()\n",
            "unchecked compiler init override on Captured.badInit in Captured",
        ),
        (
            "capture-builtin-init",
            "@[builtin_init] def Captured.badBuiltinInit : IO Unit := pure ()\n",
            "unchecked compiler builtin_init override on Captured.badBuiltinInit in Captured",
        ),
    ] {
        let cap_src =
            format!("import Model\n{decl}def Captured.program : BitVec 8 := BitVec.ofNat 8 7\n");
        let err =
            recompile_and_inspect(&mut chk, &mut f_ok, TargetRole::Capture, "Captured", &cap_src);
        assert_eq!((err.code, err.phase.as_str()), (1, "target-audit"), "{label}: {err}");
        assert!(err.message.contains(expected), "{label}: {err}");
    }
}
