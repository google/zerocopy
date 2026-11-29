// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Standalone compilation and axiom audit for `Anneal.PureLift.CppBridge`.

use super::*;

pub(super) fn cpp_bridge_compiles_without_partial_or_unsafe_rec() {
    let checkout = repo_root();
    let lean = anneal_testkit::toolchain::default_lean_path().expect("resolve pinned lean");
    let prefix = anneal_testkit::toolchain::lean_prefix(&lean).expect("lean --print-prefix");
    let tmp = tempfile::tempdir().unwrap();
    let src = tmp.path().join("src");
    let lib = tmp.path().join("lib");
    fs::create_dir_all(&lib).unwrap();
    let modules = copy_import_closure(&checkout, &src, &["Anneal.PureLift.CppBridge"]);
    let deps: BTreeMap<&str, Vec<String>> = modules
        .iter()
        .map(|m| {
            let rel = repo_module_path(m).unwrap();
            let imports = header_imports(&fs::read_to_string(src.join(rel)).unwrap());
            (m.as_str(), imports.into_iter().filter(|d| modules.contains(d)).collect())
        })
        .collect();
    let lean_path = env::join_paths([lib.as_path(), prefix.join("lib/lean").as_path()]).unwrap();
    let mut done = BTreeSet::new();
    while done.len() < modules.len() {
        let ready: Vec<&str> = deps
            .iter()
            .filter(|(m, ds)| !done.contains(**m) && ds.iter().all(|d| done.contains(d.as_str())))
            .map(|(m, _)| *m)
            .collect();
        assert!(!ready.is_empty(), "import cycle among {modules:?}");
        for m in ready {
            let rel = repo_module_path(m).unwrap();
            let root = src.join(if m.starts_with("Trusted") { "trusted/lean" } else { "theory" });
            let olean = lib.join(m.replace('.', "/")).with_extension("olean");
            fs::create_dir_all(olean.parent().unwrap()).unwrap();
            let output = Command::new(&lean)
                .env("LEAN_PATH", &lean_path)
                .args(["-j1", "-DElab.async=false", "-Ddebug.skipKernelTC=false", "-R"])
                .arg(&root)
                .arg("-o")
                .arg(&olean)
                .arg(src.join(rel))
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "compiling {m} failed:\n{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
            done.insert(m.to_string());
        }
    }
    let bridge = lib.join("Anneal/PureLift/CppBridge.olean").to_string_lossy().into_owned();
    let script = tmp.path().join("CheckCppBridge.lean");
    fs::write(
        &script,
        format!(
            "import Anneal.PureLift.CppBridge\n\
             {}\n\
             open Lean Elab Command in\n\
             run_cmd do\n\
               let (data, _) ← readModuleData (System.FilePath.mk {bridge:?})\n\
               let allowed := #[``propext, ``Quot.sound, ``Classical.choice]\n\
               for ci in data.constants do\n\
                 for ax in (← collectAxioms ci.name) do\n\
                   unless allowed.contains ax do\n\
                     throwError \"unexpected axiom {{ax}} in {{ci.name}}\"\n",
            olean_check_script(&[(
                bridge.clone(),
                vec![
                    "Anneal.PureLift.CppBridge.cppExec_of_execStepPred",
                    "Anneal.PureLift.CppBridge.execStepPred_of_cppReaches",
                    "Anneal.PureLift.CppBridge.cppFaultsUB_of_execStepPred",
                    "Anneal.PureLift.CppBridge.evalExpr_readDeref",
                    "Anneal.PureLift.CppBridge.evalStep_ret",
                ],
            )]),
        ),
    )
    .unwrap();
    let output = Command::new(&lean)
        .env("LEAN_PATH", &lean_path)
        .env("LEAN_SYSROOT", &prefix)
        .args(["-j1", "--run"])
        .arg(&script)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "CppBridge olean check failed:\n{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    // Negative: omitting `littleEndian`, `CppFieldDecl.isConst`, or
    // `CppLocalDecl.isConst` fails Lean elaboration (zero unsafe defaults).
    let ast_lib = lib.join("Trusted/CppAst.olean");
    assert!(ast_lib.exists(), "missing compiled {}", ast_lib.display());
    let missing_field_cases = [
        (
            "omit_little_endian.lean",
            "littleEndian",
            "import Trusted.CppAst\n\
             def bad : Trusted.CppAst.CppLangPolicy := {\n  \
               pointerWidthBits := 64,\n  \
               charIsSigned := true,\n  \
               strictAliasing := false,\n  \
               signedOverflow := .isoUB,\n  \
               exceptionsOff := true\n\
             }\n",
        ),
        (
            "omit_field_is_const.lean",
            "isConst",
            "import Trusted.CppAst\n\
             def bad : Trusted.CppAst.CppFieldDecl := {\n  \
               name := \"x\",\n  \
               offsetBits := 0,\n  \
               bitWidth := none,\n  \
               ty := .bool\n\
             }\n",
        ),
        (
            "omit_local_is_const.lean",
            "isConst",
            "import Trusted.CppAst\n\
             def bad : Trusted.CppAst.CppLocalDecl := {\n  \
               ty := .bool,\n  \
               isParam := false\n\
             }\n",
        ),
    ];
    for (fname, expected_field, body) in missing_field_cases {
        let p = tmp.path().join(fname);
        fs::write(&p, body).unwrap();
        let neg = Command::new(&lean)
            .env("LEAN_PATH", &lean_path)
            .env("LEAN_SYSROOT", &prefix)
            .args(["-j1"])
            .arg(&p)
            .output()
            .unwrap();
        let diag = format!(
            "{}{}",
            String::from_utf8_lossy(&neg.stdout),
            String::from_utf8_lossy(&neg.stderr)
        );
        assert!(
            !neg.status.success() && diag.contains(expected_field),
            "expected Lean to reject missing `{expected_field}` in {fname}, got:\n{diag}"
        );
    }
}
