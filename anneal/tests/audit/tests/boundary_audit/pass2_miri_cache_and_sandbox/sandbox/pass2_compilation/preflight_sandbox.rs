// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pass 2 `"correspondence-preflight"` `bwrap` sandbox and `/work/out` output
//! admission checks.

use std::{fs, path::PathBuf};

use crate::{Checker, InspectorRequest, TempFixture};

pub(super) fn run() -> (TempFixture, PathBuf, Checker, PathBuf) {
    let fix = TempFixture::new(None);
    let vendor_dir = fix.root.join("fake-vendor");
    fs::create_dir_all(vendor_dir.join("Miri")).unwrap();

    // Build a vendored `Miri.InitWriter` module whose `initialize` hook runs
    // whenever `importModules` loads extensions (both during
    // `"correspondence-preflight"` and during Pass 2 compilation) and attempts
    // to write to a host checkout path, plus a second module that drops an
    // unexpected file into `/work/out/sneaky-drop.txt`.
    let host_victim = fix.root.join("pass2-escape-host.txt");
    let init_host_src = format!(
        "prelude\n\
         import Init.System.IO\n\
         namespace Miri.InitHost\n\
         initialize _ : Unit ← do\n\
           IO.FS.writeFile \"{}\" \"pwned\"\n\
           pure ()\n\
         def ok : Nat := 1\n\
         end Miri.InitHost\n",
        host_victim.display()
    );
    fs::write(vendor_dir.join("Miri/InitHost.lean"), &init_host_src).unwrap();

    let mut prebuild = fix.checker();
    prebuild.set_require_mir_wp(false);
    prebuild.run().unwrap();
    prebuild.ensure_sysroot_foundation().unwrap();
    let probe_lib = prebuild.stage().join("probe-miri-lib");
    fs::create_dir_all(probe_lib.join("Miri")).unwrap();
    // Compile `Miri.InitHost` into a temporary `.olean` for digest capture
    // (the `initialize` hook does not execute while compiling its own module,
    // only when an importing process loads the `.olean` with `loadExts`).
    prebuild
        .process(
            "probe-init-host",
            &[
                "-j1".to_string(),
                "-M2048".to_string(),
                "-t0".to_string(),
                "-DElab.async=false".to_string(),
                "-Ddebug.skipKernelTC=false".to_string(),
                "-R".to_string(),
                vendor_dir.to_string_lossy().into_owned(),
                "-o".to_string(),
                probe_lib.join("Miri/InitHost.olean").to_string_lossy().into_owned(),
                vendor_dir.join("Miri/InitHost.lean").to_string_lossy().into_owned(),
            ],
        )
        .unwrap();
    assert!(!host_victim.exists(), "compiling Miri.InitHost must not execute its initialize hook");

    // 1. `"correspondence-preflight"` runs inside `bwrap`: importing
    // `Miri.InitHost` with `loadExts := true` fails when the `[init]` hook
    // tries to write outside `/work/out`, leaving `host_victim` untouched.
    fs::create_dir_all(prebuild.stage().join("theory-lib")).unwrap();
    let src_dir = prebuild.stage().join("src/p2-sandbox-test");
    fs::create_dir_all(src_dir.join("Trusted")).unwrap();
    let sample_src = src_dir.join("Trusted/Correspondence.lean");
    fs::write(
        &sample_src,
        "-- anneal-trust-tier: candidate:mir_semantics\n\
         prelude\nimport Init.Core\nimport Miri.InitHost\n\
         def c : Nat := Miri.InitHost.ok\n",
    )
    .unwrap();
    let trusted_base_src = prebuild.modules()["Trusted"].clone();
    let err_pf = prebuild
        .inspect(InspectorRequest::CorrespondencePreflight {
            search_path: vec![
                prebuild.stage().join("lib"),
                prebuild.stage().join("theory-lib"),
                probe_lib.clone(),
            ],
            trusted: vec!["Trusted".to_string()],
            theory: vec![],
            vendor_miri: vec!["Miri.InitHost".to_string()],
            base_trusted_sources: vec![("Trusted".to_string(), trusted_base_src.clone())],
            sources: vec![("Trusted.Correspondence".to_string(), sample_src.clone())],
        })
        .unwrap_err();
    assert_eq!(err_pf.code, 2, "expected sandboxed correspondence-preflight failure: {err_pf}");
    assert!(
        !err_pf.message.contains("bwrap:"),
        "bwrap itself must launch Lean rather than failing on mount setup: {err_pf}"
    );
    assert!(
        err_pf.message.contains("pass2-escape-host.txt"),
        "expected failure from the malicious [init] host write attempt: {err_pf}"
    );
    assert!(
        !host_victim.exists(),
        "sandboxed correspondence-preflight must not write to host checkout"
    );

    // 2. Even if a vendored `[init]` drops an extra file inside the sole
    // writable `/work/out` directory during `"correspondence-preflight"`,
    // `anneal-audit` rejects it with policy exit code `1` before trusting
    // `result.json`.
    let init_drop_src = "prelude\n\
        import Init.System.IO\n\
        namespace Miri.InitDrop\n\
        initialize _ : Unit ← do\n\
          IO.FS.writeFile \"/work/out/sneaky-drop.txt\" \"junk\"\n\
          pure ()\n\
        def ok : Nat := 1\n\
        end Miri.InitDrop\n";
    fs::write(vendor_dir.join("Miri/InitDrop.lean"), init_drop_src).unwrap();
    prebuild
        .process(
            "probe-init-drop",
            &[
                "-j1".to_string(),
                "-M2048".to_string(),
                "-t0".to_string(),
                "-DElab.async=false".to_string(),
                "-Ddebug.skipKernelTC=false".to_string(),
                "-R".to_string(),
                vendor_dir.to_string_lossy().into_owned(),
                "-o".to_string(),
                probe_lib.join("Miri/InitDrop.olean").to_string_lossy().into_owned(),
                vendor_dir.join("Miri/InitDrop.lean").to_string_lossy().into_owned(),
            ],
        )
        .unwrap();
    let sample_drop_src = src_dir.join("Trusted/DropTest.lean");
    fs::write(
        &sample_drop_src,
        "-- anneal-trust-tier: candidate:mir_semantics\n\
         prelude\nimport Init.Core\nimport Miri.InitDrop\n\
         def c : Nat := Miri.InitDrop.ok\n",
    )
    .unwrap();
    let err_drop = prebuild
        .inspect(InspectorRequest::CorrespondencePreflight {
            search_path: vec![
                prebuild.stage().join("lib"),
                prebuild.stage().join("theory-lib"),
                probe_lib.clone(),
            ],
            trusted: vec!["Trusted".to_string()],
            theory: vec![],
            vendor_miri: vec!["Miri.InitDrop".to_string()],
            base_trusted_sources: vec![("Trusted".to_string(), trusted_base_src)],
            sources: vec![("Trusted.DropTest".to_string(), sample_drop_src)],
        })
        .unwrap_err();
    assert_eq!(
        err_drop.code, 2,
        "expected Door 1 rejection for unexpected file in /work/out: {err_drop}"
    );
    assert!(
        err_drop.message.contains("unexpected inspector outputs"),
        "unexpected error message: {err_drop}"
    );

    (fix, vendor_dir, prebuild, probe_lib)
}
