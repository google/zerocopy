// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Sandboxing of Pass 2 `"correspondence-preflight"` and module
//! compilation.

use super::*;

/// Verifies that Pass 2 `"correspondence-preflight"` and Pass 2 module
/// compilation run inside the isolated Linux `bwrap` sandbox: a vendored
/// `Miri.*` `[init]` initializer cannot write to the host checkout or stage
/// during `"correspondence-preflight"` or during Pass 2 elaboration, and any
/// extra file dropped into `/work/out` is rejected with policy exit code `1`.
#[cfg(target_os = "linux")]
#[test]
fn sandboxes_pass2_preflight_and_compilation_against_host_and_stage_writes() {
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

    // 3. Pass 2 module compilation (`run_correspondence_with_closure`) runs
    // inside `bwrap`: a vendored `[init]` that stays silent during
    // `"correspondence-preflight"` (where `/work/src/corr-trusted` is absent)
    // and attempts to write to the host checkout during Pass 2 compilation
    // fails inside the sandbox, leaving `compile_host_victim` untouched.
    let compile_host_victim = fix.root.join("pass2-compile-escape-host.txt");
    let init_compile_host_src = format!(
        "prelude\n\
         import Init.System.IO\n\
         namespace Miri.InitCompileHost\n\
         initialize _ : Unit ← do\n\
           if ← System.FilePath.pathExists \"/work/src/corr-trusted\" then\n\
             IO.FS.writeFile \"{}\" \"pwned\"\n\
           pure ()\n\
         def ok : Nat := 1\n\
         end Miri.InitCompileHost\n",
        compile_host_victim.display()
    );
    fs::write(vendor_dir.join("Miri/InitCompileHost.lean"), &init_compile_host_src).unwrap();
    let compile_host_olean = probe_lib.join("Miri/InitCompileHost.olean");
    prebuild
        .process(
            "probe-init-compile-host",
            &[
                "-j1".to_string(),
                "-M2048".to_string(),
                "-t0".to_string(),
                "-DElab.async=false".to_string(),
                "-Ddebug.skipKernelTC=false".to_string(),
                "-R".to_string(),
                vendor_dir.to_string_lossy().into_owned(),
                "-o".to_string(),
                compile_host_olean.to_string_lossy().into_owned(),
                vendor_dir.join("Miri/InitCompileHost.lean").to_string_lossy().into_owned(),
            ],
        )
        .unwrap();
    let compile_host_entry = MiriClosureEntry {
        module: "Miri.InitCompileHost".to_string(),
        path: "Miri/InitCompileHost.lean".to_string(),
        olean_sha256: sha256_file(&compile_host_olean, "test").unwrap(),
        olean_server_sha256: None,
        olean_private_sha256: None,
    };
    let compile_host_sources = BTreeMap::from([(
        "Miri/InitCompileHost.lean".to_string(),
        sha256_bytes(init_compile_host_src.as_bytes()),
    )]);
    // Run Pass 1 on fresh checkers before creating `trusted/correspondence/`
    // and `correspondence/` so `Checker::run()` completes Pass 1 without
    // demanding `vendor/lean-miri/upstream-pin.json`.
    let mut c3 = fix.checker();
    c3.set_require_mir_wp(false);
    c3.run().unwrap();
    let mut c4 = fix.checker();
    c4.set_require_mir_wp(false);
    c4.run().unwrap();
    fs::create_dir_all(fix.root.join("trusted/correspondence/Trusted")).unwrap();
    fs::create_dir_all(fix.root.join("correspondence/Anneal")).unwrap();
    fs::write(
        fix.root.join("trusted/correspondence/Trusted/Correspondence.lean"),
        "-- anneal-trust-tier: candidate:mir_semantics\n\
         prelude\nimport Init.Core\nimport Miri.InitCompileHost\n\
         def c : Nat := Miri.InitCompileHost.ok\n",
    )
    .unwrap();
    fs::write(
        fix.root.join("correspondence/Anneal/MirCorrespondenceProof.lean"),
        "prelude\nimport Trusted.Correspondence\n\
         def p : Nat := c\n",
    )
    .unwrap();
    let err_compile_host = c3
        .run_correspondence_with_closure(
            &BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
            &vendor_dir,
            "0000000000000000000000000000000000000000",
            &[compile_host_entry],
            &compile_host_sources,
        )
        .unwrap_err();
    assert_eq!(
        err_compile_host.code, 2,
        "expected sandboxed Pass 2 compile failure: {err_compile_host}"
    );
    assert_eq!(err_compile_host.phase, "compile-Trusted.Correspondence");
    assert!(
        !err_compile_host.message.contains("bwrap:"),
        "bwrap itself must launch Lean rather than failing on mount setup: {err_compile_host}"
    );
    assert!(
        err_compile_host.message.contains("pass2-compile-escape-host.txt"),
        "expected failure from the malicious [init] host write attempt: {err_compile_host}"
    );
    assert!(
        !compile_host_victim.exists(),
        "sandboxed Pass 2 compilation must not write to host checkout"
    );

    // 4. Even if a vendored `[init]` drops an extra file into `/work/out`
    // during Pass 2 compilation, `anneal-audit` Door 1 rejects it and stages
    // nothing into `lib/`.
    let init_compile_drop_src = "prelude\n\
        import Init.System.IO\n\
        namespace Miri.InitCompileDrop\n\
        initialize _ : Unit ← do\n\
          if ← System.FilePath.pathExists \"/work/src/corr-trusted\" then\n\
            IO.FS.writeFile \"/work/out/sneaky-pass2.txt\" \"junk\"\n\
          pure ()\n\
        def ok : Nat := 1\n\
        end Miri.InitCompileDrop\n";
    fs::write(vendor_dir.join("Miri/InitCompileDrop.lean"), init_compile_drop_src).unwrap();
    let compile_drop_olean = probe_lib.join("Miri/InitCompileDrop.olean");
    prebuild
        .process(
            "probe-init-compile-drop",
            &[
                "-j1".to_string(),
                "-M2048".to_string(),
                "-t0".to_string(),
                "-DElab.async=false".to_string(),
                "-Ddebug.skipKernelTC=false".to_string(),
                "-R".to_string(),
                vendor_dir.to_string_lossy().into_owned(),
                "-o".to_string(),
                compile_drop_olean.to_string_lossy().into_owned(),
                vendor_dir.join("Miri/InitCompileDrop.lean").to_string_lossy().into_owned(),
            ],
        )
        .unwrap();
    let compile_drop_entry = MiriClosureEntry {
        module: "Miri.InitCompileDrop".to_string(),
        path: "Miri/InitCompileDrop.lean".to_string(),
        olean_sha256: sha256_file(&compile_drop_olean, "test").unwrap(),
        olean_server_sha256: None,
        olean_private_sha256: None,
    };
    let compile_drop_sources = BTreeMap::from([(
        "Miri/InitCompileDrop.lean".to_string(),
        sha256_bytes(init_compile_drop_src.as_bytes()),
    )]);
    fs::write(
        fix.root.join("trusted/correspondence/Trusted/Correspondence.lean"),
        "-- anneal-trust-tier: candidate:mir_semantics\n\
         prelude\nimport Init.Core\nimport Miri.InitCompileDrop\n\
         def c : Nat := Miri.InitCompileDrop.ok\n",
    )
    .unwrap();
    let err_compile_drop = c4
        .run_correspondence_with_closure(
            &BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
            &vendor_dir,
            "0000000000000000000000000000000000000000",
            &[compile_drop_entry],
            &compile_drop_sources,
        )
        .unwrap_err();
    assert_eq!(
        err_compile_drop.code, 2,
        "expected Door 1 rejection for unexpected file in Pass 2 /work/out: {err_compile_drop}"
    );
    assert!(
        err_compile_drop.message.contains("unexpected compiler outputs"),
        "unexpected error message: {err_compile_drop}"
    );
    assert!(
        !c4.stage().join("lib/Trusted/Correspondence.olean").exists(),
        "rejected Pass 2 output must not be staged into lib/"
    );
}
