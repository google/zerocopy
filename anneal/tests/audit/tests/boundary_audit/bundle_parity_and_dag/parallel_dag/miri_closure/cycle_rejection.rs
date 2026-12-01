// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Cold, cached-node, and pre-compile `Miri.*` import-cycle and input rejection
//! tests.

use super::super::*;

#[cfg(target_os = "linux")]
pub(super) fn check_miri_closure_import_cycles(
    fix: &TempFixture,
    vendor_dir: &Path,
    entries: &[MiriClosureEntry],
    expected_sources: &BTreeMap<String, String>,
    cache_dir: PathBuf,
) {
    // 3. Cold `Miri.*` import cycles fail closed with policy exit code `1`.
    let cyc_vendor = fix.root.join("dag-cycle-vendor");
    fs::create_dir_all(cyc_vendor.join("Miri")).unwrap();
    let cyc_a = "prelude\nimport Miri.CycB\n";
    let cyc_b = "prelude\nimport Miri.CycA\n";
    fs::write(cyc_vendor.join("Miri/CycA.lean"), cyc_a).unwrap();
    fs::write(cyc_vendor.join("Miri/CycB.lean"), cyc_b).unwrap();
    let cyc_sources = BTreeMap::from([
        ("Miri/CycA.lean".to_string(), sha256_bytes(cyc_a.as_bytes())),
        ("Miri/CycB.lean".to_string(), sha256_bytes(cyc_b.as_bytes())),
    ]);
    let cyc_entries = [
        MiriClosureEntry {
            module: "Miri.CycA".to_string(),
            path: "Miri/CycA.lean".to_string(),
            olean_sha256: "0".repeat(64),
            olean_server_sha256: None,
            olean_private_sha256: None,
        },
        MiriClosureEntry {
            module: "Miri.CycB".to_string(),
            path: "Miri/CycB.lean".to_string(),
            olean_sha256: "0".repeat(64),
            olean_server_sha256: None,
            olean_private_sha256: None,
        },
    ];
    let mut c3 = fix.checker();
    c3.set_require_mir_wp(false);
    c3.run().unwrap();
    let err_cyc =
        c3.verify_and_stage_miri_entries(&cyc_vendor, &cyc_entries, &cyc_sources).unwrap_err();
    assert_eq!(err_cyc.code, 1, "expected policy cycle rejection: {err_cyc}");
    assert!(
        err_cyc.message.contains("import cycle in Miri closure modules"),
        "unexpected cycle error: {err_cyc}"
    );

    // 3b. Import cycle traversing cached intermediate modules even when only a
    // single module (`Miri.DagRoot`, rewritten to import `Miri.DagTop`) misses
    // `cache_dir` (`cold_indices.len() == 1`) fails closed with policy exit
    // code `1` before compiling.
    let cyc_cached_vendor = fix.root.join("dag-cycle-cached-vendor");
    copy_dir_all(vendor_dir, &cyc_cached_vendor).unwrap();
    let cyc_root_src = "prelude\nimport Miri.DagTop\n";
    fs::write(cyc_cached_vendor.join("Miri/DagRoot.lean"), cyc_root_src).unwrap();
    let mut cyc_cached_sources = expected_sources.clone();
    cyc_cached_sources
        .insert("Miri/DagRoot.lean".to_string(), sha256_bytes(cyc_root_src.as_bytes()));
    fs::remove_file(cache_dir.join("Miri/DagRoot.olean")).unwrap();
    let mut c3_cached = fix.checker();
    c3_cached.set_require_mir_wp(false);
    c3_cached.set_miri_cache_dir(Some(cache_dir));
    c3_cached.run().unwrap();
    let err_cyc_cached = c3_cached
        .verify_and_stage_miri_entries(&cyc_cached_vendor, entries, &cyc_cached_sources)
        .unwrap_err();
    assert_eq!(err_cyc_cached.code, 1, "expected policy cycle rejection: {err_cyc_cached}");
    assert!(
        err_cyc_cached.message.contains("import cycle in Miri closure modules"),
        "unexpected 1-cold cached-node cycle error: {err_cyc_cached}"
    );
}

// Verifies pre-compile policy rejections in `verify_and_stage_miri_entries`:
// in-checkout cache dirs, duplicate modules, missing or mismatched source
// digests, symlinked sources, self-imports (with uppercase hex digests),
// 3-node cycles, and an acyclic root imported by a cycle.
#[cfg(target_os = "linux")]
#[test]
fn rejects_self_loops_three_node_cycles_tails_and_invalid_inputs() {
    let fix = TempFixture::new(None);
    let vendor = fix.root.join("cycle-hardening-vendor");
    fs::create_dir_all(vendor.join("Miri")).unwrap();

    let ext_tmp = tempfile::Builder::new().prefix("anneal-cyc-cache-").tempdir().unwrap();
    let ext_cache = ext_tmp.path().join("miri-cache");

    let mk_entry = |module: &str, rel: &str| MiriClosureEntry {
        module: module.to_string(),
        path: rel.to_string(),
        olean_sha256: "0".repeat(64),
        olean_server_sha256: None,
        olean_private_sha256: None,
    };

    let expect_rej = |checker: &mut Checker,
                      entries: &[MiriClosureEntry],
                      sources: &BTreeMap<String, String>,
                      needle: &str| {
        let err = checker.verify_and_stage_miri_entries(&vendor, entries, sources).unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "miri-pin"), "{err}");
        assert!(err.message.contains(needle), "expected {needle:?}: {err}");
    };

    let files = [
        ("Miri.Self", "Miri/Self.lean", "prelude\nimport Miri.Self\n"),
        ("Miri.A", "Miri/A.lean", "prelude\nimport Miri.B\n"),
        ("Miri.B", "Miri/B.lean", "prelude\nimport Miri.C\n"),
        ("Miri.C", "Miri/C.lean", "prelude\nimport Miri.A\n"),
        ("Miri.Entry", "Miri/Entry.lean", "prelude\n"),
        (
            "Miri.LoopA",
            "Miri/LoopA.lean",
            "prelude\nimport Miri.Entry\nimport Miri.LoopB\nimport Miri.Unknown\n",
        ),
        ("Miri.LoopB", "Miri/LoopB.lean", "prelude\nimport Miri.LoopA\n"),
    ];
    let mut all_sources = BTreeMap::new();
    for (_, rel, src) in &files {
        fs::write(vendor.join(rel), src).unwrap();
        all_sources.insert((*rel).to_string(), sha256_bytes(src.as_bytes()));
    }

    // Probe the real compiled `.olean` digest of the acyclic root `Miri.Entry`
    // so that if cycle detection were deferred past worker scheduling,
    // `Miri.Entry` would compile, pass digest verification, and emit
    // `Miri/Entry.olean` into both `miri-lib` and `ext_cache`.
    let mut probe = fix.checker();
    probe.set_require_mir_wp(false);
    probe.run().unwrap();
    let probe_lib = probe.stage().join("entry-probe-lib");
    fs::create_dir_all(probe_lib.join("Miri")).unwrap();
    let probe_olean = probe_lib.join("Miri/Entry.olean");
    probe
        .process_with_path(
            "probe-Miri.Entry",
            &[
                "-j1".to_string(),
                "-M2048".to_string(),
                "-t0".to_string(),
                "-DElab.async=false".to_string(),
                "-Ddebug.skipKernelTC=false".to_string(),
                "-R".to_string(),
                vendor.to_string_lossy().into_owned(),
                "-o".to_string(),
                probe_olean.to_string_lossy().into_owned(),
                vendor.join("Miri/Entry.lean").to_string_lossy().into_owned(),
            ],
            Some(probe_lib.as_os_str()),
        )
        .unwrap();
    let entry_olean_sha256 = sha256_file(&probe_olean, "test").unwrap();

    let mut c = fix.checker();
    c.set_require_mir_wp(false);
    c.run().unwrap();
    c.set_miri_cache_dir(Some(fix.root.join("inside-cache")));
    expect_rej(
        &mut c,
        &[mk_entry("Miri.Self", "Miri/Self.lean")],
        &all_sources,
        "outside the repository checkout",
    );

    c.set_miri_cache_dir(Some(ext_cache.clone()));
    expect_rej(
        &mut c,
        &[mk_entry("Miri.Self", "Miri/Self.lean"), mk_entry("Miri.Self", "Miri/Self.lean")],
        &all_sources,
        "duplicate Miri closure module Miri.Self",
    );

    let mut missing_src = all_sources.clone();
    missing_src.remove("Miri/Self.lean");
    expect_rej(
        &mut c,
        &[mk_entry("Miri.Self", "Miri/Self.lean")],
        &missing_src,
        "missing pinned source digest for Miri closure module Miri/Self.lean",
    );

    let mut bad_src = all_sources.clone();
    bad_src.insert("Miri/Self.lean".to_string(), "f".repeat(64));
    expect_rej(
        &mut c,
        &[mk_entry("Miri.Self", "Miri/Self.lean")],
        &bad_src,
        "staged Miri source SHA-256 mismatch for Miri/Self.lean",
    );

    let link_path = vendor.join("Miri/Sym.lean");
    symlink(vendor.join("Miri/Self.lean"), &link_path).unwrap();
    let mut sym_src = all_sources.clone();
    sym_src.insert("Miri/Sym.lean".to_string(), all_sources["Miri/Self.lean"].clone());
    expect_rej(
        &mut c,
        &[mk_entry("Miri.Sym", "Miri/Sym.lean")],
        &sym_src,
        "expected a regular file",
    );
    fs::remove_file(&link_path).unwrap();

    // Uppercase hex digest must pass staging and fail on self-import.
    let mut upper_src = all_sources.clone();
    upper_src
        .insert("Miri/Self.lean".to_string(), all_sources["Miri/Self.lean"].to_ascii_uppercase());
    expect_rej(
        &mut c,
        &[mk_entry("Miri.Self", "Miri/Self.lean")],
        &upper_src,
        "self-import in Miri closure module Miri.Self",
    );

    // 3-node cycle (`Miri.A -> Miri.B -> Miri.C -> Miri.A`).
    let tri_entries = [
        mk_entry("Miri.A", "Miri/A.lean"),
        mk_entry("Miri.B", "Miri/B.lean"),
        mk_entry("Miri.C", "Miri/C.lean"),
    ];
    expect_rej(&mut c, &tri_entries, &all_sources, "import cycle in Miri closure modules");

    // Acyclic root (`Miri.Entry`, `in_degree == 0`) imported by a 2-node cycle
    // (`Miri.Entry -> Miri.LoopA <-> Miri.LoopB`, with an ignored external
    // `Miri.Unknown` edge on `Miri.LoopA`): exercises Kahn's partial-peel cycle
    // branch (`0 < topo_order.len() < rem.len()`) and fails closed before
    // compiling or staging `Miri/Entry.olean`.
    let tail_entries = [
        MiriClosureEntry {
            olean_sha256: entry_olean_sha256,
            ..mk_entry("Miri.Entry", "Miri/Entry.lean")
        },
        mk_entry("Miri.LoopA", "Miri/LoopA.lean"),
        mk_entry("Miri.LoopB", "Miri/LoopB.lean"),
    ];
    expect_rej(&mut c, &tail_entries, &all_sources, "import cycle in Miri closure modules");
    for rel_olean in [
        "Miri/Self.olean",
        "Miri/A.olean",
        "Miri/Entry.olean",
        "Miri/LoopA.olean",
        "Miri/LoopB.olean",
    ] {
        assert!(!c.stage().join("miri-lib").join(rel_olean).exists());
        assert!(!ext_cache.join(rel_olean).exists());
    }
}
