// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Containment checks rejecting `--miri-cache-dir` paths inside the
//! repository checkout.

use super::*;

/// Verifies that `--miri-cache-dir` / `Checker::set_miri_cache_dir` rejects
/// any cache directory located inside (or resolving inside) the repository
/// checkout as a policy error (exit code `1`), including non-existent paths,
/// parent traversals, and symlinks, while allowing sibling directories outside
/// the checkout.
#[test]
fn rejects_miri_cache_dir_inside_checkout() {
    let fix = TempFixture::new(None);
    let outside = tempfile::Builder::new().prefix("anneal-miri-outside-").tempdir().unwrap();

    let existing_inside = fix.root.join("existing-cache");
    fs::create_dir_all(&existing_inside).unwrap();
    let nonexistent_inside = fix.root.join(".evil-cache/nested");
    let traversed_inside = fix.root.join("sub/../.evil-cache");

    let link_into_checkout = outside.path().join("link-in");
    symlink(&existing_inside, &link_into_checkout).unwrap();
    let link_into_nested = link_into_checkout.join("deep");

    let dangling_into_checkout = outside.path().join("dangling-in");
    symlink(fix.root.join("does-not-exist"), &dangling_into_checkout).unwrap();

    let real_outside_cache = outside.path().join("real-cache");
    fs::create_dir_all(&real_outside_cache).unwrap();
    let link_out_of_checkout = fix.root.join("link-out");
    symlink(&real_outside_cache, &link_out_of_checkout).unwrap();

    let bad_paths = [
        fix.root.clone(),
        existing_inside,
        nonexistent_inside,
        traversed_inside,
        link_into_checkout,
        link_into_nested,
        dangling_into_checkout,
        link_out_of_checkout,
    ];
    for bad in &bad_paths {
        let mut checker = fix.checker();
        checker.set_require_mir_wp(false);
        checker.set_miri_cache_dir(Some(bad.clone()));
        let err = checker.run().unwrap_err();
        assert_eq!(err.code, 1, "expected policy error for {}: {err}", bad.display());
        assert_eq!(err.phase, "miri-pin", "unexpected phase for {}: {err}", bad.display());
        assert!(
            !checker.execution_began(),
            "Lean execution must not begin when cache dir is inside checkout: {}",
            bad.display()
        );
    }

    // Sibling path sharing a string prefix with `checkout` is outside the
    // checkout and must be accepted by containment validation.
    let sibling_parent = outside.path().join("parent");
    let fake_repo = sibling_parent.join("repo");
    let sibling_cache = sibling_parent.join("repo-cache");
    fs::create_dir_all(&fake_repo).unwrap();
    ensure_miri_cache_outside_checkout(&fake_repo, &sibling_cache).unwrap();

    // Verify end-to-end CLI rejection with exit code `1`.
    let output = Command::new(env!("CARGO_BIN_EXE_anneal-audit-test-bin"))
        .env_clear()
        .arg("--anneal-root")
        .arg(&fix.root)
        .arg("--miri-cache-dir")
        .arg(fix.root.join(".evil-cache"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1), "expected exit code 1 from CLI: {output:?}");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("Miri .olean cache directory must reside outside the repository checkout"),
        "unexpected CLI stderr: {stderr}"
    );
}

#[test]
fn containment_handles_symlink_checkouts_relative_paths_and_cli_env_precedence() {
    let fix = TempFixture::new(None);
    let outside = tempfile::Builder::new().prefix("anneal-cc-out-").tempdir().unwrap();
    let out_p = fs::canonicalize(outside.path()).unwrap();

    // Symlinked checkout root resolves before checking containment.
    let repo_link = out_p.join("repo-link");
    symlink(&fix.root, &repo_link).unwrap();
    let e_repo_link =
        ensure_miri_cache_outside_checkout(&repo_link, &fix.root.join("in")).unwrap_err();
    assert!(
        e_repo_link.code == 1
            && e_repo_link.phase == "miri-pin"
            && e_repo_link.message.contains(
                "Miri .olean cache directory must reside outside the repository checkout"
            ),
        "{e_repo_link}"
    );
    ensure_miri_cache_outside_checkout(&repo_link, &out_p.join("ok-cache")).unwrap();

    // Symlink inside checkout traversed from an outside link must fail closed.
    let real_out = out_p.join("real-out");
    fs::create_dir(&real_out).unwrap();
    let inside_link = fix.root.join("link-out");
    symlink(&real_out, &inside_link).unwrap();
    let esc_link = out_p.join("esc-in");
    symlink(&inside_link, &esc_link).unwrap();
    let e_esc = ensure_miri_cache_outside_checkout(&fix.root, &esc_link.join("sub")).unwrap_err();
    assert!(
        e_esc.code == 1
            && e_esc.phase == "miri-pin"
            && e_esc.message.contains("must not traverse a symlink inside"),
        "{e_esc}"
    );

    // Relative symlink target with `..` climbing into checkout fails closed.
    let sib = out_p.join("sib");
    let fake_repo = sib.join("repo");
    let rel_sub = sib.join("nested");
    fs::create_dir_all(fake_repo.join("inner")).unwrap();
    fs::create_dir_all(&rel_sub).unwrap();
    let rel_link = rel_sub.join("rel-in");
    symlink("../repo/inner", &rel_link).unwrap();
    let e_rel = ensure_miri_cache_outside_checkout(&fake_repo, &rel_link).unwrap_err();
    assert!(
        e_rel.code == 1
            && e_rel.phase == "miri-pin"
            && e_rel.message.contains(
                "Miri .olean cache directory must reside outside the repository checkout"
            ),
        "{e_rel}"
    );

    // Symlink loop fails with policy exit code 1.
    let (la, lb) = (out_p.join("loop-a"), out_p.join("loop-b"));
    symlink(&lb, &la).unwrap();
    symlink(&la, &lb).unwrap();
    let e_loop = ensure_miri_cache_outside_checkout(&fix.root, &la).unwrap_err();
    assert!(
        e_loop.code == 1 && e_loop.phase == "miri-pin" && e_loop.message.contains("symlink loop"),
        "{e_loop}"
    );

    // CLI relative paths, empty `ANNEAL_MIRI_CACHE_DIR`, and flag precedence.
    let run_cli = |cwd: &Path, env_dir: Option<&Path>, flag: Option<&Path>| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_anneal-audit-test-bin"));
        cmd.env_clear().current_dir(cwd).args(["--lean", "/nonexistent/lean", "--anneal-root"]);
        cmd.arg(&fix.root);
        if let Some(ev) = env_dir {
            cmd.env("ANNEAL_MIRI_CACHE_DIR", ev);
        }
        if let Some(fl) = flag {
            cmd.arg("--miri-cache-dir").arg(fl);
        }
        cmd.output().unwrap()
    };
    let assert_cli_rejected = |out: &std::process::Output, label: &str| {
        assert_eq!(out.status.code(), Some(1), "{label}: expected exit code 1: {out:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("Trusted check failed (miri-pin):"),
            "{label}: expected miri-pin failure: {stderr}"
        );
        assert!(
            stderr.contains(
                "Miri .olean cache directory must reside outside the repository checkout"
            ),
            "{label}: expected containment diagnostic: {stderr}"
        );
    };
    let assert_cli_passed_containment = |out: &std::process::Output, label: &str| {
        assert_eq!(
            out.status.code(),
            Some(2),
            "{label}: expected toolchain exit code 2 after passing containment: {out:?}"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("Trusted check failed (toolchain):"),
            "{label}: expected toolchain failure from --lean /nonexistent/lean: {stderr}"
        );
        assert!(
            !stderr.contains("must reside outside"),
            "{label}: unexpected containment diagnostic: {stderr}"
        );
    };
    let in_cli = run_cli(&fix.root, None, Some(Path::new("rel-inside")));
    assert_cli_rejected(&in_cli, "in_cli");
    let out_rel = run_cli(&fix.root, None, Some(Path::new("../rel-outside-ok")));
    assert_cli_passed_containment(&out_rel, "out_rel");
    let env_in = run_cli(&out_p, Some(&fix.root.join("env-in")), None);
    assert_cli_rejected(&env_in, "env_in");
    let env_empty = run_cli(&fix.root, Some(Path::new("")), None);
    assert_cli_passed_containment(&env_empty, "env_empty");
    let cli_wins_ok = run_cli(&out_p, Some(&fix.root.join("env-in")), Some(&out_p.join("cli-ok")));
    assert_cli_passed_containment(&cli_wins_ok, "cli_wins_ok");
    let cli_wins_bad = run_cli(&out_p, Some(&out_p.join("env-ok")), Some(&fix.root.join("cli-in")));
    assert_cli_rejected(&cli_wins_bad, "cli_wins_bad");
}

#[test]
fn outside_cache_rejects_non_dir_roots_symlinked_entries_and_corrupt_sidecars() {
    let fix = TempFixture::new(None);
    let out_tmp = tempfile::Builder::new().prefix("anneal-cc-stage-").tempdir().unwrap();
    let out_p = fs::canonicalize(out_tmp.path()).unwrap();
    let vendor = fix.root.join("fake-vendor");
    let src = vendor.join("Miri/Tiny.lean");
    fs::create_dir_all(src.parent().unwrap()).unwrap();
    let valid = "prelude\nimport Init.Core\nnamespace Miri.Tiny\ndef x : Nat := 1\nend Miri.Tiny\n";
    fs::write(&src, valid).unwrap();
    let valid_srcs = BTreeMap::from([("Miri/Tiny.lean".into(), sha256_bytes(valid.as_bytes()))]);

    let mut chk = fix.checker();
    chk.set_require_mir_wp(false);
    chk.run().unwrap();
    let probe_out = chk.stage().join("probe/Miri/Tiny.olean");
    fs::create_dir_all(probe_out.parent().unwrap()).unwrap();
    let args = ["-j1", "-M2048", "-t0", "-DElab.async=false", "-Ddebug.skipKernelTC=false", "-R"]
        .map(str::to_owned)
        .into_iter()
        .chain([
            vendor.to_string_lossy().into_owned(),
            "-o".into(),
            probe_out.to_string_lossy().into_owned(),
            src.to_string_lossy().into_owned(),
        ])
        .collect::<Vec<_>>();
    chk.process("probe-tiny", &args).unwrap();
    let entry = MiriClosureEntry {
        module: "Miri.Tiny".into(),
        path: "Miri/Tiny.lean".into(),
        olean_sha256: sha256_file(&probe_out, "test").unwrap(),
        olean_server_sha256: None,
        olean_private_sha256: None,
    };

    let good_cache = out_p.join("good-cache");
    chk.set_miri_cache_dir(Some(good_cache.clone()));
    chk.verify_and_stage_miri_entries(&vendor, std::slice::from_ref(&entry), &valid_srcs).unwrap();

    // Direct `verify_and_stage_miri_entries` rejects inside-checkout cache.
    chk.set_miri_cache_dir(Some(fix.root.join("inside-stage")));
    let e_in = chk
        .verify_and_stage_miri_entries(&vendor, std::slice::from_ref(&entry), &valid_srcs)
        .unwrap_err();
    assert!(
        e_in.code == 1
            && e_in.phase == "miri-pin"
            && e_in.message.contains(
                "Miri .olean cache directory must reside outside the repository checkout"
            ),
        "{e_in}"
    );

    let file_root = out_p.join("file-root");
    fs::write(&file_root, b"not-a-dir").unwrap();
    let sym_root = out_p.join("sym-root");
    symlink(&good_cache, &sym_root).unwrap();
    let sym_inter = out_p.join("sym-inter");
    fs::create_dir(&sym_inter).unwrap();
    symlink(good_cache.join("Miri"), sym_inter.join("Miri")).unwrap();
    let sym_entry = out_p.join("sym-entry");
    fs::create_dir_all(sym_entry.join("Miri")).unwrap();
    symlink(good_cache.join("Miri/Tiny.olean"), sym_entry.join("Miri/Tiny.olean")).unwrap();
    let dir_entry = out_p.join("dir-entry");
    fs::create_dir_all(dir_entry.join("Miri/Tiny.olean")).unwrap();

    for (p, msg) in [
        (&file_root, "cache root must be a regular directory"),
        (&sym_root, "cache root must be a regular directory"),
        (&sym_inter, "symlink or non-directory forbidden in cache path"),
        (&sym_entry, "symlink or non-regular file forbidden at cache entry"),
        (&dir_entry, "symlink or non-regular file forbidden at cache entry"),
    ] {
        chk.set_miri_cache_dir(Some(p.clone()));
        let e = chk
            .verify_and_stage_miri_entries(&vendor, std::slice::from_ref(&entry), &valid_srcs)
            .unwrap_err();
        assert!(e.code == 1 && e.phase == "miri-pin" && e.message.contains(msg), "{e}");
    }

    // Spurious `.olean.server` or corrupt `.olean` bypasses cache hit.
    let bad_src = "invalid lean syntax !!!\n";
    let bad_srcs = BTreeMap::from([("Miri/Tiny.lean".into(), sha256_bytes(bad_src.as_bytes()))]);
    fs::write(&src, bad_src).unwrap();
    let srv_cache = out_p.join("srv-cache");
    copy_dir_all(&good_cache, &srv_cache).unwrap();
    fs::write(srv_cache.join("Miri/Tiny.olean.server"), b"rogue-sidecar").unwrap();
    let corrupt_cache = out_p.join("corrupt-cache");
    copy_dir_all(&good_cache, &corrupt_cache).unwrap();
    fs::write(corrupt_cache.join("Miri/Tiny.olean"), b"corrupt").unwrap();
    for bad_cache in [srv_cache, corrupt_cache] {
        chk.set_miri_cache_dir(Some(bad_cache));
        let e = chk
            .verify_and_stage_miri_entries(&vendor, std::slice::from_ref(&entry), &bad_srcs)
            .unwrap_err();
        assert!(e.phase.contains("compile-Miri.Tiny"), "{e}");
    }
}
