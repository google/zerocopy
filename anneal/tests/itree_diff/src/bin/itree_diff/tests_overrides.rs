// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Curated-corpus selection and `--repo` / `--branch` override tests
//! for `itree-diff`.

use anneal_itree_diff::fuzzer::generate_fuzz_batch;

use super::*;

#[test]
fn curated_corpus_selection_ignores_ambient_corpus_dir_when_flags_omitted() {
    let default_args = CliArgs::parse_from(["itree-diff"]);
    assert!(should_run_curated_corpus(&default_args));

    let explicit_dir_args = CliArgs::parse_from(["itree-diff", "--corpus-dir", "/tmp/seeds"]);
    assert!(!should_run_curated_corpus(&explicit_dir_args));

    let explicit_both =
        CliArgs::parse_from(["itree-diff", "--corpus", "--corpus-dir", "/tmp/seeds"]);
    assert!(should_run_curated_corpus(&explicit_both));
}

#[test]
fn cli_rejects_invalid_explicit_repo_override_with_exit_2() {
    let tmp = tempfile::tempdir().unwrap();
    let anneal_root = resolve_anneal_root(None).expect("locate anneal root");
    let seed_dir = tmp.path().join("seeds");
    fs::create_dir_all(&seed_dir).unwrap();
    let prog = generate_fuzz_batch(0xFEED_9999, 1).pop().unwrap();
    fs::write(seed_dir.join("seed.json"), serde_json::to_string(&prog).unwrap()).unwrap();
    let kb_out = tmp.path().join("known_bugs.json");

    for bad_repo in ["work/customer/private.git", "file:///tmp/private.git", "", "zerocopy"] {
        let args = CliArgs::parse_from([
            "itree-diff",
            "--anneal-root",
            anneal_root.to_str().unwrap(),
            "--corpus-dir",
            seed_dir.to_str().unwrap(),
            "--known-bugs-out",
            kb_out.to_str().unwrap(),
            "--repo",
            bad_repo,
            "--no-miri",
            "--no-lean",
        ]);
        let rc = run_with_discover_cfg(args, |_| unreachable!("must fail preflight"), false);
        assert_eq!(rc, ExitCode::from(2), "bad_repo={bad_repo:?}");
        assert!(!kb_out.exists(), "invalid --repo must not write {kb_out:?}");
    }
}

#[test]
fn cli_normalizes_and_validates_explicit_branch_override() {
    let tmp = tempfile::tempdir().unwrap();
    let anneal_root = resolve_anneal_root(None).expect("locate anneal root");
    let seed_dir = tmp.path().join("seeds");
    fs::create_dir_all(&seed_dir).unwrap();
    let prog = generate_fuzz_batch(0xFEED_8888, 1).pop().unwrap();
    fs::write(seed_dir.join("seed.json"), serde_json::to_string(&prog).unwrap()).unwrap();
    let kb_out = tmp.path().join("known_bugs.json");

    for bad_branch in ["", "   ", "\t\n", "main extra"] {
        let args = CliArgs::parse_from([
            "itree-diff",
            "--anneal-root",
            anneal_root.to_str().unwrap(),
            "--corpus-dir",
            seed_dir.to_str().unwrap(),
            "--known-bugs-out",
            kb_out.to_str().unwrap(),
            "--branch",
            bad_branch,
            "--no-miri",
            "--no-lean",
        ]);
        let rc = run_with_discover_cfg(args, |_| unreachable!("must fail preflight"), false);
        assert_eq!(rc, ExitCode::from(2), "bad_branch={bad_branch:?}");
        assert!(!kb_out.exists(), "invalid --branch must not write {kb_out:?}");
    }

    let norm_main = normalize_branch_override("  main \n").unwrap();
    let mut ctx = TelemetryContext::discover(&anneal_root);
    ctx.branch = "unstable".to_string();
    ctx.branch_scope = "unstable_only".to_string();
    ctx.exposed_on_main = false;
    apply_branch_override(&mut ctx, norm_main);
    assert_eq!(ctx.branch, "main");
    assert_eq!(ctx.branch_scope, "main");
    assert!(ctx.exposed_on_main);

    let args = CliArgs::parse_from([
        "itree-diff",
        "--anneal-root",
        anneal_root.to_str().unwrap(),
        "--corpus-dir",
        seed_dir.to_str().unwrap(),
        "--known-bugs-out",
        kb_out.to_str().unwrap(),
        "--branch",
        " main ",
        "--no-miri",
        "--no-lean",
    ]);
    let rc = run_with_discover_cfg(
        args,
        |root| {
            let mut d = TelemetryContext::discover(root);
            d.branch = "unstable".to_string();
            d.branch_scope = "unstable_only".to_string();
            d.exposed_on_main = false;
            d
        },
        false,
    );
    assert_eq!(rc, ExitCode::SUCCESS);
    let parsed: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&kb_out).unwrap()).unwrap();
    assert_eq!(parsed["branch"].as_str(), Some("main"));
}
