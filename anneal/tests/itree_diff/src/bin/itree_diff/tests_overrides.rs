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

#[test]
fn cli_mode_branch_and_path_validation_cover_untested_branches() {
    assert_eq!(LeanTraceMode::from(CliLeanMode::Strict), LeanTraceMode::StrictVerbatim);
    assert_eq!(LeanTraceMode::from(CliLeanMode::Compositional), LeanTraceMode::CompositionalITree);

    let p = |xs: &[&str]| CliArgs::parse_from(xs);
    assert!(!should_run_curated_corpus(&p(&["itree-diff", "--fuzz", "1"])));
    assert!(should_run_curated_corpus(&p(&["itree-diff", "--corpus", "--fuzz", "1"])));
    assert!(!should_run_curated_corpus(&p(&[
        "itree-diff",
        "--fuzz",
        "1",
        "--corpus-dir",
        "/tmp/s"
    ])));

    let root = resolve_anneal_root(None).unwrap();
    let mut ctx = TelemetryContext::discover(&root);
    (ctx.branch, ctx.branch_scope, ctx.exposed_on_main) = ("main".into(), "main".into(), true);
    apply_branch_override(&mut ctx, normalize_branch_override(" unstable ").unwrap());
    assert_eq!(
        (ctx.branch.as_str(), ctx.branch_scope.as_str(), ctx.exposed_on_main),
        ("unstable", "unstable_only", false)
    );

    let tmp = tempfile::tempdir().unwrap();
    let d = |n| Some(tmp.path().join(n));
    let base = || CliArgs::parse_from(["itree-diff"]);
    let distinct = CliArgs {
        json_report: d("r.json"),
        semantics_detail_out: d("d.jsonl"),
        known_bugs_out: d("k.json"),
        witness_dir: d("w"),
        cache_dir: d("c"),
        ..base()
    };
    assert!(validate_distinct_cli_paths(&distinct, d("s").as_deref()).is_ok());
    for (bad, cd) in [
        (CliArgs { json_report: d("x"), cache_dir: d("x"), ..base() }, None),
        (CliArgs { semantics_detail_out: d("x"), witness_dir: d("x"), ..base() }, None),
        (CliArgs { known_bugs_out: d("x"), ..base() }, d("x")),
    ] {
        assert!(validate_distinct_cli_paths(&bad, cd.as_deref()).is_err());
    }
}

#[test]
fn run_with_discover_cfg_enforces_preflight_errors_and_strict_fuzz_mode() {
    let tmp = tempfile::tempdir().unwrap();
    let root = resolve_anneal_root(None).unwrap();
    let empty_seeds = tmp.path().join("empty_seeds");
    fs::create_dir_all(&empty_seeds).unwrap();
    let off = |r: PathBuf| CliArgs {
        anneal_root: Some(r),
        no_miri: true,
        no_lean: true,
        ..CliArgs::parse_from(["itree-diff"])
    };

    for bad in [
        CliArgs {
            corpus_dir: Some(empty_seeds),
            known_bugs_out: Some(tmp.path().join("no.json")),
            ..off(root.clone())
        },
        CliArgs { filter: Some("never_matches_any_curated_case_id".into()), ..off(root.clone()) },
        CliArgs { fuzz: Some(1), ..off(tmp.path().join("missing-root")) },
    ] {
        assert_eq!(run_with_discover_cfg(bad, |_| unreachable!(), false), ExitCode::from(2));
    }

    let rep_path = tmp.path().join("fuzz_report.json");
    let strict_fuzz = CliArgs {
        fuzz: Some(1),
        seed: 7,
        mode: CliLeanMode::Strict,
        json_report: Some(rep_path.clone()),
        ..off(root.clone())
    };
    assert_eq!(run_with_discover_cfg(strict_fuzz, |_| unreachable!(), false), ExitCode::SUCCESS);
    let rep: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&rep_path).unwrap()).unwrap();
    assert_eq!(
        (rep["counts"]["total"].as_u64(), rep["lean_mode"].as_str()),
        (Some(1), Some("strict_verbatim"))
    );

    let req_miri = CliArgs { fuzz: Some(1), require_miri: true, ..off(root) };
    assert_ne!(run_with_discover_cfg(req_miri, |_| unreachable!(), false), ExitCode::SUCCESS);
}

#[test]
fn write_outputs_applies_repo_branch_env_overrides_jsonl_and_write_errors() {
    let tmp = tempfile::tempdir().unwrap();
    let root = resolve_anneal_root(None).unwrap();
    let (rep_json, detail_jsonl, kb_jsonl) =
        (tmp.path().join("rep.json"), tmp.path().join("d.jsonl"), tmp.path().join("kb.jsonl"));
    let args = CliArgs {
        anneal_root: Some(root.clone()),
        fuzz: Some(1),
        no_miri: true,
        no_lean: true,
        repo: Some("acme/custom-fork".into()),
        branch: Some("feature-x".into()),
        env_profile: Some("custom-prof".into()),
        json_report: Some(rep_json.clone()),
        semantics_detail_out: Some(detail_jsonl.clone()),
        ..CliArgs::parse_from(["itree-diff"])
    };
    assert_eq!(run_with_discover_cfg(args, TelemetryContext::discover, false), ExitCode::SUCCESS);

    let d: serde_json::Value =
        serde_json::from_str(fs::read_to_string(&detail_jsonl).unwrap().trim()).unwrap();
    assert_eq!(d["repo"].as_str(), Some("acme/custom-fork"));
    assert_eq!(d["branch"].as_str(), Some("feature-x"));
    assert_eq!(d["environment_profile"].as_str(), Some("custom-prof"));

    let mut rep: DifferentialReport =
        serde_json::from_str(&fs::read_to_string(&rep_json).unwrap()).unwrap();
    let base = || CliArgs::parse_from(["itree-diff"]);
    let kb_args = CliArgs { known_bugs_out: Some(kb_jsonl.clone()), ..base() };
    let (rk, bk) = (Some("acme/custom-fork".into()), Some("feature-x".into()));
    let ctx = || Some(TelemetryContext::discover(&root));
    assert_eq!(write_outputs_and_exit_code(&kb_args, &rep, ctx(), rk, bk), ExitCode::SUCCESS);
    let kb_raw = fs::read_to_string(&kb_jsonl).unwrap();
    let kb: serde_json::Value = serde_json::from_str(kb_raw.trim()).unwrap();
    assert_eq!((kb_raw.lines().count(), kb["repo"].as_str()), (1, Some("acme/custom-fork")));
    assert_eq!(kb["branch"].as_str(), Some("feature-x"));

    let bad_dir = Some(tmp.path().to_path_buf());
    for bad in [
        CliArgs { json_report: bad_dir.clone(), ..base() },
        CliArgs { semantics_detail_out: bad_dir.clone(), ..base() },
        CliArgs { known_bugs_out: bad_dir, ..base() },
    ] {
        assert_eq!(write_outputs_and_exit_code(&bad, &rep, ctx(), None, None), ExitCode::from(2));
    }
    rep.counts.total = 0;
    assert_eq!(write_outputs_and_exit_code(&base(), &rep, None, None, None), ExitCode::from(2));
}
