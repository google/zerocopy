// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Provenance ordering and path-collision tests for `itree-diff`.

use anneal_itree_diff::fuzzer::generate_fuzz_batch;

use super::*;

#[test]
fn cli_captures_telemetry_provenance_before_writing_reports_or_witnesses() {
    let tmp = tempfile::tempdir().unwrap();
    let anneal_root = resolve_anneal_root(None).expect("locate anneal root");
    let seed_dir = tmp.path().join("seeds");
    fs::create_dir_all(&seed_dir).unwrap();
    let prog = generate_fuzz_batch(0xFEED_1234, 1).pop().unwrap();
    fs::write(seed_dir.join("seed.json"), serde_json::to_string(&prog).unwrap()).unwrap();

    let witness_dir = tmp.path().join("witnesses");
    let json_report = tmp.path().join("report.json");
    let detail_out = tmp.path().join("detail.jsonl");
    let kb_out = tmp.path().join("known_bugs.json");
    let cache_dir = tmp.path().join("cache");

    let args = CliArgs::parse_from([
        "itree-diff",
        "--anneal-root",
        anneal_root.to_str().unwrap(),
        "--corpus-dir",
        seed_dir.to_str().unwrap(),
        "--shrink",
        "--witness-dir",
        witness_dir.to_str().unwrap(),
        "--cache-dir",
        cache_dir.to_str().unwrap(),
        "--json-report",
        json_report.to_str().unwrap(),
        "--semantics-detail-out",
        detail_out.to_str().unwrap(),
        "--known-bugs-out",
        kb_out.to_str().unwrap(),
        "--no-miri",
        "--no-lean",
    ]);

    let mut discover_called_before_writes = false;
    let rc = run_with_discover_cfg(
        args,
        |_root| {
            assert!(!json_report.exists(), "json-report must not exist before provenance");
            assert!(!witness_dir.exists(), "witness-dir must not exist before provenance");
            assert!(!cache_dir.exists(), "cache-dir must not exist before provenance");
            discover_called_before_writes = true;
            TelemetryContext {
                repo: "google/zerocopy".to_string(),
                branch: "main".to_string(),
                branch_scope: "main".to_string(),
                exposed_on_main: true,
                commit_sha: "1111111111111111111111111111111111111111".to_string(),
                commit_unix_ts: 1_700_000_000,
                environment_profile: "test".to_string(),
                source_url: String::new(),
                profile_v2: false,
                build_freshness_override: None,
                build_exit_code_override: None,
                head_provenance_verified: true,
                discovered_head_sha: Some("1111111111111111111111111111111111111111".to_string()),
            }
        },
        false,
    );
    assert_eq!(rc, ExitCode::SUCCESS);
    assert!(discover_called_before_writes);
    assert!(json_report.exists());
    let detail_json: serde_json::Value =
        serde_json::from_str(fs::read_to_string(&detail_out).unwrap().trim()).unwrap();
    assert_eq!(detail_json["build_freshness"], "verified_at_head");
    let kb_json: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&kb_out).unwrap()).unwrap();
    assert_eq!(kb_json["build_freshness"], "verified_at_head");
}

#[test]
fn cli_rejects_colliding_telemetry_output_paths_without_clobbering() {
    let tmp = tempfile::tempdir().unwrap();
    let anneal_root = resolve_anneal_root(None).expect("locate anneal root");
    let seed_dir = tmp.path().join("seeds");
    fs::create_dir_all(&seed_dir).unwrap();
    let prog = generate_fuzz_batch(0xFEED_4321, 1).pop().unwrap();
    fs::write(seed_dir.join("seed.json"), serde_json::to_string(&prog).unwrap()).unwrap();

    let shared_out = tmp.path().join("shared_out.json");
    let dot_alias = tmp.path().join("sub").join("..").join("shared_out.json");
    fs::write(&shared_out, "sentinel-keep-intact\n").unwrap();

    for (flag_a, path_a, flag_b, path_b) in [
        ("--semantics-detail-out", &shared_out, "--known-bugs-out", &shared_out),
        ("--json-report", &shared_out, "--semantics-detail-out", &dot_alias),
        ("--json-report", &dot_alias, "--known-bugs-out", &shared_out),
    ] {
        let args = CliArgs::parse_from([
            "itree-diff",
            "--anneal-root",
            anneal_root.to_str().unwrap(),
            "--corpus-dir",
            seed_dir.to_str().unwrap(),
            flag_a,
            path_a.to_str().unwrap(),
            flag_b,
            path_b.to_str().unwrap(),
            "--no-miri",
            "--no-lean",
        ]);
        let rc = run_with_discover_cfg(args, |_| unreachable!("must fail preflight"), false);
        assert_eq!(rc, ExitCode::from(2));
        assert_eq!(
            fs::read_to_string(&shared_out).unwrap(),
            "sentinel-keep-intact\n",
            "colliding flags must fail before writing any output"
        );
    }

    // Report paths inside `--corpus-dir` or `--witness-dir` (or
    // colliding managed dirs) must also be rejected without clobbering.
    let seed_file = seed_dir.join("seed.json");
    let seed_before = fs::read_to_string(&seed_file).unwrap();
    let witness_dir = tmp.path().join("witnesses");
    let witness_collide = witness_dir.join("case.witness.json");

    let corpus_collision = CliArgs::parse_from([
        "itree-diff",
        "--anneal-root",
        anneal_root.to_str().unwrap(),
        "--corpus-dir",
        seed_dir.to_str().unwrap(),
        "--json-report",
        seed_file.to_str().unwrap(),
        "--no-miri",
        "--no-lean",
    ]);
    assert_eq!(
        run_with_discover_cfg(corpus_collision, |_| unreachable!("must fail preflight"), false),
        ExitCode::from(2)
    );
    assert_eq!(fs::read_to_string(&seed_file).unwrap(), seed_before);

    let witness_collision = CliArgs::parse_from([
        "itree-diff",
        "--anneal-root",
        anneal_root.to_str().unwrap(),
        "--corpus-dir",
        seed_dir.to_str().unwrap(),
        "--shrink",
        "--witness-dir",
        witness_dir.to_str().unwrap(),
        "--semantics-detail-out",
        witness_collide.to_str().unwrap(),
        "--no-miri",
        "--no-lean",
    ]);
    assert_eq!(
        run_with_discover_cfg(witness_collision, |_| unreachable!("must fail preflight"), false),
        ExitCode::from(2)
    );

    let managed_dir_collision = CliArgs::parse_from([
        "itree-diff",
        "--anneal-root",
        anneal_root.to_str().unwrap(),
        "--corpus-dir",
        seed_dir.to_str().unwrap(),
        "--shrink",
        "--witness-dir",
        seed_dir.to_str().unwrap(),
        "--no-miri",
        "--no-lean",
    ]);
    assert_eq!(
        run_with_discover_cfg(
            managed_dir_collision,
            |_| unreachable!("must fail preflight"),
            false,
        ),
        ExitCode::from(2)
    );

    let root_s = anneal_root.to_str().unwrap();
    let seed_s = seed_dir.to_str().unwrap();
    let parse_args = |extra: &[&str]| {
        CliArgs::parse_from(
            ["itree-diff", "--anneal-root", root_s, "--no-miri", "--no-lean"]
                .into_iter()
                .chain(extra.iter().copied()),
        )
    };
    let cache_dir = tmp.path().join("cache");
    let cache_collide = cache_dir.join("bugs.json");
    let cache_collision = parse_args(&[
        "--corpus-dir",
        seed_s,
        "--cache-dir",
        cache_dir.to_str().unwrap(),
        "--known-bugs-out",
        cache_collide.to_str().unwrap(),
    ]);
    assert_eq!(
        run_with_discover_cfg(cache_collision, |_| unreachable!("must fail preflight"), false),
        ExitCode::from(2)
    );

    let cache_managed_dir_collision = parse_args(&["--corpus-dir", seed_s, "--cache-dir", seed_s]);
    assert_eq!(
        run_with_discover_cfg(
            cache_managed_dir_collision,
            |_| unreachable!("must fail preflight"),
            false,
        ),
        ExitCode::from(2)
    );

    let env_corpus_args = parse_args(&["--json-report", seed_file.to_str().unwrap()]);
    assert!(env_corpus_args.corpus_dir.is_none());
    assert!(validate_distinct_cli_paths(&env_corpus_args, Some(seed_dir.as_path())).is_err());
}

#[test]
fn cli_rejects_cache_nesting_symlinks_skips_provenance_and_write_errors() {
    let tmp = tempfile::tempdir().unwrap();
    let j = |n: &str| tmp.path().join(n);
    let (root, ed, cd) = (resolve_anneal_root(None).unwrap(), j("e"), j("c"));
    fs::create_dir_all(&ed).unwrap();
    let (rs, es, cs) = (root.to_str().unwrap(), ed.to_str().unwrap(), cd.to_str().unwrap());
    let cli = |ex: &[&str], r: &str| {
        CliArgs::parse_from(
            ["itree-diff", "--anneal-root", r, "--no-miri", "--no-lean"]
                .into_iter()
                .chain(ex.iter().copied()),
        )
    };
    let f = |a| assert_eq!(run_with_discover_cfg(a, |_| unreachable!(), false), ExitCode::from(2));
    f(cli(&["--corpus-dir", es, "--cache-dir", ed.join("s").to_str().unwrap()], rs));
    f(cli(&["--fuzz", "0"], rs));
    f(cli(&["--corpus-dir", es, "--known-bugs-out", j("n").to_str().unwrap()], rs));
    f(cli(&["--filter", "never_matches_curated_case"], rs));
    f(cli(&["--fuzz", "1"], j("m").to_str().unwrap()));
    #[cfg(unix)]
    {
        fs::create_dir_all(&cd).unwrap();
        let l = j("l");
        std::os::unix::fs::symlink(&cd, &l).unwrap();
        let w = l.to_str().unwrap();
        f(cli(&["--fuzz", "1", "--shrink", "--witness-dir", w, "--cache-dir", cs], rs));
    }
    let (rp, dp) = (j("r"), j("d"));
    let nc = cli(&["--fuzz", "1", "--mode", "strict", "--json-report", rp.to_str().unwrap()], rs);
    let mut det = cli(&["--fuzz", "1", "--repo", "a/b", "--branch", "d", "--env-profile", "p"], rs);
    det.semantics_detail_out = Some(dp.clone());
    assert_eq!(run_with_discover_cfg(nc, |_| unreachable!(), false), ExitCode::SUCCESS);
    assert_eq!(run_with_discover_cfg(det, TelemetryContext::discover, false), ExitCode::SUCCESS);
    let rd = |p: &PathBuf| fs::read_to_string(p).unwrap();
    let mut rep: DifferentialReport = serde_json::from_str(&rd(&rp)).unwrap();
    let d: serde_json::Value = serde_json::from_str(rd(&dp).trim()).unwrap();
    assert!(rep.counts.total == 1 && rep.lean_mode == LeanTraceMode::StrictVerbatim);
    assert!(d["repo"] == "a/b" && d["branch"] == "d" && d["environment_profile"] == "p");
    let (p, mut a) = (Some(tmp.path().to_path_buf()), cli(&[], rs));
    for (jr, sd, kb) in [(p.clone(), None, None), (None, p.clone(), None), (None, None, p)] {
        let c = Some(TelemetryContext::discover(&root));
        (a.json_report, a.semantics_detail_out, a.known_bugs_out) = (jr, sd, kb);
        assert_eq!(write_outputs_and_exit_code(&a, &rep, c, None, None), ExitCode::from(2));
    }
    rep.counts.total = 0;
    assert_eq!(write_outputs_and_exit_code(&a, &rep, None, None, None), ExitCode::from(2));
}
