// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! CLI driver (`itree-diff`) for multi-step & multi-call observable-trace
//! differential testing, deterministic fuzzing, and 1-minimal shrinking.

use std::{fs, path::PathBuf, process::ExitCode};

use anneal_itree_diff::{
    DifferentialConfig, DifferentialEngine, DifferentialReport,
    corpus::curated_corpus,
    dedup::{BugRegistry, dialect_key_for_mode},
    filter_corpus_cases,
    lean_trace_runner::LeanTraceMode,
    load_fuzz_programs_from_dir, resolve_anneal_root,
    telemetry::{
        KnownBugsExport, SemanticDetailRecord, TelemetryContext, record_report_telemetry_witnesses,
        try_normalize_repo_slug,
    },
    validate_cli_run_plan_with_corpus_dir, validate_distinct_output_paths_with_dirs,
};
use clap::{Parser, ValueEnum};

#[path = "itree_diff/cli.rs"]
mod cli;
#[path = "itree_diff/output.rs"]
mod output;
#[cfg(test)]
#[path = "itree_diff/tests_overrides.rs"]
mod tests_overrides;
#[cfg(test)]
#[path = "itree_diff/tests_paths.rs"]
mod tests_paths;

use self::{cli::*, output::*};

fn main() -> ExitCode {
    run_with_discover_cfg(CliArgs::parse(), TelemetryContext::discover, true)
}

fn run_with_discover_cfg<F>(
    args: CliArgs,
    mut discover_ctx: F,
    honor_env_require_miri: bool,
) -> ExitCode
where
    F: FnMut(&std::path::Path) -> TelemetryContext,
{
    let corpus_dir = args.corpus_dir.clone().or_else(|| {
        std::env::var_os("ANNEAL_CORPUS_DIR").filter(|v| !v.is_empty()).map(PathBuf::from)
    });
    let run_corpus = should_run_curated_corpus(&args);

    if let Err(e) = validate_cli_run_plan_with_corpus_dir(
        run_corpus,
        corpus_dir.is_some(),
        args.filter.as_deref(),
        args.fuzz,
        args.shrink,
        args.witness_dir.is_some(),
    ) {
        eprintln!("error: {e}");
        return ExitCode::from(2);
    }

    if let Err(e) = validate_distinct_cli_paths(&args, corpus_dir.as_deref()) {
        eprintln!("error: {e}");
        return ExitCode::from(2);
    }
    let validated_repo_override = match args.repo.as_deref() {
        Some(raw) => match try_normalize_repo_slug(raw) {
            Ok(slug) => Some(slug),
            Err(e) => {
                eprintln!("error: invalid --repo override {raw:?}: {e}");
                return ExitCode::from(2);
            }
        },
        None => None,
    };
    let validated_branch_override = match args.branch.as_deref() {
        Some(raw) => match normalize_branch_override(raw) {
            Ok(branch) => Some(branch),
            Err(e) => {
                eprintln!("error: invalid --branch override {raw:?}: {e}");
                return ExitCode::from(2);
            }
        },
        None => None,
    };

    let selected_corpus = if run_corpus {
        match filter_corpus_cases(curated_corpus(), args.filter.as_deref()) {
            Ok(cases) => Some(cases),
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::from(2);
            }
        }
    } else {
        None
    };

    let anneal_root = match resolve_anneal_root(args.anneal_root.as_deref()) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("error: cannot locate anneal workspace root: {e}");
            return ExitCode::from(2);
        }
    };

    let seed_programs = match corpus_dir {
        Some(ref dir) => match load_fuzz_programs_from_dir(dir) {
            Ok(seeds) => {
                if seeds.is_empty() && selected_corpus.is_none() && args.fuzz.is_none() {
                    eprintln!(
                        "error: explicit --corpus-dir {} contained no supported seed programs and neither --corpus nor --fuzz was passed",
                        dir.display()
                    );
                    return ExitCode::from(2);
                }
                seeds
            }
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::from(2);
            }
        },
        None => Vec::new(),
    };

    // Capture build provenance and checkout cleanliness before preparing caches
    // or writing `--shrink --witness-dir` / `--json-report` artifacts.
    let pre_run_telemetry_ctx = (args.semantics_detail_out.is_some()
        || args.known_bugs_out.is_some())
    .then(|| discover_ctx(&anneal_root));

    let mut cfg = DifferentialConfig::for_workspace_with_cache(anneal_root, args.cache_dir.clone());
    cfg.enable_miri = !args.no_miri;
    if honor_env_require_miri {
        if args.require_miri {
            cfg.require_miri = true;
        }
    } else {
        cfg.require_miri = args.require_miri;
    }
    cfg.enable_lean = !args.no_lean;
    cfg.lean_mode = args.mode.into();
    cfg.shrink_on_divergence = args.shrink;
    cfg.witness_dir = args.witness_dir.clone();

    let engine = match DifferentialEngine::prepare(cfg) {
        Ok(e) => e,
        Err(e) => {
            eprintln!("error: failed to initialize differential engine: {e}");
            return ExitCode::from(2);
        }
    };

    let mut all_cases = Vec::new();
    let mut all_witnesses = Vec::new();
    let mut seen_witness_stems = std::collections::BTreeSet::new();

    if let Some(corpus) = selected_corpus {
        let rep = engine.run_cases(&corpus);
        all_cases.extend(rep.cases);
        all_witnesses.extend(rep.witnesses);
    }

    if !seed_programs.is_empty() {
        let rep = engine.run_fuzz_programs_with_seen(&seed_programs, &mut seen_witness_stems);
        let base_idx = all_cases.len();
        all_cases.extend(rep.cases);
        all_witnesses.extend(rep.witnesses.into_iter().map(|mut w| {
            w.report_index = w.report_index.map(|idx| base_idx + idx);
            w
        }));
    }

    if let Some(fuzz_n) = args.fuzz {
        let generated = anneal_itree_diff::fuzzer::generate_fuzz_batch(args.seed, fuzz_n);
        let rep = engine.run_fuzz_programs_with_seen(&generated, &mut seen_witness_stems);
        let base_idx = all_cases.len();
        all_cases.extend(rep.cases);
        all_witnesses.extend(rep.witnesses.into_iter().map(|mut w| {
            w.report_index = w.report_index.map(|idx| base_idx + idx);
            w
        }));
    }

    let combined = DifferentialReport::from_cases(
        &engine.miri_status,
        engine.miri.is_some(),
        engine.config.require_miri,
        &engine.mir_eval_status,
        engine.config.lean_mode,
        all_cases,
        all_witnesses,
    );

    write_outputs_and_exit_code(
        &args,
        &combined,
        pre_run_telemetry_ctx,
        validated_repo_override,
        validated_branch_override,
    )
}

#[cfg(test)]
mod bin_tests {
    use clap::error::ErrorKind;

    use super::*;

    #[test]
    fn cli_help_unknown_flag_and_run_preflight_rejections_exit_2() {
        assert_eq!(
            CliArgs::try_parse_from(["itree-diff", "--help"]).unwrap_err().kind(),
            ErrorKind::DisplayHelp
        );
        assert_eq!(
            CliArgs::try_parse_from(["itree-diff", "--no-such-flag"]).unwrap_err().kind(),
            ErrorKind::UnknownArgument
        );

        let tmp = tempfile::tempdir().unwrap();
        let dup = tmp.path().join("same.json").to_string_lossy().into_owned();
        let missing = tmp.path().join("missing").to_string_lossy().into_owned();
        let cases: Vec<Vec<&str>> = vec![
            vec!["itree-diff", "--fuzz", "0"],
            vec!["itree-diff", "--witness-dir", &missing],
            vec!["itree-diff", "--json-report", &dup, "--known-bugs-out", &dup],
            vec!["itree-diff", "--repo", "bad_repo"],
            vec!["itree-diff", "--branch", "main extra"],
            vec!["itree-diff", "--corpus", "--filter", "__nonexistent_case_xyz__"],
            vec!["itree-diff", "--anneal-root", &missing],
        ];
        for argv in cases {
            let args = CliArgs::parse_from(argv.iter().copied());
            let rc = run_with_discover_cfg(args, |_| unreachable!("exit before discover"), false);
            assert_eq!(rc, ExitCode::from(2), "argv={argv:?}");
        }
    }

    #[test]
    fn run_with_discover_cfg_rejects_empty_and_missing_corpus_dir_with_exit_2() {
        let tmp = tempfile::tempdir().unwrap();
        let root = resolve_anneal_root(None).expect("locate anneal root");
        let (empty, missing, kb) =
            (tmp.path().join("empty"), tmp.path().join("missing"), tmp.path().join("kb.json"));
        fs::create_dir_all(&empty).unwrap();
        let (r_arg, kb_arg) = (
            format!("--anneal-root={}", root.display()),
            format!("--known-bugs-out={}", kb.display()),
        );

        for dir in [&empty, &missing] {
            let d_arg = format!("--corpus-dir={}", dir.display());
            let args = CliArgs::parse_from(["itree-diff", &r_arg, &d_arg, &kb_arg]);
            let rc = run_with_discover_cfg(args, |_| unreachable!("exit before discover"), true);
            assert_eq!(rc, ExitCode::from(2), "dir={dir:?}");
            assert!(!kb.exists());
        }
    }
}
