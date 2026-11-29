// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! CLI argument parsing and validation helpers for `itree-diff`.

use super::*;

#[derive(Clone, Copy, Debug, ValueEnum)]
pub(super) enum CliLeanMode {
    Strict,
    Compositional,
}

impl From<CliLeanMode> for LeanTraceMode {
    fn from(m: CliLeanMode) -> Self {
        match m {
            CliLeanMode::Strict => Self::StrictVerbatim,
            CliLeanMode::Compositional => Self::CompositionalITree,
        }
    }
}

#[derive(Debug, Parser)]
#[command(
    name = "itree-diff",
    about = "4-way observable-trace (ITree) differential tester, fuzzer, and 1-minimal shrinker"
)]
pub(super) struct CliArgs {
    /// Run the curated 6-category differential corpus.
    #[arg(long)]
    pub(super) corpus: bool,

    /// Generate and differentially test N deterministic multi-call programs.
    #[arg(long, value_name = "N")]
    pub(super) fuzz: Option<usize>,

    /// Deterministic PRNG seed for `--fuzz`.
    #[arg(long, default_value_t = 0xA11E_A101)]
    pub(super) seed: u64,

    /// Shrink any critical divergence to a verified 1-minimal witness artifact
    /// (suppresses witness emission and reports a secondary `shrink-witness`
    /// error if the shrink budget is exhausted before 1-minimality).
    #[arg(long)]
    pub(super) shrink: bool,

    /// Directory to write verified 1-minimal witness artifacts when `--shrink`
    /// succeeds.
    #[arg(long)]
    pub(super) witness_dir: Option<PathBuf>,

    /// Explicit directory for content-keyed capture, Miri, and Lean caches.
    #[arg(long)]
    pub(super) cache_dir: Option<PathBuf>,

    /// Explicit `anneal/` (or repository) root directory (overrides
    /// `ANNEAL_ROOT` and compile-time `CARGO_MANIFEST_DIR` for relocated
    /// binaries).
    #[arg(long, value_name = "PATH")]
    pub(super) anneal_root: Option<PathBuf>,

    /// Optional directory containing `.json`/`.jsonl` [`FuzzProgram`] seed
    /// artifacts (also read from `ANNEAL_CORPUS_DIR`).
    #[arg(long, value_name = "PATH")]
    pub(super) corpus_dir: Option<PathBuf>,

    /// Write structured JSON report to `<PATH>`.
    #[arg(long)]
    pub(super) json_report: Option<PathBuf>,

    /// Write `anneal-itree-semantic-detail/v1` JSONL telemetry to `<PATH>`.
    #[arg(long, value_name = "PATH")]
    pub(super) semantics_detail_out: Option<PathBuf>,

    /// Write deduplicated `anneal-known-bug/v1` record(s) to `<PATH>`
    /// (`.jsonl`/`.ndjson` emits one row per canonical bug retaining export
    /// provenance, or a summary line when empty; `.json` emits a structured
    /// `anneal-known-bugs/v1` envelope).
    #[arg(long, value_name = "PATH")]
    pub(super) known_bugs_out: Option<PathBuf>,

    /// Repository override for emitted telemetry (e.g. `google/zerocopy`).
    #[arg(long)]
    pub(super) repo: Option<String>,

    /// Branch override for emitted telemetry (e.g. `main` or `unstable`).
    #[arg(long)]
    pub(super) branch: Option<String>,

    /// Environment profile override for emitted telemetry.
    #[arg(long)]
    pub(super) env_profile: Option<String>,

    /// Lean trace driver mode (`strict` or `compositional`).
    #[arg(long, value_enum, default_value_t = CliLeanMode::Compositional)]
    pub(super) mode: CliLeanMode,

    /// Optional substring filter over corpus case IDs.
    #[arg(long)]
    pub(super) filter: Option<String>,

    /// Fail closed with exit code 2 if Miri is unavailable at startup (and
    /// exit code 1 if any case degrades without Miri).
    #[arg(long)]
    pub(super) require_miri: bool,

    /// Disable Miri authority execution.
    #[arg(long)]
    pub(super) no_miri: bool,

    /// Disable Lean authority execution.
    #[arg(long)]
    pub(super) no_lean: bool,
}

pub(super) fn should_run_curated_corpus(args: &CliArgs) -> bool {
    // Only explicit CLI `--fuzz` or `--corpus-dir` skips the default curated
    // corpus when `--corpus` is omitted; an ambient `ANNEAL_CORPUS_DIR` adds
    // seeds without silently suppressing curated corpus checks.
    args.corpus || (args.fuzz.is_none() && args.corpus_dir.is_none())
}

pub(super) fn normalize_branch_override(raw: &str) -> Result<String, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() || trimmed.chars().any(char::is_whitespace) {
        return Err("branch must be non-empty without internal whitespace".to_string());
    }
    Ok(trimmed.to_string())
}

pub(super) fn apply_branch_override(ctx: &mut TelemetryContext, branch: String) {
    let is_main = branch == "main";
    ctx.branch = branch;
    ctx.branch_scope = if is_main { "main".to_string() } else { "unstable_only".to_string() };
    ctx.exposed_on_main = is_main;
}

pub(super) fn validate_distinct_cli_paths(
    args: &CliArgs,
    corpus_dir: Option<&std::path::Path>,
) -> Result<(), String> {
    let mut output_paths: Vec<(&str, &std::path::Path)> = Vec::new();
    if let Some(p) = args.json_report.as_deref() {
        output_paths.push(("--json-report", p));
    }
    if let Some(p) = args.semantics_detail_out.as_deref() {
        output_paths.push(("--semantics-detail-out", p));
    }
    if let Some(p) = args.known_bugs_out.as_deref() {
        output_paths.push(("--known-bugs-out", p));
    }
    let mut managed_dirs: Vec<(&str, &std::path::Path)> = Vec::new();
    if let Some(d) = corpus_dir {
        managed_dirs.push(("--corpus-dir", d));
    }
    if let Some(d) = args.witness_dir.as_deref() {
        managed_dirs.push(("--witness-dir", d));
    }
    if let Some(d) = args.cache_dir.as_deref() {
        managed_dirs.push(("--cache-dir", d));
    }
    validate_distinct_output_paths_with_dirs(&output_paths, &managed_dirs)
}
