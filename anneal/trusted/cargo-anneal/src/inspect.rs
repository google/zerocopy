// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Thin OS I/O shell for `cargo anneal inspect` wrapping the pure
//! [`crate::core::inspect`] verification, comparison, and rendering engine.

#[cfg(unix)]
use std::os::fd::{AsRawFd as _, FromRawFd as _, OwnedFd};
#[cfg(unix)]
use std::os::unix::ffi::OsStrExt as _;
use std::{
    collections::BTreeSet,
    fs,
    io::{self, IsTerminal as _, Read as _, Write as _},
    path::{Component, Path, PathBuf},
    process::ExitCode,
};

use clap::{Args, ValueEnum};

use crate::{
    core::{
        digest::sha256_bytes,
        inspect::{
            diff::{ReceiptDiff, diff_receipts},
            profile::ArtifactAxis,
            render::{
                ArtifactVerificationSummary, InspectFormat, InspectSection, RenderOptions,
                render_diff, render_inspection,
            },
            schema::{
                InspectParseError, ParsedReceipt, PolicyRequirements, SpecClosureGolden,
                SpecModuleGolden, SuccessReceipt, UnknownFieldsPolicy,
                parse_and_validate_receipt_with_max_bytes, validate_spec_envelope_metadata,
            },
            strict_json::{
                DEFAULT_MAX_RECEIPT_JSON_BYTES, MAX_CONFIGURABLE_RECEIPT_JSON_BYTES, StrictJsonDom,
                validate_max_receipt_json_bytes,
            },
        },
        sanitize::SanitizedInline,
    },
    output::{ColorChoice, EnvSnapshot, resolve_stream_style},
    sys_util::SafeFs,
};

const MAX_ARTIFACT_FILE_BYTES: u64 = 128 * 1024 * 1024;
const MAX_LEDGER_BYTES: u64 = 16 * 1024 * 1024;

/// CLI-facing output format selector converted into pure [`InspectFormat`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, ValueEnum)]
pub enum CliInspectFormat {
    #[default]
    Human,
    Ledger,
    Markdown,
    Json,
}

impl From<CliInspectFormat> for InspectFormat {
    fn from(value: CliInspectFormat) -> Self {
        match value {
            CliInspectFormat::Human => Self::Human,
            CliInspectFormat::Ledger => Self::Ledger,
            CliInspectFormat::Markdown => Self::Markdown,
            CliInspectFormat::Json => Self::Json,
        }
    }
}

/// CLI-facing unknown-field policy converted into pure [`UnknownFieldsPolicy`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, ValueEnum)]
pub enum CliUnknownFieldsPolicy {
    #[default]
    Warn,
    Deny,
}

impl From<CliUnknownFieldsPolicy> for UnknownFieldsPolicy {
    fn from(value: CliUnknownFieldsPolicy) -> Self {
        match value {
            CliUnknownFieldsPolicy::Warn => Self::Warn,
            CliUnknownFieldsPolicy::Deny => Self::Deny,
        }
    }
}

/// CLI-facing report section filter converted into pure [`InspectSection`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, ValueEnum)]
pub enum CliInspectSection {
    Summary,
    Assurance,
    Digests,
    Closures,
    Census,
    Warnings,
    Assumptions,
    Timing,
    UnknownFields,
}

impl From<CliInspectSection> for InspectSection {
    fn from(value: CliInspectSection) -> Self {
        match value {
            CliInspectSection::Summary => Self::Summary,
            CliInspectSection::Assurance => Self::Assurance,
            CliInspectSection::Digests => Self::Digests,
            CliInspectSection::Closures => Self::Closures,
            CliInspectSection::Census => Self::Census,
            CliInspectSection::Warnings => Self::Warnings,
            CliInspectSection::Assumptions => Self::Assumptions,
            CliInspectSection::Timing => Self::Timing,
            CliInspectSection::UnknownFields => Self::UnknownFields,
        }
    }
}

/// Offline verification receipt inspector (`cargo anneal inspect`).
#[derive(Args, Clone, Debug)]
pub struct InspectArgs {
    /// Path to Receipt Schema v3 JSON file, or `-` to read stdin.
    #[arg(value_name = "RECEIPT", required_unless_present = "diff")]
    pub receipt: Option<PathBuf>,
    /// Compare two Receipt Schema v3 JSON files (`<BASE> <HEAD>`).
    #[arg(long, num_args = 2, value_names = ["BASE", "HEAD"], conflicts_with = "receipt")]
    pub diff: Option<Vec<PathBuf>>,
    /// Output format (`human`, `ledger`, `markdown`, or `json`).
    #[arg(long, value_enum, default_value_t = CliInspectFormat::Human)]
    pub format: CliInspectFormat,
    /// Verify retained artifacts directory against recorded receipt digests.
    #[arg(long, value_name = "DIR", conflicts_with = "diff")]
    pub verify_artifacts: Option<PathBuf>,
    /// Require retained evidence files to be complete with zero missing paths.
    #[arg(long, requires = "verify_artifacts")]
    pub require_exact_artifacts: bool,
    /// Policy for unrecognized JSON fields (`warn` fails default validation
    /// with `exit 1` unless `--passive` is set; `deny` fails with `exit 2`).
    #[arg(long, value_enum, default_value_t = CliUnknownFieldsPolicy::Warn)]
    pub unknown_fields: CliUnknownFieldsPolicy,
    /// Fail (`exit 1`) if rendered deterministic ledger differs from `FILE`.
    #[arg(long, value_name = "FILE")]
    pub compare_ledger: Option<PathBuf>,
    /// Atomically write output to `FILE` instead of stdout.
    #[arg(long, value_name = "FILE")]
    pub output: Option<PathBuf>,
    /// Print full 64-character SHA-256 digests instead of 12-char prefixes.
    #[arg(long)]
    pub full_digests: bool,
    /// Restrict human output to specific sections.
    #[arg(long = "section", value_enum, conflicts_with = "diff")]
    pub section: Vec<CliInspectSection>,
    /// Passive viewer mode: disable terminal probes and ignore single-receipt
    /// status/taint gates as well as warn-mode unrecognized-field policy gates
    /// in both single-receipt and `--diff` modes (structural invariant
    /// violations, artifact mismatches, and `--compare-ledger` diffs still exit
    /// `1`).
    #[arg(
        long,
        conflicts_with_all = [
            "check",
            "require_untainted",
            "require_crate_scope",
            "require_containment",
            "require_kernel_replay",
            "allowed_axioms",
            "allowed_unstable_features",
            "forbid_incomplete_unstable_features",
            "require_exact_artifacts",
            "no_regressions",
            "require_unchanged_specs",
        ]
    )]
    pub passive: bool,
    /// Enforce passing, untainted, recognized verification checks (enabled by
    /// default; retained for compatibility; pass `--passive` to opt out).
    #[arg(long, conflicts_with = "diff")]
    pub check: bool,
    /// Exit `1` unless `taint_reasons` is empty.
    #[arg(long, conflicts_with = "diff")]
    pub require_untainted: bool,
    /// Exit `1` unless whole-crate verification scope was used.
    #[arg(long, conflicts_with = "diff")]
    pub require_crate_scope: bool,
    /// Exit `1` unless elaboration ran under OS sandbox containment.
    #[arg(long, conflicts_with = "diff")]
    pub require_containment: bool,
    /// Exit `1` unless at least `N` replay kernels passed.
    #[arg(long, value_name = "N", conflicts_with = "diff")]
    pub require_kernel_replay: Option<u64>,
    /// Comma-separated axiom names permitted in `audit.axioms`.
    #[arg(long, value_delimiter = ',', value_name = "AXIOM", conflicts_with = "diff")]
    pub allowed_axioms: Option<Vec<String>>,
    /// Comma-separated unstable features a tainted receipt may allow and
    /// observe. Admits the `unmodeled_unstable_features` taint and no other.
    #[arg(
        long,
        value_delimiter = ',',
        value_name = "FEATURE",
        value_parser = parse_feature_name_arg,
        conflicts_with_all = ["diff", "require_untainted"]
    )]
    pub allowed_unstable_features: Option<Vec<String>>,
    /// Exit `1` if the receipt enables any unstable feature that `rustc`
    /// marks incomplete.
    #[arg(long, conflicts_with = "diff")]
    pub forbid_incomplete_unstable_features: bool,
    /// Exit `1` on any Tier A assurance regression between `--diff` receipts.
    #[arg(long, requires = "diff")]
    pub no_regressions: bool,
    /// Treat specification changes in `--diff` as Tier A regressions and exit
    /// `1` when any Tier A regression is detected.
    #[arg(long, requires = "diff")]
    pub require_unchanged_specs: bool,
    /// Maximum receipt JSON size in bytes (`64 MiB` by default, up to `1 GiB`).
    #[arg(
        long,
        default_value_t = DEFAULT_MAX_RECEIPT_JSON_BYTES as u64,
        value_name = "BYTES",
        value_parser = parse_max_receipt_bytes_arg
    )]
    pub max_receipt_bytes: u64,
}

fn parse_max_receipt_bytes_arg(raw: &str) -> Result<u64, String> {
    let bytes: u64 = raw.parse().map_err(|_| {
        format!("invalid `--max-receipt-bytes` value {raw:?}: expected a positive integer")
    })?;
    validate_max_receipt_json_bytes(bytes)?;
    Ok(bytes)
}

fn parse_feature_name_arg(raw: &str) -> Result<String, String> {
    if crate::core::identifiers::is_feature_name(raw) {
        Ok(raw.to_owned())
    } else {
        Err(format!("invalid feature name {raw:?}: expected [a-z][a-z0-9_]*"))
    }
}

impl InspectArgs {
    /// Enforce CLI cross-argument invariants at parse time.
    pub fn validate(&self, mut command: clap::Command) -> Result<(), clap::Error> {
        if let Some(paths) = &self.diff
            && paths.len() == 2
            && paths[0] == Path::new("-")
            && paths[1] == Path::new("-")
        {
            return Err(command.error(
                clap::error::ErrorKind::ValueValidation,
                "cannot read both `--diff` inputs from stdin (`-`)",
            ));
        }
        Ok(())
    }
}

/// Execute `cargo anneal inspect`.
pub fn main(
    args: InspectArgs,
    color: crate::output::ColorChoice,
    quiet: bool,
    verbose: bool,
) -> ExitCode {
    match run(&args, color, quiet, verbose) {
        Ok(code) => code,
        Err(err) => {
            eprintln!("error: {}", SanitizedInline(err.message()));
            ExitCode::from(err.exit_code() as u8)
        }
    }
}

fn run(
    args: &InspectArgs,
    color: crate::output::ColorChoice,
    quiet: bool,
    verbose: bool,
) -> Result<ExitCode, InspectParseError> {
    let max_receipt_bytes = validate_max_receipt_json_bytes(args.max_receipt_bytes)
        .map_err(InspectParseError::Operational)?;
    let render_opts = build_render_options(args, color, quiet, verbose);

    if let Some(diff_paths) = &args.diff {
        if diff_paths.len() != 2 {
            return Err(InspectParseError::Operational(
                "`--diff` requires exactly two receipt paths".into(),
            ));
        }
        let base_bytes = read_receipt_input(&diff_paths[0], max_receipt_bytes)?;
        let head_bytes = read_receipt_input(&diff_paths[1], max_receipt_bytes)?;
        let base = parse_and_validate_receipt_with_max_bytes(&base_bytes, max_receipt_bytes)?;
        let head = parse_and_validate_receipt_with_max_bytes(&head_bytes, max_receipt_bytes)?;
        let unknown_policy = UnknownFieldsPolicy::from(args.unknown_fields);
        if unknown_policy == UnknownFieldsPolicy::Warn {
            warn_unknown_fields("base receipt", &base.unrecognized_fields);
            warn_unknown_fields("head receipt", &head.unrecognized_fields);
        } else if !base.unrecognized_fields.is_empty() || !head.unrecognized_fields.is_empty() {
            let mut combined = base.unrecognized_fields.clone();
            combined.extend(head.unrecognized_fields.iter().cloned());
            combined.sort();
            combined.dedup();
            return Err(InspectParseError::Operational(format!(
                "unrecognized field(s) rejected by --unknown-fields=deny: {}",
                SanitizedInline(&combined.join(", "))
            )));
        }
        let diff: ReceiptDiff = diff_receipts(&base, &head, args.require_unchanged_specs);
        let output_text = render_diff(&diff, &render_opts);
        if let Some(expected_ledger) = &args.compare_ledger {
            let actual_ledger = render_diff(
                &diff,
                &RenderOptions { format: InspectFormat::Ledger, ..RenderOptions::default() },
            );
            compare_ledger_file(expected_ledger, &actual_ledger)?;
        }
        emit_output(args.output.as_deref(), &output_text)?;
        let has_invalid =
            !base.invariant_violations.is_empty() || !head.invariant_violations.is_empty();
        if has_invalid {
            eprintln!(
                "inspect diff failed: receipt envelope invariant violation(s) ({} base, {} head)",
                base.invariant_violations.len(),
                head.invariant_violations.len(),
            );
        }
        let unknown_warn_fail = unknown_policy == UnknownFieldsPolicy::Warn
            && !args.passive
            && (!base.unrecognized_fields.is_empty() || !head.unrecognized_fields.is_empty());
        if unknown_warn_fail {
            eprintln!(
                "inspect diff failed policy check: unrecognized receipt field(s) under --unknown-fields=warn (pass --passive to ignore)"
            );
        }
        if has_invalid
            || unknown_warn_fail
            || ((args.no_regressions || args.require_unchanged_specs) && diff.has_regressions)
        {
            return Ok(ExitCode::from(1));
        }
        return Ok(ExitCode::SUCCESS);
    }

    let path = args
        .receipt
        .as_deref()
        .ok_or_else(|| InspectParseError::Operational("missing receipt path argument".into()))?;
    let bytes = read_receipt_input(path, max_receipt_bytes)?;
    let mut env = parse_and_validate_receipt_with_max_bytes(&bytes, max_receipt_bytes)?;

    let unknown_policy = UnknownFieldsPolicy::from(args.unknown_fields);
    if unknown_policy == UnknownFieldsPolicy::Deny && !env.unrecognized_fields.is_empty() {
        return Err(InspectParseError::Operational(format!(
            "unrecognized field(s) rejected by --unknown-fields=deny: {}",
            SanitizedInline(&env.unrecognized_fields.join(", "))
        )));
    }
    if unknown_policy == UnknownFieldsPolicy::Warn {
        warn_unknown_fields("receipt", &env.unrecognized_fields);
    }

    let artifact_check = if let Some(dir) = &args.verify_artifacts {
        let summary = verify_retained_artifacts(
            dir,
            &env.receipt,
            &bytes,
            &env.receipt_sha256,
            args.require_exact_artifacts,
            max_receipt_bytes,
        )?;
        if summary.exact_match && summary.checked_files > 0 {
            env.profile.artifacts = ArtifactAxis::VerifiedLocal {
                path: summary.directory.clone(),
                checked_files: summary.checked_files,
            };
        }
        Some(summary)
    } else {
        None
    };

    let policy = PolicyRequirements {
        check: !args.passive,
        require_untainted: !args.passive || args.require_untainted,
        require_crate_scope: args.require_crate_scope,
        require_containment: args.require_containment,
        require_kernel_replay: args.require_kernel_replay,
        allowed_axioms: args.allowed_axioms.as_ref().map(|list| list.iter().cloned().collect()),
        allowed_unstable_features: args
            .allowed_unstable_features
            .as_ref()
            .map(|list| list.iter().cloned().collect()),
        forbid_incomplete_unstable_features: args.forbid_incomplete_unstable_features,
        unknown_fields: unknown_policy,
    };
    let mut policy_violations = env.evaluate_policy(&policy);
    if let Some(ref check) = artifact_check
        && !check.exact_match
    {
        policy_violations.extend(check.failures.clone());
    }

    if let Some(expected_ledger) = &args.compare_ledger {
        let actual_ledger = render_inspection(
            &env,
            artifact_check.as_ref(),
            &policy_violations,
            &RenderOptions { format: InspectFormat::Ledger, ..RenderOptions::default() },
        );
        compare_ledger_file(expected_ledger, &actual_ledger)?;
    }

    let rendered =
        render_inspection(&env, artifact_check.as_ref(), &policy_violations, &render_opts);
    emit_output(args.output.as_deref(), &rendered)?;

    if policy_violations.is_empty() { Ok(ExitCode::SUCCESS) } else { Ok(ExitCode::from(1)) }
}

fn resolve_inspect_use_color(
    passive: bool,
    has_output_file: bool,
    format: InspectFormat,
    color: ColorChoice,
    is_tty: impl FnOnce() -> bool,
    env: &EnvSnapshot,
) -> bool {
    if format != InspectFormat::Human {
        return false;
    }
    match color {
        ColorChoice::Always => true,
        ColorChoice::Never => false,
        ColorChoice::Auto => {
            if passive || has_output_file {
                return false;
            }
            resolve_stream_style(color, is_tty(), None, env).ansi_color
        }
    }
}

fn build_render_options(
    args: &InspectArgs,
    color: ColorChoice,
    quiet: bool,
    verbose: bool,
) -> RenderOptions {
    let format = InspectFormat::from(args.format);
    let env = EnvSnapshot::capture();
    let use_color = resolve_inspect_use_color(
        args.passive,
        args.output.is_some(),
        format,
        color,
        || io::stdout().is_terminal(),
        &env,
    );
    let sections = if args.section.is_empty() {
        None
    } else {
        Some(args.section.iter().copied().map(InspectSection::from).collect::<BTreeSet<_>>())
    };
    RenderOptions { format, use_color, full_digests: args.full_digests, quiet, verbose, sections }
}

fn warn_unknown_fields(label: &str, fields: &[String]) {
    if !fields.is_empty() {
        eprintln!(
            "WARNING: ignoring unrecognized field(s) in {label}: {}",
            SanitizedInline(&fields.join(", "))
        );
    }
}

fn read_receipt_input(path: &Path, max_bytes: usize) -> Result<Vec<u8>, InspectParseError> {
    if path == Path::new("-") {
        let mut buf = Vec::new();
        let limit = (max_bytes as u64).saturating_add(1);
        io::stdin()
            .lock()
            .take(limit)
            .read_to_end(&mut buf)
            .map_err(|e| InspectParseError::Operational(format!("cannot read stdin: {e}")))?;
        if buf.len() > max_bytes {
            let msg = if max_bytes < MAX_CONFIGURABLE_RECEIPT_JSON_BYTES {
                format!(
                    "stdin receipt exceeds {max_bytes}-byte limit (pass `--max-receipt-bytes` up \
                     to {MAX_CONFIGURABLE_RECEIPT_JSON_BYTES} to raise it)"
                )
            } else {
                format!("stdin receipt exceeds {max_bytes}-byte limit")
            };
            return Err(InspectParseError::Operational(msg));
        }
        return Ok(buf);
    }
    SafeFs::read_regular_nofollow_capped(path, max_bytes as u64, "inspect").map_err(|e| {
        if (e.message.contains("exceeds") || e.message.contains("exceeded"))
            && max_bytes < MAX_CONFIGURABLE_RECEIPT_JSON_BYTES
        {
            InspectParseError::Operational(format!(
                "{} (pass `--max-receipt-bytes` up to {MAX_CONFIGURABLE_RECEIPT_JSON_BYTES} to \
                 raise it)",
                e.message
            ))
        } else {
            InspectParseError::Operational(e.message)
        }
    })
}

fn compare_ledger_file(path: &Path, actual: &str) -> Result<(), InspectParseError> {
    let expected = SafeFs::read_regular_string_capped(path, MAX_LEDGER_BYTES, "inspect")
        .map_err(|e| InspectParseError::Operational(e.message))?;
    if expected != actual {
        return Err(InspectParseError::Policy(format!(
            "rendered ledger differs from expected ledger at {}",
            path.display()
        )));
    }
    Ok(())
}

fn emit_output(dest: Option<&Path>, text: &str) -> Result<(), InspectParseError> {
    match dest {
        None => {
            let mut stdout = io::stdout().lock();
            match stdout.write_all(text.as_bytes()).and_then(|()| stdout.flush()) {
                Ok(()) => Ok(()),
                Err(e) if e.kind() == io::ErrorKind::BrokenPipe => Ok(()),
                Err(e) => Err(InspectParseError::Operational(format!("cannot write stdout: {e}"))),
            }
        }
        Some(path) => {
            if let Some(meta) = SafeFs::probe_symlink_metadata(path, "inspect")
                .map_err(|e| InspectParseError::Operational(e.message))?
                && (meta.file_type().is_symlink() || !meta.file_type().is_file())
            {
                return Err(InspectParseError::Operational(format!(
                    "refusing symlink or non-regular output destination: {}",
                    path.display()
                )));
            }
            let parent =
                path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
            let name = path.file_name().and_then(|n| n.to_str()).ok_or_else(|| {
                InspectParseError::Operational(format!("non-UTF-8 output path: {}", path.display()))
            })?;
            let (guard, mut file) = SafeFs::create_unique_temp(parent, name, "inspect")
                .map_err(|e| InspectParseError::Operational(e.message))?;
            file.write_all(text.as_bytes())
                .and_then(|()| file.flush())
                .map_err(|e| InspectParseError::Operational(format!("write temp output: {e}")))?;
            drop(file);
            fs::rename(guard.path(), path)
                .map_err(|e| InspectParseError::Operational(format!("rename output: {e}")))?;
            guard.disarm();
            Ok(())
        }
    }
}

fn is_safe_artifact_rel_path(rel: &str) -> bool {
    !rel.is_empty()
        && !rel.contains('\\')
        && Path::new(rel).components().all(|c| matches!(c, Component::Normal(_)))
}

#[cfg(unix)]
fn c_path_component(os: &std::ffi::OsStr, label: &str) -> Result<std::ffi::CString, String> {
    std::ffi::CString::new(os.as_bytes())
        .map_err(|_| format!("artifact path `{label}` contains interior NUL byte"))
}

#[cfg(unix)]
fn normalize_artifact_root(path: &Path) -> Result<std::borrow::Cow<'_, Path>, String> {
    use std::os::unix::ffi::OsStrExt;
    let bytes = path.as_os_str().as_bytes();
    // Trailing `/`, `/.`, or `/..` makes `lstat` and `open(..., O_NOFOLLOW)`
    // resolve a final symlink component; trim separators while preserving `/`
    // root and reject trailing `.` / `..` segments.
    let trimmed_len = bytes
        .iter()
        .rposition(|&b| b != b'/')
        .map_or(usize::from(!bytes.is_empty()), |idx| idx + 1);
    let trimmed = &bytes[..trimmed_len];
    let last_segment = trimmed.rsplit(|&b| b == b'/').next().unwrap_or(trimmed);
    if last_segment == b".." || (last_segment == b"." && trimmed != b".") {
        return Err(format!(
            "artifacts root must be a concrete non-dot directory path: {}",
            path.display()
        ));
    }
    if trimmed_len == bytes.len() {
        Ok(std::borrow::Cow::Borrowed(path))
    } else {
        Ok(std::borrow::Cow::Borrowed(Path::new(std::ffi::OsStr::from_bytes(trimmed))))
    }
}

#[cfg(not(unix))]
fn normalize_artifact_root(path: &Path) -> Result<std::borrow::Cow<'_, Path>, String> {
    let Some(raw) = path.to_str() else {
        return Ok(std::borrow::Cow::Borrowed(path));
    };
    let prefix_len = match path.components().next() {
        Some(Component::Prefix(p)) => p.as_os_str().to_str().map_or(0, str::len),
        _ => 0,
    };
    let (prefix, rest) = raw.split_at(prefix_len);
    let trimmed = rest.trim_end_matches(['/', '\\']);
    let last_segment = trimmed.rsplit(['/', '\\']).next().unwrap_or(trimmed);
    if last_segment == ".." || (last_segment == "." && !(prefix.is_empty() && trimmed == ".")) {
        return Err(format!(
            "artifacts root must be a concrete non-dot directory path: {}",
            path.display()
        ));
    }
    if trimmed.is_empty() {
        if rest.is_empty() {
            Ok(std::borrow::Cow::Borrowed(path))
        } else {
            Ok(std::borrow::Cow::Owned(PathBuf::from(format!("{prefix}{}", &rest[..1]))))
        }
    } else if trimmed.len() == rest.len() {
        Ok(std::borrow::Cow::Borrowed(path))
    } else {
        Ok(std::borrow::Cow::Borrowed(Path::new(&raw[..prefix_len + trimmed.len()])))
    }
}

#[cfg(unix)]
fn read_artifact_under_dir(dir: &Path, rel: &str, max_bytes: u64) -> Result<Vec<u8>, String> {
    let dir = normalize_artifact_root(dir)?;
    let dir = dir.as_ref();
    if !is_safe_artifact_rel_path(rel) {
        return Err(format!("unsafe artifact relative path `{rel}`"));
    }
    let parts: Vec<&std::ffi::OsStr> = Path::new(rel)
        .components()
        .filter_map(|c| match c {
            Component::Normal(s) => Some(s),
            _ => None,
        })
        .collect();
    if parts.is_empty() {
        return Err(format!("empty artifact relative path `{rel}`"));
    }
    let c_root = c_path_component(dir.as_os_str(), &dir.display().to_string())?;
    // SAFETY: `c_root` is a valid NUL-terminated `CString` pointing to a live
    // buffer for the duration of the syscall.
    let root_fd = unsafe {
        libc::open(
            c_root.as_ptr(),
            libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
        )
    };
    if root_fd < 0 {
        let err = io::Error::last_os_error();
        return Err(format!("cannot open artifacts root {}: {err}", dir.display()));
    }
    // SAFETY: `root_fd >= 0` was just returned as a newly owned fd by `open`.
    let mut dir_fd = unsafe { OwnedFd::from_raw_fd(root_fd) };
    for parent_part in &parts[..parts.len() - 1] {
        let c_part = c_path_component(parent_part, rel)?;
        // SAFETY: `dir_fd` is an open directory fd and `c_part` is a valid
        // NUL-terminated `CString` alive for the syscall.
        let next_fd = unsafe {
            libc::openat(
                dir_fd.as_raw_fd(),
                c_part.as_ptr(),
                libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
            )
        };
        if next_fd < 0 {
            let err = io::Error::last_os_error();
            return Err(format!(
                "artifact intermediate dir `{}` check failed in `{rel}`: {err}",
                Path::new(parent_part).display()
            ));
        }
        // SAFETY: `next_fd >= 0` was just returned as a newly owned fd by
        // `openat`.
        dir_fd = unsafe { OwnedFd::from_raw_fd(next_fd) };
    }
    let c_leaf = c_path_component(parts[parts.len() - 1], rel)?;
    // SAFETY: `dir_fd` is an open directory fd and `c_leaf` is a valid
    // NUL-terminated `CString` alive for the syscall.
    let leaf_fd = unsafe {
        libc::openat(
            dir_fd.as_raw_fd(),
            c_leaf.as_ptr(),
            libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_NONBLOCK | libc::O_CLOEXEC,
        )
    };
    if leaf_fd < 0 {
        let err = io::Error::last_os_error();
        return Err(format!("artifact `{rel}` check failed: {err}"));
    }
    // SAFETY: `leaf_fd >= 0` was just returned as a newly owned fd by `openat`.
    let file = fs::File::from(unsafe { OwnedFd::from_raw_fd(leaf_fd) });
    let meta = file.metadata().map_err(|e| format!("artifact `{rel}` stat failed: {e}"))?;
    if !meta.is_file() {
        return Err(format!("artifact `{rel}` must be a regular file"));
    }
    if meta.len() > max_bytes {
        return Err(format!(
            "artifact `{rel}` exceeds {max_bytes}-byte cap ({} bytes)",
            meta.len()
        ));
    }
    let mut buf = Vec::with_capacity(meta.len().min(64 * 1024) as usize);
    let limit = max_bytes.saturating_add(1);
    file.take(limit)
        .read_to_end(&mut buf)
        .map_err(|e| format!("artifact `{rel}` read failed: {e}"))?;
    if (buf.len() as u64) > max_bytes {
        return Err(format!("artifact `{rel}` exceeded {max_bytes}-byte cap"));
    }
    Ok(buf)
}

/// Verify that `dir`, every intermediate component in `rel`, and the leaf file
/// are non-symlink filesystem entries of the expected kind.
#[cfg_attr(unix, allow(dead_code))]
fn validate_artifact_dir_chain(dir: &Path, rel: &str) -> Result<PathBuf, String> {
    let root_meta = SafeFs::probe_symlink_metadata(dir, "inspect")
        .map_err(|e| format!("artifacts directory check failed: {}", e.message))?
        .ok_or_else(|| format!("artifacts directory `{}` does not exist", dir.display()))?;
    if root_meta.file_type().is_symlink() || !root_meta.is_dir() {
        return Err(format!(
            "artifacts root `{}` must be a real directory (not a symlink)",
            dir.display()
        ));
    }
    let mut cur = dir.to_path_buf();
    let comps: Vec<&std::ffi::OsStr> = Path::new(rel)
        .components()
        .map(|c| match c {
            std::path::Component::Normal(s) => Ok(s),
            _ => Err(format!("unsafe artifact relative path `{rel}`")),
        })
        .collect::<Result<_, _>>()?;
    if comps.is_empty() {
        return Err(format!("unsafe artifact relative path `{rel}`"));
    }
    for (idx, comp) in comps.iter().enumerate() {
        cur.push(comp);
        let is_leaf = idx + 1 == comps.len();
        let meta = SafeFs::probe_symlink_metadata(&cur, "inspect")
            .map_err(|e| format!("artifact `{rel}` check failed: {}", e.message))?
            .ok_or_else(|| format!("missing artifact `{rel}`"))?;
        if meta.file_type().is_symlink() {
            return Err(format!("artifact `{rel}` traverses a symlink"));
        }
        if is_leaf {
            if !meta.is_file() {
                return Err(format!("artifact `{rel}` is not a regular file"));
            }
        } else if !meta.is_dir() {
            return Err(format!("artifact `{rel}` intermediate component is not a directory"));
        }
    }
    Ok(cur)
}

#[cfg(not(unix))]
fn read_artifact_under_dir(dir: &Path, rel: &str, max_bytes: u64) -> Result<Vec<u8>, String> {
    let dir = normalize_artifact_root(dir)?;
    if !is_safe_artifact_rel_path(rel) {
        return Err(format!("unsafe artifact relative path `{rel}`"));
    }
    let target = validate_artifact_dir_chain(dir.as_ref(), rel)?;
    SafeFs::read_regular_nofollow_capped(&target, max_bytes, "inspect")
        .map_err(|e| format!("artifact `{rel}` check failed: {}", e.message))
}

fn check_retained_result_json(
    dir: &Path,
    receipt_bytes: &[u8],
    receipt_sha256: &str,
    artifacts_field: Option<&str>,
    max_receipt_bytes: usize,
    failures: &mut Vec<String>,
    checked_files: &mut usize,
) {
    let cap = MAX_ARTIFACT_FILE_BYTES.max(max_receipt_bytes as u64);
    let dom_cap = (MAX_ARTIFACT_FILE_BYTES as usize).max(max_receipt_bytes);
    let bytes = match read_artifact_under_dir(dir, "result.json", cap) {
        Ok(b) => {
            *checked_files += 1;
            b
        }
        Err(msg) => {
            failures.push(msg);
            return;
        }
    };
    let actual_sha = sha256_bytes(&bytes);
    if actual_sha.eq_ignore_ascii_case(receipt_sha256) {
        return;
    }
    // `cargo anneal verify --artifacts <dir>` writes `result.json` in the
    // stage directory before retention, then sets `artifacts` on stdout.
    // Accept exact strict-JSON object equality once `artifacts` is stripped
    // from the inspected stdout receipt, provided retained `result.json` has
    // no `artifacts` override.
    if let Some(expected_artifacts) = artifacts_field
        && let Ok(mut receipt_val) =
            StrictJsonDom::parse_with_max_bytes(receipt_bytes, max_receipt_bytes)
        && let Ok(retained_val) = StrictJsonDom::parse_with_max_bytes(&bytes, dom_cap)
        && let (Some(receipt_obj), Some(retained_obj)) =
            (receipt_val.as_object_mut(), retained_val.as_object())
        && !retained_obj.contains_key("artifacts")
        && receipt_obj.get("artifacts").and_then(|v| v.as_str()) == Some(expected_artifacts)
    {
        receipt_obj.remove("artifacts");
        if *receipt_obj == *retained_obj {
            return;
        }
    }
    failures.push(format!(
        "artifact `result.json` SHA-256 mismatch: expected {receipt_sha256}, got {actual_sha}"
    ));
}

fn verify_retained_artifacts(
    dir: &Path,
    receipt: &ParsedReceipt,
    receipt_bytes: &[u8],
    receipt_sha256: &str,
    require_exact: bool,
    max_receipt_bytes: usize,
) -> Result<ArtifactVerificationSummary, InspectParseError> {
    let receipt_artifact_cap = MAX_ARTIFACT_FILE_BYTES.max(max_receipt_bytes as u64);
    let dir = normalize_artifact_root(dir).map_err(InspectParseError::Operational)?;
    let dir = dir.as_ref();
    let dir_meta = fs::symlink_metadata(dir).map_err(|e| {
        InspectParseError::Operational(format!(
            "cannot inspect artifacts dir {}: {e}",
            dir.display()
        ))
    })?;
    if dir_meta.file_type().is_symlink() || !dir_meta.file_type().is_dir() {
        return Err(InspectParseError::Operational(format!(
            "artifacts root must be a regular non-symlink directory: {}",
            dir.display()
        )));
    }
    let mut failures = Vec::new();
    let mut checked_files = 0usize;

    let check_hash_capped =
        |rel: &str, expected: &str, cap: u64, failures: &mut Vec<String>, count: &mut usize| {
            match read_artifact_under_dir(dir, rel, cap) {
                Ok(bytes) => {
                    *count += 1;
                    let actual = sha256_bytes(&bytes);
                    if !actual.eq_ignore_ascii_case(expected) {
                        failures.push(format!(
                            "artifact `{rel}` SHA-256 mismatch: expected {expected}, got {actual}"
                        ));
                    }
                }
                Err(msg) => failures.push(msg),
            }
        };
    let check_hash = |rel: &str, expected: &str, failures: &mut Vec<String>, count: &mut usize| {
        check_hash_capped(rel, expected, MAX_ARTIFACT_FILE_BYTES, failures, count);
    };

    match receipt {
        ParsedReceipt::Failure(_) => {
            let result_path = dir.join("result.json");
            match SafeFs::probe_symlink_metadata(&result_path, "inspect") {
                Ok(Some(_)) => {
                    check_hash_capped(
                        "result.json",
                        receipt_sha256,
                        receipt_artifact_cap,
                        &mut failures,
                        &mut checked_files,
                    );
                }
                Ok(None) => {
                    if require_exact {
                        failures.push(
                            "missing retained result.json required by --require-exact-artifacts"
                                .into(),
                        );
                    }
                }
                Err(e) => {
                    failures.push(format!("retained result.json check failed: {}", e.message))
                }
            }
        }
        ParsedReceipt::Success(s) => {
            check_hash("request.json", &s.request_sha256, &mut failures, &mut checked_files);
            check_hash(
                "capture/capture.json",
                &s.capture_sha256,
                &mut failures,
                &mut checked_files,
            );
            if let Some(ref shards_sha) = s.capture_shards_sha256 {
                match read_artifact_under_dir(
                    dir,
                    "capture/capture_shards.json",
                    receipt_artifact_cap,
                ) {
                    Ok(bytes) => {
                        checked_files += 1;
                        let actual = sha256_bytes(&bytes);
                        if !actual.eq_ignore_ascii_case(shards_sha) {
                            failures.push(format!(
                                "artifact `capture/capture_shards.json` SHA-256 mismatch: \
                                 expected {shards_sha}, got {actual}"
                            ));
                        }
                        if let Some(ref expected_shards) = s.shards {
                            match StrictJsonDom::parse_with_max_bytes(
                                &bytes,
                                (MAX_ARTIFACT_FILE_BYTES as usize).max(max_receipt_bytes),
                            ) {
                                Ok(disk_val) => match serde_json::to_value(expected_shards) {
                                    Ok(expected_val) => {
                                        if disk_val != expected_val {
                                            failures.push(
                                                "retained `capture/capture_shards.json` contents \
                                                 differ from receipt `shards` manifest"
                                                    .into(),
                                            );
                                        }
                                    }
                                    Err(err) => failures.push(format!(
                                        "failed to serialize receipt `shards` manifest for \
                                         artifact parity check: {err}"
                                    )),
                                },
                                Err(err) => failures.push(format!(
                                    "retained `capture/capture_shards.json` is not valid strict \
                                     JSON: {err}"
                                )),
                            }
                        }
                    }
                    Err(msg) => failures.push(msg),
                }
            } else if s.shards.is_some() {
                failures.push(
                    "receipt carries `shards` manifest without `capture_shards_sha256`".into(),
                );
            }
            for src in &s.sources {
                let rel = format!("rust/{}", src.relative_path);
                check_hash(&rel, &src.sha256, &mut failures, &mut checked_files);
            }
            if s.audit_sources.is_empty() {
                failures.push(
                    "receipt omits audit.sources required to verify retained Lean artifacts".into(),
                );
            } else {
                let mut has_model = false;
                let mut has_spec = false;
                let mut has_capture = false;
                let mut has_expected = false;
                let mut checked_id_tree = false;
                let mut seen_capture_modules = BTreeSet::new();
                let mut spec_count = 0usize;
                let mut on_disk_specs: Vec<(String, String)> = Vec::new();
                for entry in &s.audit_sources {
                    if entry.module.is_empty()
                        || !entry.module.split('.').all(|seg| {
                            !seg.is_empty()
                                && seg.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                        })
                    {
                        failures.push(format!(
                            "audit.sources module `{}` is not a valid Lean module name",
                            entry.module
                        ));
                        continue;
                    }
                    let mod_path = entry.module.replace('.', "/");
                    let rel = match entry.role.as_str() {
                        "model" => {
                            has_model = true;
                            format!("anneal/trusted/lean/{mod_path}.lean")
                        }
                        "specification" => {
                            has_spec = true;
                            spec_count += 1;
                            format!("authored/{mod_path}.lean")
                        }
                        "capture" => {
                            has_capture = true;
                            seen_capture_modules.insert(entry.module.as_str());
                            format!("capture/{mod_path}.lean")
                        }
                        "expected" => {
                            has_expected = true;
                            format!("generated/{mod_path}.lean")
                        }
                        "proof" => {
                            if entry.module == "Anneal" || entry.module.starts_with("Anneal.") {
                                format!("anneal/theory/{mod_path}.lean")
                            } else if entry.module == "Proof.IdTree" && s.shards.is_some() {
                                checked_id_tree = true;
                                format!("generated/{mod_path}.lean")
                            } else {
                                format!("authored/{mod_path}.lean")
                            }
                        }
                        other => {
                            failures.push(format!(
                                "cannot map unknown audit.sources role `{other}` for `{}`",
                                entry.module
                            ));
                            continue;
                        }
                    };
                    match read_artifact_under_dir(dir, &rel, MAX_ARTIFACT_FILE_BYTES) {
                        Ok(bytes) => {
                            checked_files += 1;
                            let actual = sha256_bytes(&bytes);
                            if !actual.eq_ignore_ascii_case(&entry.source_sha256) {
                                failures.push(format!(
                                    "artifact `{rel}` SHA-256 mismatch: expected {}, got {actual}",
                                    entry.source_sha256
                                ));
                            }
                            if entry.role == "specification" {
                                on_disk_specs.push((entry.module.clone(), actual));
                            }
                        }
                        Err(msg) => failures.push(msg),
                    }
                }
                if !has_model || !has_spec || !has_capture || !has_expected {
                    failures.push(
                        "audit.sources is missing required model/specification/capture/expected \
                         entries for artifact verification"
                            .into(),
                    );
                } else if on_disk_specs.len() == spec_count
                    && let Ok(encoded_specs) = serde_json::to_vec_pretty(&on_disk_specs)
                {
                    let actual_spec_manifest = sha256_bytes(&encoded_specs);
                    if !actual_spec_manifest.eq_ignore_ascii_case(&s.specification_manifest_sha256)
                    {
                        failures.push(format!(
                            "retained specification manifest SHA-256 mismatch: expected {}, \
                             got {actual_spec_manifest}",
                            s.specification_manifest_sha256
                        ));
                    }
                }
                verify_retained_spec_closure_artifacts(
                    dir,
                    s,
                    &on_disk_specs,
                    receipt_artifact_cap,
                    max_receipt_bytes,
                    require_exact,
                    &mut failures,
                    &mut checked_files,
                );
                if let Some(ref sh) = s.shards {
                    if !checked_id_tree {
                        check_hash(
                            "generated/Proof/IdTree.lean",
                            &sh.id_tree_sha256,
                            &mut failures,
                            &mut checked_files,
                        );
                    }
                    for shard_entry in &sh.shards {
                        if !seen_capture_modules.contains(shard_entry.capture_module.as_str()) {
                            let valid_ident = !shard_entry.capture_module.is_empty()
                                && shard_entry.capture_module.split('.').all(|seg| {
                                    !seg.is_empty()
                                        && seg
                                            .bytes()
                                            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                                });
                            if !valid_ident {
                                failures.push(format!(
                                    "shards capture_module `{}` is not a valid Lean module name",
                                    shard_entry.capture_module
                                ));
                                continue;
                            }
                            let mod_path = shard_entry.capture_module.replace('.', "/");
                            let rel = format!("capture/{mod_path}.lean");
                            check_hash(
                                &rel,
                                &shard_entry.capture_sha256,
                                &mut failures,
                                &mut checked_files,
                            );
                        }
                    }
                }
            }
            if require_exact {
                check_retained_result_json(
                    dir,
                    receipt_bytes,
                    receipt_sha256,
                    s.artifacts.as_deref(),
                    max_receipt_bytes,
                    &mut failures,
                    &mut checked_files,
                );
            }
        }
    }

    Ok(ArtifactVerificationSummary {
        directory: dir.display().to_string(),
        exact_match: failures.is_empty(),
        checked_files,
        failures,
    })
}

fn is_clean_retained_rel_path(raw: &str) -> bool {
    if raw.is_empty()
        || raw.contains('\\')
        || raw.contains('\0')
        || raw.split('/').any(|seg| seg.is_empty() || seg == "." || seg == "..")
    {
        return false;
    }
    let path = Path::new(raw);
    !path.is_absolute() && path.components().all(|c| matches!(c, Component::Normal(_)))
}

pub(crate) fn is_valid_retained_spec_closure_rel_path(raw: &str) -> bool {
    if !is_clean_retained_rel_path(raw) {
        return false;
    }
    Path::new(raw).file_name().and_then(|n| n.to_str()).is_some_and(|name| {
        name == "spec-surface.golden.json"
            || (name.len() > ".spec-surface.golden.json".len()
                && name.ends_with(".spec-surface.golden.json"))
    })
}

fn verify_golden_module_digest(
    golden: &SpecModuleGolden,
    label: &str,
) -> std::result::Result<String, String> {
    if !crate::toolchain::is_sha256_hex(&golden.sha256) {
        return Err(format!("{label} carries invalid sha256 `{}`", golden.sha256));
    }
    if golden.lines.iter().any(|l| l.contains('\n') || l.contains('\r')) {
        return Err(format!("{label} contains embedded newline in lines"));
    }
    let mut rendered = golden.lines.join("\n");
    if golden.trailing_newline {
        rendered.push('\n');
    }
    let actual = sha256_bytes(rendered.as_bytes());
    if !actual.eq_ignore_ascii_case(&golden.sha256) {
        return Err(format!(
            "{label} reconstructed source digest mismatch: expected {}, got {actual}",
            golden.sha256
        ));
    }
    Ok(actual)
}

#[allow(clippy::too_many_arguments)]
fn verify_retained_spec_closure_artifacts(
    dir: &Path,
    s: &SuccessReceipt,
    on_disk_specs: &[(String, String)],
    receipt_artifact_cap: u64,
    max_receipt_bytes: usize,
    require_exact: bool,
    failures: &mut Vec<String>,
    checked_files: &mut usize,
) {
    let Some(ref sc_sha) = s.spec_closure_sha256 else {
        if require_exact && fs::symlink_metadata(dir.join("spec-surface.golden.json")).is_ok() {
            failures.push(
                "unexpected `spec-surface.golden.json` in non-envelope artifact directory".into(),
            );
        }
        return;
    };

    let json_cap = (MAX_ARTIFACT_FILE_BYTES as usize).max(max_receipt_bytes);
    let sc_bytes =
        match read_artifact_under_dir(dir, "spec-surface.golden.json", receipt_artifact_cap) {
            Ok(bytes) => {
                *checked_files += 1;
                bytes
            }
            Err(msg) => {
                failures.push(msg);
                return;
            }
        };
    let actual_sc_sha = sha256_bytes(&sc_bytes);
    if !actual_sc_sha.eq_ignore_ascii_case(sc_sha) {
        failures.push(format!(
            "artifact `spec-surface.golden.json` SHA-256 mismatch: expected {sc_sha}, got {actual_sc_sha}"
        ));
    }

    let dom_val = match StrictJsonDom::parse_with_max_bytes(&sc_bytes, json_cap) {
        Ok(val) => val,
        Err(err) => {
            failures.push(format!(
                "retained `spec-surface.golden.json` is not valid strict JSON: {err}"
            ));
            return;
        }
    };
    let golden: SpecClosureGolden = match serde_json::from_value(dom_val) {
        Ok(g) => g,
        Err(err) => {
            failures.push(format!("retained `spec-surface.golden.json` schema invalid: {err}"));
            return;
        }
    };
    if let Err(msg) =
        validate_spec_envelope_metadata(&golden.user_declarations, &golden.envelope_summary)
    {
        failures.push(format!("retained `spec-surface.golden.json` metadata invalid: {msg}"));
    }
    if s.specification_user_decls.as_ref() != Some(&golden.user_declarations)
        || s.specification_envelope.as_ref() != Some(&golden.envelope_summary)
    {
        failures.push(
            "retained `spec-surface.golden.json` metadata differs from receipt audit envelope"
                .into(),
        );
    }
    if golden.imported_spec_modules.contains_key(&golden.root_spec_module.module) {
        failures.push(format!(
            "retained `spec-surface.golden.json` repeats root_spec_module `{}` in \
             imported_spec_modules",
            golden.root_spec_module.module
        ));
    }
    let mut covered_specs: BTreeSet<&str> = BTreeSet::new();
    covered_specs.insert(golden.root_spec_module.module.as_str());
    for mod_name in golden.imported_spec_modules.keys() {
        covered_specs.insert(mod_name.as_str());
    }
    let mut seen_audit_specs: BTreeSet<&str> = BTreeSet::new();
    for entry in s.audit_sources.iter().filter(|e| e.role == "specification") {
        if !seen_audit_specs.insert(entry.module.as_str()) {
            failures.push(format!(
                "duplicate specification module `{}` in `audit.sources`",
                entry.module
            ));
        }
        if !covered_specs.contains(entry.module.as_str()) {
            failures.push(format!(
                "retained specification module `{}` in `audit.sources` is not covered by \
                 `spec-surface.golden.json`",
                entry.module
            ));
        }
    }
    for (mod_name, _) in on_disk_specs {
        if !covered_specs.contains(mod_name.as_str()) {
            failures.push(format!(
                "retained specification module `{mod_name}` on disk is not covered by \
                 `spec-surface.golden.json`"
            ));
        }
    }
    match verify_golden_module_digest(&golden.root_spec_module, "retained root_spec_module") {
        Ok(root_sha) => {
            let matches_on_disk = on_disk_specs.iter().any(|(m, sha)| {
                m == &golden.root_spec_module.module && sha.eq_ignore_ascii_case(&root_sha)
            });
            if !matches_on_disk {
                failures.push(format!(
                    "retained `spec-surface.golden.json` root_spec_module `{}` digest does not match \
                     staged specification source",
                    golden.root_spec_module.module
                ));
            }
        }
        Err(msg) => failures.push(msg),
    }

    let mut audit_authored_shas: std::collections::BTreeMap<&str, (&str, &str)> =
        std::collections::BTreeMap::new();
    for entry in &s.audit_sources {
        if entry.role == "specification" || entry.role == "proof" {
            audit_authored_shas
                .insert(entry.module.as_str(), (entry.role.as_str(), entry.source_sha256.as_str()));
        }
    }
    let mut proof_source_root_is_authored = false;
    let mut req_spec_paths: std::collections::BTreeMap<String, String> =
        std::collections::BTreeMap::new();

    match read_artifact_under_dir(dir, "request.json", receipt_artifact_cap) {
        Ok(req_bytes) => match StrictJsonDom::parse_with_max_bytes(&req_bytes, json_cap) {
            Ok(req_val) => match req_val.get("proof").and_then(|v| v.as_object()) {
                Some(proof_obj) => {
                    match proof_obj.get("spec_closure").and_then(|v| v.as_str()) {
                        Some(sc_rel) if is_valid_retained_spec_closure_rel_path(sc_rel) => {
                            let rel_in_authored = format!("authored/{sc_rel}");
                            match read_artifact_under_dir(
                                dir,
                                &rel_in_authored,
                                receipt_artifact_cap,
                            ) {
                                Ok(auth_sc_bytes) => {
                                    *checked_files += 1;
                                    let auth_sha = sha256_bytes(&auth_sc_bytes);
                                    if !auth_sha.eq_ignore_ascii_case(sc_sha) {
                                        failures.push(format!(
                                            "artifact `{rel_in_authored}` SHA-256 mismatch: \
                                             expected {sc_sha}, got {auth_sha}"
                                        ));
                                    }
                                }
                                Err(msg) => failures.push(msg),
                            }
                        }
                        Some(bad) => failures.push(format!(
                            "retained `request.json` carries invalid `proof.spec_closure` \
                             path `{bad}`"
                        )),
                        None => failures.push(
                            "retained `request.json` omits `proof.spec_closure` on envelope \
                             receipt"
                                .into(),
                        ),
                    }
                    proof_source_root_is_authored =
                        proof_obj.get("source_root").and_then(|v| v.as_str()) == Some("authored");
                    if proof_source_root_is_authored {
                        match proof_obj.get("sources").and_then(|v| v.as_array()) {
                            Some(sources) => {
                                let mut seen_req_modules: BTreeSet<&str> = BTreeSet::new();
                                for src in sources {
                                    let (Some(mod_name), Some(src_path), Some(role)) = (
                                        src.get("module").and_then(|v| v.as_str()),
                                        src.get("path").and_then(|v| v.as_str()),
                                        src.get("role").and_then(|v| v.as_str()),
                                    ) else {
                                        failures.push(
                                            "retained `request.json` has malformed `proof.sources` \
                                             entry on envelope receipt"
                                                .into(),
                                        );
                                        continue;
                                    };
                                    if !seen_req_modules.insert(mod_name) {
                                        failures.push(format!(
                                            "retained `request.json` repeats module `{mod_name}` \
                                             in `proof.sources`"
                                        ));
                                        continue;
                                    }
                                    if !is_clean_retained_rel_path(src_path) {
                                        failures.push(format!(
                                            "retained `request.json` `proof.sources` entry \
                                             `{mod_name}` has invalid path `{src_path}`"
                                        ));
                                        continue;
                                    }
                                    if role == "specification" {
                                        req_spec_paths
                                            .insert(mod_name.to_owned(), src_path.to_owned());
                                    }
                                    let mod_rel =
                                        format!("{}.lean", mod_name.replace('.', "/"));
                                    if src_path != mod_rel {
                                        let alias_rel = format!("authored/{src_path}");
                                        match read_artifact_under_dir(
                                            dir,
                                            &alias_rel,
                                            MAX_ARTIFACT_FILE_BYTES,
                                        ) {
                                            Ok(alias_bytes) => {
                                                *checked_files += 1;
                                                let actual_sha = sha256_bytes(&alias_bytes);
                                                if let Some((audit_role, expected_sha)) =
                                                    audit_authored_shas.get(mod_name)
                                                {
                                                    if *audit_role != role {
                                                        failures.push(format!(
                                                            "retained `request.json` role `{role}` \
                                                             for `{mod_name}` disagrees with \
                                                             `audit.sources` role `{audit_role}`"
                                                        ));
                                                    } else if !actual_sha
                                                        .eq_ignore_ascii_case(expected_sha)
                                                    {
                                                        failures.push(format!(
                                                            "artifact `{alias_rel}` SHA-256 \
                                                             mismatch: expected {expected_sha}, \
                                                             got {actual_sha}"
                                                        ));
                                                    }
                                                } else if role == "specification" {
                                                    failures.push(format!(
                                                        "retained `request.json` specification \
                                                         module `{mod_name}` (`{alias_rel}`) is \
                                                         missing from `audit.sources`"
                                                    ));
                                                } else {
                                                    let canon_rel = format!("authored/{mod_rel}");
                                                    match read_artifact_under_dir(
                                                        dir,
                                                        &canon_rel,
                                                        MAX_ARTIFACT_FILE_BYTES,
                                                    ) {
                                                        Ok(canon_bytes) => {
                                                            let canon_sha =
                                                                sha256_bytes(&canon_bytes);
                                                            if !actual_sha
                                                                .eq_ignore_ascii_case(&canon_sha)
                                                            {
                                                                failures.push(format!(
                                                                    "artifact `{alias_rel}` \
                                                                     SHA-256 mismatch against \
                                                                     `{canon_rel}`: expected \
                                                                     {canon_sha}, got {actual_sha}"
                                                                ));
                                                            }
                                                        }
                                                        Err(msg) => failures.push(msg),
                                                    }
                                                }
                                            }
                                            Err(msg) => failures.push(msg),
                                        }
                                    }
                                }
                            }
                            None => failures.push(
                                "retained `request.json` omits `proof.sources` array on envelope \
                                 receipt"
                                    .into(),
                            ),
                        }
                    }
                }
                None => failures.push(
                    "retained `request.json` is missing `proof` object on envelope receipt".into(),
                ),
            },
            Err(err) => failures.push(format!(
                "retained `request.json` is not valid strict JSON on envelope receipt: {err}"
            )),
        },
        Err(msg) => failures.push(msg),
    }

    for (mod_name, imp_ref) in &golden.imported_spec_modules {
        if !is_clean_retained_rel_path(&imp_ref.source_path) {
            failures.push(format!(
                "retained `spec-surface.golden.json` companion `{mod_name}` has invalid \
                 source_path `{}`",
                imp_ref.source_path
            ));
            continue;
        }
        if !is_valid_retained_spec_closure_rel_path(&imp_ref.golden_path) {
            failures.push(format!(
                "retained `spec-surface.golden.json` companion `{mod_name}` has invalid golden_path `{}`",
                imp_ref.golden_path
            ));
            continue;
        }
        if proof_source_root_is_authored {
            match req_spec_paths.get(mod_name) {
                Some(req_path) => {
                    if !Path::new(req_path).ends_with(Path::new(&imp_ref.source_path)) {
                        failures.push(format!(
                            "retained `request.json` `proof.sources` path `{req_path}` for \
                             `{mod_name}` does not match `source_path` `{}`",
                            imp_ref.source_path
                        ));
                    }
                }
                None => failures.push(format!(
                    "retained `request.json` `proof.sources` omits imported specification \
                     module `{mod_name}`"
                )),
            }
        }
        let comp_rel = format!("authored/{}", imp_ref.golden_path);
        let comp_bytes = match read_artifact_under_dir(dir, &comp_rel, receipt_artifact_cap) {
            Ok(bytes) => {
                *checked_files += 1;
                bytes
            }
            Err(msg) => {
                failures.push(msg);
                continue;
            }
        };
        let comp_dom = match StrictJsonDom::parse_with_max_bytes(&comp_bytes, json_cap) {
            Ok(val) => val,
            Err(err) => {
                failures.push(format!(
                    "retained companion `{comp_rel}` is not valid strict JSON: {err}"
                ));
                continue;
            }
        };
        let comp: SpecModuleGolden = match serde_json::from_value(comp_dom) {
            Ok(c) => c,
            Err(err) => {
                failures.push(format!("retained companion `{comp_rel}` schema invalid: {err}"));
                continue;
            }
        };
        if comp.module != *mod_name {
            failures.push(format!(
                "retained companion `{comp_rel}` declares module `{}`, expected `{mod_name}`",
                comp.module
            ));
        }
        if !comp.sha256.eq_ignore_ascii_case(&imp_ref.sha256) {
            failures.push(format!(
                "retained companion `{comp_rel}` sha256 ({}) disagrees with \
                 imported_spec_modules ({})",
                comp.sha256, imp_ref.sha256
            ));
        }
        match verify_golden_module_digest(&comp, &format!("retained companion `{comp_rel}`")) {
            Ok(comp_src_sha) => {
                let matches_on_disk = on_disk_specs
                    .iter()
                    .any(|(m, sha)| m == mod_name && sha.eq_ignore_ascii_case(&comp_src_sha));
                if !matches_on_disk {
                    failures.push(format!(
                        "retained companion `{comp_rel}` digest does not match staged \
                         specification `{mod_name}`"
                    ));
                }
            }
            Err(msg) => failures.push(msg),
        }
    }
}

#[cfg(all(test, unix))]
mod tests {
    use std::{fs, os::unix::fs::symlink};

    use super::validate_artifact_dir_chain;

    #[test]
    fn validate_artifact_dir_chain_rejects_root_intermediate_and_leaf_symlinks() {
        let tmp = tempfile::tempdir().unwrap();
        let real_root = tmp.path().join("real_art");
        let outside = tmp.path().join("outside");
        fs::create_dir_all(real_root.join("authored")).unwrap();
        fs::create_dir_all(&outside).unwrap();
        fs::write(real_root.join("authored/Spec.lean"), b"-- ok\n").unwrap();
        fs::write(outside.join("Spec.lean"), b"-- outside\n").unwrap();

        assert!(validate_artifact_dir_chain(&real_root, "authored/Spec.lean").is_ok());

        // Symlinked root directory.
        let sym_root = tmp.path().join("sym_art");
        symlink(&real_root, &sym_root).unwrap();
        assert!(validate_artifact_dir_chain(&sym_root, "authored/Spec.lean").is_err());

        // Symlinked intermediate directory.
        let escaped_art = tmp.path().join("escaped_art");
        fs::create_dir_all(&escaped_art).unwrap();
        symlink(&outside, escaped_art.join("authored")).unwrap();
        assert!(validate_artifact_dir_chain(&escaped_art, "authored/Spec.lean").is_err());

        // Symlinked leaf file.
        symlink(outside.join("Spec.lean"), real_root.join("authored/Link.lean")).unwrap();
        assert!(validate_artifact_dir_chain(&real_root, "authored/Link.lean").is_err());
    }

    #[test]
    fn verify_retained_spec_closure_enforces_full_coverage_disjointness_and_request_mode() {
        use serde_json::json;

        use crate::core::{
            digest::sha256_bytes,
            inspect::schema::{
                ParsedReceipt, parse_and_validate_receipt, tests::sample_envelope_v2_json,
            },
        };

        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        fs::create_dir_all(dir.join("authored")).unwrap();

        let spec_src = b"prelude\ndef Spec.specs : Nat := 0\n";
        let extra_src = b"prelude\ndef ExtraSpec.helper : Nat := 1\n";
        let spec_sha = sha256_bytes(spec_src);
        let extra_sha = sha256_bytes(extra_src);
        fs::write(dir.join("authored/Spec.lean"), spec_src).unwrap();
        fs::write(dir.join("authored/ExtraSpec.lean"), extra_src).unwrap();

        let make_golden = |imported: serde_json::Value| {
            serde_json::to_vec_pretty(&json!({
                "root_spec_module": {
                    "module": "Spec",
                    "sha256": spec_sha,
                    "lines": ["prelude", "def Spec.specs : Nat := 0"],
                    "trailing_newline": true
                },
                "imported_spec_modules": imported,
                "user_declarations": [{ "module": "Spec", "name": "Spec.specs", "kind": "def" }],
                "envelope_summary": {
                    "entries": [{
                        "identity": "rust-path-v1::zero",
                        "is_unsafe": false,
                        "terminates": true,
                        "no_unwind": true,
                        "no_abort": true,
                        "require_inhabited": true
                    }],
                    "stubs": [],
                    "refutations": [],
                    "claim_shapes": ["forallSafety"],
                    "gaps": ["unbridgedSemantics(mir_profile_v2)"],
                    "law_heads": [],
                    "has_step_bounds": false
                }
            }))
            .unwrap()
        };

        let golden_bytes = make_golden(json!({}));
        let sc_sha = sha256_bytes(&golden_bytes);
        fs::write(dir.join("spec-surface.golden.json"), &golden_bytes).unwrap();
        fs::write(dir.join("authored/spec-surface.golden.json"), &golden_bytes).unwrap();

        // `--request`-mode retained `request.json`
        // (`source_root != "authored"`).
        let req_with_sc = json!({
            "schema_version": 1,
            "proof": {
                "source_root": ".",
                "spec_closure": "spec-surface.golden.json"
            }
        });
        fs::write(dir.join("request.json"), serde_json::to_vec_pretty(&req_with_sc).unwrap())
            .unwrap();

        let build_success = |sc_digest: &str, extra_in_audit: bool| {
            let mut rec = sample_envelope_v2_json();
            rec["spec_closure_sha256"] = json!(sc_digest);
            let mut sources = vec![json!({
                "module": "Spec",
                "role": "specification",
                "sourceSha256": spec_sha
            })];
            if extra_in_audit {
                sources.push(json!({
                    "module": "ExtraSpec",
                    "role": "specification",
                    "sourceSha256": extra_sha
                }));
            }
            rec["audit"]["sources"] = json!(sources);
            let env = parse_and_validate_receipt(&serde_json::to_vec(&rec).unwrap()).unwrap();
            match env.receipt {
                ParsedReceipt::Success(s) => s,
                other => panic!("expected Success receipt, got {other:?}"),
            }
        };

        // 1. Valid `--request`-mode retained artifacts pass cleanly.
        let s_ok = build_success(&sc_sha, false);
        let mut failures = Vec::new();
        let mut checked = 0usize;
        super::verify_retained_spec_closure_artifacts(
            dir,
            &s_ok,
            &[("Spec".to_owned(), spec_sha.clone())],
            1024 * 1024,
            1024 * 1024,
            true,
            &mut failures,
            &mut checked,
        );
        assert!(failures.is_empty(), "{failures:?}");

        // 2. Extra compiled specification module in `audit.sources` /
        //    `on_disk_specs` omitted from `spec-surface.golden.json` is
        //    rejected.
        let s_extra = build_success(&sc_sha, true);
        let mut failures_extra = Vec::new();
        super::verify_retained_spec_closure_artifacts(
            dir,
            &s_extra,
            &[("Spec".to_owned(), spec_sha.clone()), ("ExtraSpec".to_owned(), extra_sha.clone())],
            1024 * 1024,
            1024 * 1024,
            true,
            &mut failures_extra,
            &mut checked,
        );
        assert!(
            failures_extra.iter().any(|f| f.contains("ExtraSpec") && f.contains("not covered")),
            "{failures_extra:?}"
        );

        // 3. `--request`-mode `request.json` (`source_root: "."`) omitting
        //    `proof.spec_closure` or pointing to tampered `authored/<sc_rel>`
        //    fails.
        let req_no_sc = json!({ "schema_version": 1, "proof": { "source_root": "." } });
        fs::write(dir.join("request.json"), serde_json::to_vec_pretty(&req_no_sc).unwrap())
            .unwrap();
        let mut failures_no_sc = Vec::new();
        super::verify_retained_spec_closure_artifacts(
            dir,
            &s_ok,
            &[("Spec".to_owned(), spec_sha.clone())],
            1024 * 1024,
            1024 * 1024,
            true,
            &mut failures_no_sc,
            &mut checked,
        );
        assert!(
            failures_no_sc.iter().any(|f| f.contains("omits `proof.spec_closure`")),
            "{failures_no_sc:?}"
        );

        fs::write(dir.join("request.json"), serde_json::to_vec_pretty(&req_with_sc).unwrap())
            .unwrap();
        fs::write(dir.join("authored/spec-surface.golden.json"), b"{}\n").unwrap();
        let mut failures_mismatch = Vec::new();
        super::verify_retained_spec_closure_artifacts(
            dir,
            &s_ok,
            &[("Spec".to_owned(), spec_sha.clone())],
            1024 * 1024,
            1024 * 1024,
            true,
            &mut failures_mismatch,
            &mut checked,
        );
        assert!(
            failures_mismatch
                .iter()
                .any(|f| f.contains("authored/spec-surface.golden.json") && f.contains("mismatch")),
            "{failures_mismatch:?}"
        );
        fs::write(dir.join("authored/spec-surface.golden.json"), &golden_bytes).unwrap();

        // 4. `imported_spec_modules` repeating `root_spec_module.module` is
        //    rejected.
        let dup_bytes = make_golden(json!({
            "Spec": {
                "sha256": spec_sha,
                "source_path": "Spec.lean",
                "golden_path": "Spec.spec-surface.golden.json"
            }
        }));
        let dup_sha = sha256_bytes(&dup_bytes);
        fs::write(dir.join("spec-surface.golden.json"), &dup_bytes).unwrap();
        fs::write(dir.join("authored/spec-surface.golden.json"), &dup_bytes).unwrap();
        let s_dup = build_success(&dup_sha, false);
        let mut failures_dup = Vec::new();
        super::verify_retained_spec_closure_artifacts(
            dir,
            &s_dup,
            &[("Spec".to_owned(), spec_sha.clone())],
            1024 * 1024,
            1024 * 1024,
            true,
            &mut failures_dup,
            &mut checked,
        );
        assert!(
            failures_dup.iter().any(|f| f.contains("repeats root_spec_module")),
            "{failures_dup:?}"
        );

        // 5. Spec-closure relative path validator rejects `.`, `./`, `/./`,
        //    and backslashes while accepting clean normal `/` paths.
        for bad in [
            "",
            ".",
            "./spec-surface.golden.json",
            "sub/./Spec.spec-surface.golden.json",
            "sub\\Spec.spec-surface.golden.json",
            "../spec-surface.golden.json",
        ] {
            assert!(
                !super::is_valid_retained_spec_closure_rel_path(bad),
                "must reject `{bad}`"
            );
        }
        assert!(super::is_valid_retained_spec_closure_rel_path("spec-surface.golden.json"));
        assert!(super::is_valid_retained_spec_closure_rel_path("sub/Spec.spec-surface.golden.json"));

        // 6. Retained `authored/<source_path>` alias copies referenced by
        //    `request.json` (`source_root: "authored"`) must be authenticated;
        //    tampering or deletion must fail exact artifact verification.
        let helper_src = b"prelude\ndef helperVal : Nat := 1\n";
        let helper_sha = sha256_bytes(helper_src);
        fs::create_dir_all(dir.join("authored/specs")).unwrap();
        fs::write(dir.join("authored/SpecHelper.lean"), helper_src).unwrap();
        fs::write(dir.join("authored/specs/SpecHelper.lean"), helper_src).unwrap();
        let helper_golden_bytes = serde_json::to_vec_pretty(&json!({
            "module": "SpecHelper",
            "sha256": helper_sha,
            "lines": ["prelude", "def helperVal : Nat := 1"],
            "trailing_newline": true
        }))
        .unwrap();
        fs::write(dir.join("authored/SpecHelper.spec-surface.golden.json"), &helper_golden_bytes)
            .unwrap();
        let multi_golden_bytes = make_golden(json!({
            "SpecHelper": {
                "sha256": helper_sha,
                "source_path": "specs/SpecHelper.lean",
                "golden_path": "SpecHelper.spec-surface.golden.json"
            }
        }));
        let multi_sc_sha = sha256_bytes(&multi_golden_bytes);
        fs::write(dir.join("spec-surface.golden.json"), &multi_golden_bytes).unwrap();
        fs::write(dir.join("authored/spec-surface.golden.json"), &multi_golden_bytes).unwrap();
        let req_authored = json!({
            "schema_version": 1,
            "proof": {
                "source_root": "authored",
                "spec_closure": "spec-surface.golden.json",
                "sources": [
                    { "module": "Spec", "path": "Spec.lean", "role": "specification" },
                    { "module": "SpecHelper", "path": "specs/SpecHelper.lean", "role": "specification" }
                ]
            }
        });
        fs::write(dir.join("request.json"), serde_json::to_vec_pretty(&req_authored).unwrap())
            .unwrap();
        let mut multi_rec = sample_envelope_v2_json();
        multi_rec["spec_closure_sha256"] = json!(multi_sc_sha);
        multi_rec["audit"]["sources"] = json!([
            { "module": "Spec", "role": "specification", "sourceSha256": spec_sha },
            { "module": "SpecHelper", "role": "specification", "sourceSha256": helper_sha }
        ]);
        let multi_env =
            parse_and_validate_receipt(&serde_json::to_vec(&multi_rec).unwrap()).unwrap();
        let s_multi = match multi_env.receipt {
            ParsedReceipt::Success(s) => s,
            other => panic!("expected Success receipt, got {other:?}"),
        };
        let multi_on_disk = vec![
            ("Spec".to_owned(), spec_sha.clone()),
            ("SpecHelper".to_owned(), helper_sha.clone()),
        ];

        let mut failures_multi_ok = Vec::new();
        super::verify_retained_spec_closure_artifacts(
            dir,
            &s_multi,
            &multi_on_disk,
            1024 * 1024,
            1024 * 1024,
            true,
            &mut failures_multi_ok,
            &mut checked,
        );
        assert!(failures_multi_ok.is_empty(), "{failures_multi_ok:?}");

        // Tampering with the alias file must fail.
        fs::write(dir.join("authored/specs/SpecHelper.lean"), b"prelude\ndef tampered : Nat := 9\n")
            .unwrap();
        let mut failures_alias_tamper = Vec::new();
        super::verify_retained_spec_closure_artifacts(
            dir,
            &s_multi,
            &multi_on_disk,
            1024 * 1024,
            1024 * 1024,
            true,
            &mut failures_alias_tamper,
            &mut checked,
        );
        assert!(
            failures_alias_tamper
                .iter()
                .any(|f| f.contains("authored/specs/SpecHelper.lean") && f.contains("mismatch")),
            "{failures_alias_tamper:?}"
        );

        // Deleting the alias file must also fail.
        fs::remove_file(dir.join("authored/specs/SpecHelper.lean")).unwrap();
        let mut failures_alias_missing = Vec::new();
        super::verify_retained_spec_closure_artifacts(
            dir,
            &s_multi,
            &multi_on_disk,
            1024 * 1024,
            1024 * 1024,
            true,
            &mut failures_alias_missing,
            &mut checked,
        );
        assert!(
            failures_alias_missing
                .iter()
                .any(|f| f.contains("authored/specs/SpecHelper.lean")),
            "{failures_alias_missing:?}"
        );
    }
}

#[cfg(test)]
mod color_tests {
    use super::{ColorChoice, EnvSnapshot, InspectFormat, resolve_inspect_use_color};

    #[test]
    fn resolve_inspect_use_color_honors_unified_env_precedence_and_passive_guards() {
        let dumb = EnvSnapshot { term: Some("dumb".into()), ..EnvSnapshot::default() };
        assert!(!resolve_inspect_use_color(
            false,
            false,
            InspectFormat::Human,
            ColorChoice::Auto,
            || true,
            &dumb,
        ));

        let cargo_never = EnvSnapshot {
            cargo_term_color: Some("never".into()),
            clicolor_force: Some("1".into()),
            ..EnvSnapshot::default()
        };
        assert!(!resolve_inspect_use_color(
            false,
            false,
            InspectFormat::Human,
            ColorChoice::Auto,
            || true,
            &cargo_never,
        ));

        let cargo_always = EnvSnapshot {
            cargo_term_color: Some("ALWAYS".into()),
            no_color: Some("1".into()),
            ..EnvSnapshot::default()
        };
        assert!(resolve_inspect_use_color(
            false,
            false,
            InspectFormat::Human,
            ColorChoice::Auto,
            || false,
            &cargo_always,
        ));

        let forced = EnvSnapshot { clicolor_force: Some("1".into()), ..EnvSnapshot::default() };
        assert!(resolve_inspect_use_color(
            false,
            false,
            InspectFormat::Human,
            ColorChoice::Auto,
            || false,
            &forced,
        ));

        // Non-empty `NO_COLOR` overrides `CLICOLOR_FORCE`, while empty
        // `NO_COLOR=""` is treated as unset.
        let no_color = EnvSnapshot {
            no_color: Some("1".into()),
            clicolor_force: Some("1".into()),
            ..EnvSnapshot::default()
        };
        assert!(!resolve_inspect_use_color(
            false,
            false,
            InspectFormat::Human,
            ColorChoice::Auto,
            || true,
            &no_color,
        ));
        let empty_no_color =
            EnvSnapshot { no_color: Some(String::new()), ..EnvSnapshot::default() };
        assert!(resolve_inspect_use_color(
            false,
            false,
            InspectFormat::Human,
            ColorChoice::Auto,
            || true,
            &empty_no_color,
        ));

        // Passive mode and `--output FILE` suppress `Auto` color and never
        // probe the terminal, even when env force variables are set.
        assert!(!resolve_inspect_use_color(
            true,
            false,
            InspectFormat::Human,
            ColorChoice::Auto,
            || panic!("passive mode must not probe stdout tty"),
            &forced,
        ));
        assert!(!resolve_inspect_use_color(
            false,
            true,
            InspectFormat::Human,
            ColorChoice::Auto,
            || panic!("--output FILE must not probe stdout tty"),
            &cargo_always,
        ));

        // Non-human formats never emit ANSI SGR, even under `--color always`.
        for fmt in [InspectFormat::Json, InspectFormat::Ledger, InspectFormat::Markdown] {
            assert!(!resolve_inspect_use_color(
                false,
                false,
                fmt,
                ColorChoice::Always,
                || panic!("non-human format must not probe stdout tty"),
                &forced,
            ));
        }

        // Explicit `--color always` and `--color never` override env on human
        // output without probing the terminal.
        assert!(resolve_inspect_use_color(
            false,
            false,
            InspectFormat::Human,
            ColorChoice::Always,
            || panic!("--color always must not probe stdout tty"),
            &no_color,
        ));
        assert!(!resolve_inspect_use_color(
            false,
            false,
            InspectFormat::Human,
            ColorChoice::Never,
            || panic!("--color never must not probe stdout tty"),
            &cargo_always,
        ));
    }

    #[test]
    fn receipt_input_cap_hint_honors_ceiling_and_past_tense_growth() {
        use std::fs;

        use super::{InspectParseError, MAX_CONFIGURABLE_RECEIPT_JSON_BYTES, read_receipt_input};

        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("oversize.json");
        fs::write(&path, b"0123456789abcdef").unwrap();

        let err = match read_receipt_input(&path, 8) {
            Err(InspectParseError::Operational(msg)) => msg,
            other => panic!("expected operational error, got {other:?}"),
        };
        assert!(err.contains("pass `--max-receipt-bytes`"), "{err}");

        let f = fs::OpenOptions::new().write(true).create(true).truncate(true).open(&path).unwrap();
        f.set_len((MAX_CONFIGURABLE_RECEIPT_JSON_BYTES as u64) + 1).unwrap();
        drop(f);

        let ceiling_err = match read_receipt_input(&path, MAX_CONFIGURABLE_RECEIPT_JSON_BYTES) {
            Err(InspectParseError::Operational(msg)) => msg,
            other => panic!("expected operational error at ceiling, got {other:?}"),
        };
        assert!(!ceiling_err.contains("pass `--max-receipt-bytes`"), "{ceiling_err}");
    }
}
