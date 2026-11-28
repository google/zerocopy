// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Parsing of the structured lines that standalone harnesses print on
//! stdout.

use super::*;

#[derive(Deserialize)]
struct RawTraceLine {
    outcome_kind: String,
    ret: Option<RawRetVal>,
    #[serde(default)]
    detail: String,
    boundary_slots: Vec<Vec<Option<u8>>>,
    caller_locals_preserved: bool,
    untouched_alloc_bytes_preserved: bool,
    padding_mask_respected: bool,
    violations: Vec<String>,
    events: Vec<ObservableEvent>,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum RawRetVal {
    Scalar { kind_id: IntKind, bits: String },
    Bool { value: bool },
    Char { scalar: u32 },
    Ordering { value: OrderingVal },
    Unit,
    PaddedBytes { type_name: String, bytes: Vec<Option<u8>> },
}

impl TryFrom<RawRetVal> for TraceVal {
    type Error = String;

    fn try_from(v: RawRetVal) -> Result<Self, String> {
        match v {
            RawRetVal::Scalar { kind_id, bits } => {
                let parsed =
                    bits.parse::<u128>().map_err(|e| format!("parse scalar bits {bits:?}: {e}"))?;
                Ok(Self::Scalar { kind: kind_id, bits: kind_id.mask_bits(parsed) })
            }
            RawRetVal::Bool { value } => Ok(Self::Bool { value }),
            RawRetVal::Char { scalar } => Ok(Self::Char { scalar }),
            RawRetVal::Ordering { value } => Ok(Self::Ordering { value }),
            RawRetVal::Unit => Ok(Self::Unit),
            RawRetVal::PaddedBytes { type_name, bytes } => {
                Ok(Self::PaddedBytes { type_name, bytes })
            }
        }
    }
}

fn extract_unique_prefixed_line<'a>(
    authority: &str,
    stdout: &'a str,
    stderr: &str,
    prefix: &str,
) -> Result<&'a str, String> {
    let matches: Vec<&'a str> =
        stdout.lines().filter_map(|line| line.trim().strip_prefix(prefix)).collect();
    match matches.as_slice() {
        [single] => Ok(*single),
        [] => Err(format!(
            "{authority} output missing `{prefix}` line; stdout={stdout:?}, stderr={stderr:?}"
        )),
        many => Err(format!(
            "{authority} output emitted {} `{prefix}` lines (expected exactly 1); stdout={stdout:?}",
            many.len()
        )),
    }
}

#[derive(Deserialize)]
struct RawPreEntrySlots {
    boundary_slots: Vec<Vec<Option<u8>>>,
}

/// Parse an optional unique `ANNEAL_ITREE_PRE_ENTRY:` stdout line into
/// validated entry argument `boundary_slots`. Fails closed on duplicate or
/// malformed lines or count mismatches against `expected_entry_slots`.
pub fn parse_pre_entry_slots_stdout(
    authority: &str,
    stdout: &str,
    stderr: &str,
    expected_entry_slots: Option<usize>,
) -> Result<Option<Vec<Vec<Option<u8>>>>, String> {
    if !stdout.lines().any(|l| l.trim().starts_with(PRE_ENTRY_JSON_PREFIX)) {
        return Ok(None);
    }
    let json_str = extract_unique_prefixed_line(authority, stdout, stderr, PRE_ENTRY_JSON_PREFIX)?;
    let parsed: RawPreEntrySlots = serde_json::from_str(json_str)
        .map_err(|e| format!("parse {authority} pre-entry JSON: {e}; raw={json_str:?}"))?;
    validate_boundary_slots_for_outcome(
        authority,
        "pre_entry",
        None,
        expected_entry_slots,
        &parsed.boundary_slots,
    )?;
    Ok(Some(parsed.boundary_slots))
}

fn entry_slots_slice<'a>(
    outcome_kind: &str,
    boundary_slots: &'a [Vec<Option<u8>>],
) -> &'a [Vec<Option<u8>>] {
    match outcome_kind {
        "returned" | "unwound" | "aborted" => {
            &boundary_slots[..boundary_slots.len().saturating_sub(1)]
        }
        "fault_ub" => boundary_slots,
        _ => &[],
    }
}

fn verify_optional_pre_entry_parity(
    authority: &str,
    stdout: &str,
    stderr: &str,
    expected_entry_slots: Option<usize>,
    entry_slots: &[Vec<Option<u8>>],
) -> Result<Option<String>, String> {
    let pre = parse_pre_entry_slots_stdout(authority, stdout, stderr, expected_entry_slots)?;
    if let Some(pre_slots) = &pre
        && pre_slots.as_slice() != entry_slots
    {
        return Err(format!(
            "{authority} pre-entry boundary_slots mismatch: PRE_ENTRY={pre_slots:?} vs terminal entry={entry_slots:?}"
        ));
    }
    if pre.is_some() || expected_entry_slots.is_some() || !entry_slots.is_empty() {
        Ok(Some(compute_boundary_mem_digest(entry_slots)))
    } else {
        Ok(None)
    }
}

fn parse_raw_trace_json(
    authority: &str,
    stdout: &str,
    json_str: &str,
    stderr: &str,
    elapsed_ms: u64,
    expected_entry_slots: Option<usize>,
) -> Result<AuthorityRunResult, String> {
    let parsed: RawTraceLine = serde_json::from_str(json_str)
        .map_err(|e| format!("parse {authority} trace JSON: {e}; raw={json_str:?}"))?;

    if parsed.outcome_kind == "unconsumed_schedule" {
        return Err(format!(
            "{authority} unconsumed scheduled environment actions: {}",
            parsed.detail
        ));
    }

    let parsed_ret = match parsed.outcome_kind.as_str() {
        "returned" => {
            let ret: TraceVal = parsed
                .ret
                .ok_or_else(|| format!("{authority} returned outcome missing `ret` payload"))?
                .try_into()?;
            Some(ret)
        }
        _ => None,
    };

    validate_boundary_slots_for_outcome(
        authority,
        &parsed.outcome_kind,
        parsed_ret.as_ref(),
        expected_entry_slots,
        &parsed.boundary_slots,
    )?;

    let entry_slice = entry_slots_slice(&parsed.outcome_kind, &parsed.boundary_slots);
    let entry_mem_digest = verify_optional_pre_entry_parity(
        authority,
        stdout,
        stderr,
        expected_entry_slots,
        entry_slice,
    )?;

    let mem_digest = compute_boundary_mem_digest(&parsed.boundary_slots);
    let outcome = match parsed.outcome_kind.as_str() {
        "returned" => TerminalOutcome::Returned {
            ret: parsed_ret.expect("checked returned payload"),
            mem_digest,
        },
        "unwound" => TerminalOutcome::Unwound { mem_digest },
        "aborted" => TerminalOutcome::Aborted { mem_digest },
        "fault_ub" => TerminalOutcome::FaultUb { detail: parsed.detail },
        other => {
            return Err(format!(
                "unknown {authority} outcome_kind {other:?} (detail={:?})",
                parsed.detail
            ));
        }
    };

    Ok(AuthorityRunResult {
        authority: authority.to_string(),
        outcome,
        spine: ObservableSpine { events: parsed.events },
        caller_frame_law: CallerFrameLaw {
            caller_locals_preserved: parsed.caller_locals_preserved,
            untouched_alloc_bytes_preserved: parsed.untouched_alloc_bytes_preserved,
            padding_mask_respected: parsed.padding_mask_respected,
            violations: parsed.violations,
        },
        tool_error: None,
        raw_diagnostics: stderr.to_string(),
        elapsed_ms,
        post_only_mem_digest: false,
        entry_mem_digest,
    })
}

/// Parse the single `ANNEAL_ITREE_TRACE_JSON:` stdout line emitted by a
/// standalone `rustc` or `miri` harness into an [`AuthorityRunResult`].
/// Rejects both `0` and `>= 2` JSON lines as framing errors.
pub fn parse_trace_json_stdout(
    authority: &str,
    stdout: &str,
    stderr: &str,
    elapsed_ms: u64,
) -> Result<AuthorityRunResult, String> {
    parse_trace_json_stdout_with_expected_args(authority, stdout, stderr, elapsed_ms, None)
}

/// Entry-count-checked variant of [`parse_trace_json_stdout`] enforcing
/// zero-exit outcome authentication: co-occurring `ANNEAL_ITREE_PRE_ABORT:`
/// lines, `outcome_kind = "aborted"`, and unauthenticated
/// `outcome_kind = "fault_ub"` lines outside `anneal_rt::ScheduleDecodeFailed`
/// all fail closed.
pub fn parse_trace_json_stdout_with_expected_args(
    authority: &str,
    stdout: &str,
    stderr: &str,
    elapsed_ms: u64,
    expected_entry_slots: Option<usize>,
) -> Result<AuthorityRunResult, String> {
    if stdout.lines().any(|l| l.trim().starts_with(PRE_ABORT_JSON_PREFIX)) {
        return Err(format!(
            "{authority} emitted unexpected `{PRE_ABORT_JSON_PREFIX}` alongside zero-exit `{TRACE_JSON_PREFIX}` line"
        ));
    }
    let json_str = extract_unique_prefixed_line(authority, stdout, stderr, TRACE_JSON_PREFIX)?;
    let res = parse_raw_trace_json(
        authority,
        stdout,
        json_str,
        stderr,
        elapsed_ms,
        expected_entry_slots,
    )?;
    match &res.outcome {
        TerminalOutcome::Returned { .. } | TerminalOutcome::Unwound { .. } => Ok(res),
        TerminalOutcome::FaultUb { detail } if is_rust_scheduled_return_decode_fault(detail) => {
            Ok(res)
        }
        other => Err(format!(
            "{authority} zero-exit trace disallowed non-authenticated outcome {other:?}"
        )),
    }
}

/// Parse the single `ANNEAL_ITREE_PRE_ABORT:` stdout line flushed immediately
/// before `std::process::abort()` when a scheduled `EnvAction::Abort` fires.
pub fn parse_pre_abort_stdout(
    authority: &str,
    stdout: &str,
    stderr: &str,
    elapsed_ms: u64,
) -> Result<AuthorityRunResult, String> {
    parse_pre_abort_stdout_with_expected_args(authority, stdout, stderr, elapsed_ms, None)
}

/// Entry-count-checked variant of [`parse_pre_abort_stdout`].
pub fn parse_pre_abort_stdout_with_expected_args(
    authority: &str,
    stdout: &str,
    stderr: &str,
    elapsed_ms: u64,
    expected_entry_slots: Option<usize>,
) -> Result<AuthorityRunResult, String> {
    if stdout.lines().any(|l| l.trim().starts_with(TRACE_JSON_PREFIX)) {
        return Err(format!(
            "{authority} emitted both `{PRE_ABORT_JSON_PREFIX}` and `{TRACE_JSON_PREFIX}`"
        ));
    }
    let json_str = extract_unique_prefixed_line(authority, stdout, stderr, PRE_ABORT_JSON_PREFIX)?;
    let res = parse_raw_trace_json(
        authority,
        stdout,
        json_str,
        stderr,
        elapsed_ms,
        expected_entry_slots,
    )?;
    if !matches!(res.outcome, TerminalOutcome::Aborted { .. }) {
        return Err(format!(
            "{authority} pre-abort line had non-aborted outcome {:?}",
            res.outcome
        ));
    }
    Ok(res)
}
