// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Shared differential test-case specification and standalone Rust/Miri harness
//! rendering helpers.
//!
//! The harness renderer lives in `harness` and the stdout parsers in `parse`;
//! this module re-exports their public functions.

use std::fmt::Write as _;

use serde::{Deserialize, Serialize};

use crate::{
    outcome::{
        AuthorityRunResult, CallerFrameLaw, DisclosedGapSpec, ExpectedConservativeSpec,
        ExpectedUbSpec, IntKind, OrderingVal, SpineCompareMode, TerminalOutcome, TraceVal,
        compute_boundary_mem_digest, is_rust_scheduled_return_decode_fault,
        validate_boundary_slots_for_outcome,
    },
    trace_observer::{
        EnvAction, EnvSchedule, ObservableEvent, ObservableSpine, PRE_ABORT_JSON_PREFIX,
        PRE_ENTRY_JSON_PREFIX, render_embedded_trace_prelude,
    },
};

/// Prefix marking the structured JSON result line emitted by standalone
/// `rustc` and `miri` execution harnesses.
pub const TRACE_JSON_PREFIX: &str = "ANNEAL_ITREE_TRACE_JSON:";

/// High-level corpus or fuzzer category.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CaseCategory {
    ScalarBitwise,
    PaddedAggregatesAndEnums,
    BranchLoopCfg,
    MultiCallChain,
    MetamorphicInliningDuality,
    NegativeUbAndOverApprox,
    FuzzGenerated,
}

/// Return type shape used to serialize return values from generated Rust/Miri
/// binaries into canonical [`TraceVal`] JSON.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "shape", rename_all = "snake_case")]
pub enum ReturnShape {
    Scalar { kind: IntKind },
    Bool,
    Char,
    Ordering,
    Unit,
    PaddedStruct { type_name: String },
    OpaquePtr,
}

impl ReturnShape {
    /// Render a Rust expression that converts `ret_var` into a JSON string
    /// matching [`TraceVal`].
    pub fn render_rust_to_json_expr(&self, ret_var: &str) -> String {
        match self {
            Self::Scalar { kind } => {
                let kind_name = kind.rust_name();
                let bits_expr = match kind {
                    IntKind::U8 => format!("{ret_var} as u128"),
                    IntKind::U16 => format!("{ret_var} as u128"),
                    IntKind::U32 => format!("{ret_var} as u128"),
                    IntKind::U64 => format!("{ret_var} as u128"),
                    IntKind::U128 => ret_var.to_owned(),
                    IntKind::Usize => format!("{ret_var} as u128"),
                    IntKind::I8 => format!("({ret_var} as u8) as u128"),
                    IntKind::I16 => format!("({ret_var} as u16) as u128"),
                    IntKind::I32 => format!("({ret_var} as u32) as u128"),
                    IntKind::I64 => format!("({ret_var} as u64) as u128"),
                    IntKind::I128 => format!("{ret_var} as u128"),
                    IntKind::Isize => format!("({ret_var} as usize) as u128"),
                };
                format!("anneal_rt::json_scalar(\"{kind_name}\", {bits_expr})")
            }
            Self::Bool => format!("anneal_rt::json_bool({ret_var})"),
            Self::Char => format!("anneal_rt::json_char({ret_var})"),
            Self::Ordering => format!("anneal_rt::json_ordering({ret_var})"),
            Self::Unit => format!("{{ let () = {ret_var}; anneal_rt::json_unit() }}"),
            Self::PaddedStruct { type_name } => {
                format!("anneal_rt::json_padded({type_name:?}, &{ret_var})")
            }
            Self::OpaquePtr => {
                format!("anneal_rt::json_scalar(\"usize\", ({ret_var} as usize != 0) as u128)")
            }
        }
    }

    /// Render a Rust expression capturing canonical layout-aware post-execution
    /// return bytes (`Vec<Option<u8>>`) for `boundary_slots` `mem_digest`.
    pub fn render_rust_ret_bytes_expr(&self, ret_var: &str) -> String {
        match self {
            Self::Scalar { .. }
            | Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::PaddedStruct { .. } => {
                format!("anneal_rt::capture_value_bytes(&{ret_var})")
            }
            Self::OpaquePtr => {
                format!("anneal_rt::capture_value_bytes(&(({ret_var} as usize != 0) as usize))")
            }
        }
    }
}

/// How the Lean trace runner should build/capture the `Trusted.MirAst.Program`
/// for a [`TraceTestCase`].
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "source", rename_all = "snake_case")]
pub enum LeanProgramSpec {
    /// Capture `select_fn` from `pure_rust_source` directly with
    /// `anneal-rustc-capture` and evaluate it in Lean.
    CapturedRust { crate_name: String, select_fn: String },
    /// Capture each leaf helper in `captured_callees` from `pure_rust_source`
    /// with `anneal-rustc-capture`, splice those real captured MIR bodies into
    /// a multi-call `Trusted.MirAst.Program` alongside `caller_lean_body`
    /// (which uses `TerminatorKind.call` targeting the captured callee
    /// indices), and verify both Mode (a) conservative refusal and Mode (b)
    /// compositional multi-call execution.
    MultiCallWithCapturedCallees {
        crate_name: String,
        captured_callees: Vec<String>,
        caller_lean_body: String,
        caller_identity: String,
        external_callees: Vec<String>,
    },
    /// Directly evaluate a synthesized `Trusted.MirAst.Program` expression
    /// (e.g. cleanup unwind blocks, `assert`, or fuzzer-generated multi-call
    /// MIR programs) in both Mode (a) and Mode (b).
    SyntheticMirAst { program_lean_expr: String, external_callees: Vec<String> },
}

fn contains_lean_terminator_token(expr: &str, token: &str) -> bool {
    let bytes = expr.as_bytes();
    let t_bytes = token.as_bytes();
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut start = 0usize;
    while let Some(rel) = expr[start..].find(token) {
        let idx = start + rel;
        let end = idx + t_bytes.len();
        let before_ok = idx == 0 || !is_ident(bytes[idx - 1]);
        let after_ok = end == bytes.len() || !is_ident(bytes[end]);
        if before_ok && after_ok {
            return true;
        }
        start = end;
    }
    false
}

impl LeanProgramSpec {
    /// Returns `true` when this Lean program spec requires conservative
    /// refusal (`CaptureRefused`) under `StrictVerbatim` (`evalMirStepBy`) —
    /// specifically non-empty `external_callees` or `.cleanup`/`.unwindResume`/
    /// `.coreCall` boundaries not modeled in strict verbatim mode.
    pub fn requires_strict_refusal(&self) -> bool {
        let (expr, external_callees) = match self {
            Self::CapturedRust { .. } => return false,
            Self::MultiCallWithCapturedCallees { caller_lean_body, external_callees, .. } => {
                (caller_lean_body.as_str(), external_callees.as_slice())
            }
            Self::SyntheticMirAst { program_lean_expr, external_callees } => {
                (program_lean_expr.as_str(), external_callees.as_slice())
            }
        };
        if !external_callees.is_empty() {
            return true;
        }
        [
            ".cleanup",
            "UnwindAction.cleanup",
            ".coreCall",
            "TerminatorKind.coreCall",
            ".unwindResume",
            "TerminatorKind.unwindResume",
        ]
        .iter()
        .any(|tok| contains_lean_terminator_token(expr, tok))
    }
}

/// Source-inlined single-body Rust twin paired with a multi-call case to verify
/// metamorphic inlining duality across `rustc` (`-O0`/`-O2`), `miri`, and Lean
/// (`CompositionalITree` multi-call == `StrictVerbatim` single-body).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct MetamorphicTwin {
    pub crate_name: String,
    pub pure_rust_source: String,
    pub entry_fn: String,
}

/// Expected high-level outcome classification for suite reporting.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ExpectedCaseClass {
    /// All authorities should agree cleanly (`TraceVerdict::Agree` with Miri).
    Agree,
    /// Strict Lean / capture conservatively refuses or faults unsupported while
    /// Rust/Miri succeeds (`TraceVerdict::ConservativeOverApprox` in strict
    /// mode, or `Agree` in compositional mode).
    ConservativeOverApprox,
    /// Explicitly disclosed boundary gap artifact.
    DisclosedGap,
    /// Negative UB probe: Miri detects UB and Lean either detects UB (`Agree`)
    /// or conservatively refuses (`ConservativeOverApprox`), NEVER
    /// `UnsoundAccept`. Host `rustc` is skipped on UB inputs.
    UndefinedBehavior,
    /// Panicking / unwinding case: Rust, Miri, and Compositional Lean all
    /// unwind cleanly while preserving caller frames.
    Unwind,
    /// Scheduled boundary abort case: `rustc`, `miri`, and Compositional Lean
    /// all terminate via `Aborted` without executing caller unwind drops.
    Abort,
}

/// Complete specification of one differential test case.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TraceTestCase {
    pub id: String,
    pub category: CaseCategory,
    pub pure_rust_source: String,
    pub traced_rust_source: Option<String>,
    pub entry_fn: String,
    pub rust_arg_exprs: Vec<String>,
    pub lean_args: Vec<TraceVal>,
    pub ret_shape: ReturnShape,
    pub lean_program_spec: LeanProgramSpec,
    pub metamorphic_inlined_twin: Option<MetamorphicTwin>,
    pub env_schedule: EnvSchedule,
    pub fuel: u64,
    pub spine_mode: SpineCompareMode,
    pub expected_class: ExpectedCaseClass,
    #[serde(default)]
    pub expected_ub: Option<ExpectedUbSpec>,
    #[serde(default)]
    pub expected_conservative: Option<ExpectedConservativeSpec>,
    pub disclosed_gap: Option<DisclosedGapSpec>,
}

impl TraceTestCase {
    /// Returns `true` when this case intentionally exercises Undefined Behavior
    /// so host `rustc` must never execute it natively without Miri's guard.
    pub fn is_expected_ub(&self) -> bool {
        self.expected_class == ExpectedCaseClass::UndefinedBehavior
    }

    /// Returns `true` when this test case requires conservative refusal
    /// (`CaptureRefused`) under `StrictVerbatim`, either due to unmodeled
    /// boundaries in `lean_program_spec` or non-empty `env_schedule` actions.
    pub fn requires_strict_refusal(&self) -> bool {
        !self.env_schedule.is_empty()
            || self.expected_class == ExpectedCaseClass::Unwind
            || self.lean_program_spec.requires_strict_refusal()
    }
}

mod harness;
mod parse;

pub use self::{
    harness::render_standalone_rust_harness,
    parse::{
        parse_pre_abort_stdout, parse_pre_abort_stdout_with_expected_args,
        parse_pre_entry_slots_stdout, parse_trace_json_stdout,
        parse_trace_json_stdout_with_expected_args,
    },
};
