// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The `anneal-mir-eval` JSON protocol and its strict validation.

use serde::Deserialize;

use crate::{outcome::AuthorityRunResult, spec::ReturnShape};

mod outcome;
mod value;

pub(super) use outcome::parse_mir_eval_output_with_fuel_and_shape;

#[derive(Deserialize)]
struct RawEvalTrace {
    outcome: RawEvalOutcome,
    #[serde(default)]
    boundary_slots: Option<Vec<Vec<Option<u8>>>>,
}

#[derive(Deserialize)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case")]
enum RawEvalOutcome {
    Returned(RawEvalTerminal),
    Aborted(serde::de::IgnoredAny),
    Fault(RawEvalFault),
    OutOfFuel,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum RawEvalTerminal {
    Returned { ret: RawEvalVal },
    Unwound {},
}

#[derive(Deserialize)]
struct RawEvalFault {
    kind: String,
    reason: String,
}

#[derive(Deserialize)]
struct RawEvalPtr {
    alloc_id: Option<u64>,
    offset_bytes: u64,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum RawEvalTagRepr {
    ZeroSized,
    Scalar { width: String },
}

#[derive(Deserialize)]
struct RawEvalEnumTy {
    #[serde(default)]
    discriminants: Vec<String>,
    #[serde(default)]
    tag_repr: Option<RawEvalTagRepr>,
}

#[derive(Deserialize)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case")]
enum RawEvalVal {
    Scalar(RawEvalScalar),
    Ptr(RawEvalPtr),
    Bool(bool),
    Char(char),
    Ordering(String),
    Unit,
    EnumVal {
        #[serde(default)]
        ty: Option<RawEvalEnumTy>,
        variant: usize,
    },
    Tuple(Vec<RawEvalVal>),
    Bytes(serde::de::IgnoredAny),
    #[serde(other)]
    Other,
}

#[derive(Deserialize)]
struct RawEvalScalar {
    width: String,
    signed: bool,
    bits: String,
}

/// Parse `anneal-mir-eval eval --json` output into an [`AuthorityRunResult`],
/// cross-checking exit codes (`0` Returned/Unwound, `2` Undefined, `3`
/// Unsupported/OutOfFuel, `4` Aborted) and deriving `mem_digest` strictly from
/// `mir_eval`'s own JSON output (never synthesizing from harness inputs).
pub fn parse_mir_eval_output(
    exit_code: Option<i32>,
    stdout: &str,
    stderr: &str,
    elapsed_ms: u64,
) -> AuthorityRunResult {
    parse_mir_eval_output_with_fuel_and_shape(exit_code, stdout, stderr, 0, elapsed_ms, None, None)
}

/// Entry-count- and shape-parameterized variant of [`parse_mir_eval_output`].
#[allow(clippy::too_many_arguments)]
pub fn parse_mir_eval_output_with_expected_args(
    exit_code: Option<i32>,
    stdout: &str,
    stderr: &str,
    fuel: u64,
    elapsed_ms: u64,
    ret_shape: Option<&ReturnShape>,
    expected_entry_slots: Option<usize>,
) -> AuthorityRunResult {
    parse_mir_eval_output_with_fuel_and_shape(
        exit_code,
        stdout,
        stderr,
        fuel,
        elapsed_ms,
        ret_shape,
        expected_entry_slots,
    )
}
