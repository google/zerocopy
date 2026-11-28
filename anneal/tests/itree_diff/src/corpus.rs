// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Curated multi-category differential trace corpus spanning:
//! 1. Multi-arg scalar & bitwise functions (`5` cases)
//! 2. Padded `#[repr(C)]` structs & fieldless enums (`4` cases)
//! 3. Multi-block branching & loop CFGs (`5` `FullBranchesAndCalls` cases)
//! 4. Multi-step & multi-call chains (`8` cases covering `0..3+` calls, nested
//!    stacks, cleanup unwinds, scheduled `ReturnBytes`, scheduled `Abort`
//!    without drop execution, and invalid scheduled bit-pattern `FaultUb`)
//! 5. Metamorphic inlining duality pairs (`5` cases comparing multi-call
//!    execution against source-inlined single-body twins across all active
//!    authorities)
//! 6. Negative UB, conservative over-approximation, and disclosed-gap probes
//!    (`6` cases)

use crate::{
    outcome::{
        ConservativeRefKind, DisclosedGapKind, DisclosedGapSpec, ExpectedConservativeSpec,
        ExpectedUbSpec, IntKind, SpineCompareMode, TraceVal, UbFaultClass,
    },
    spec::{
        CaseCategory, ExpectedCaseClass, LeanProgramSpec, MetamorphicTwin, ReturnShape,
        TraceTestCase,
    },
    trace_observer::{EnvAction, EnvSchedule},
};

mod builders;
mod multi_call;
mod negative;
mod single_body;
mod sources;

use builders::*;
use sources::*;

/// Filter corpus cases by substring match on `case.id`, failing closed when an
/// explicit filter matches zero cases so typos never silently pass with
/// `total=0`.
pub fn filter_corpus_cases(
    mut corpus: Vec<TraceTestCase>,
    filter: Option<&str>,
) -> Result<Vec<TraceTestCase>, String> {
    if let Some(substr) = filter {
        corpus.retain(|c| c.id.contains(substr));
        if corpus.is_empty() {
            return Err(format!("corpus filter {substr:?} matched 0 cases"));
        }
    }
    Ok(corpus)
}

/// Build the full curated differential trace corpus covering all 6 categories
/// (`33` cases).
pub fn curated_corpus() -> Vec<TraceTestCase> {
    let mut cases = Vec::with_capacity(33);

    single_body::push_scalar_cases(&mut cases);
    single_body::push_struct_and_enum_cases(&mut cases);
    single_body::push_control_flow_cases(&mut cases);
    multi_call::push_call_chain_cases(&mut cases);
    multi_call::push_inlining_cases(&mut cases);
    negative::push_negative_cases(&mut cases);

    cases
}
