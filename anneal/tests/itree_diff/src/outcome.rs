// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Canonical outcome algebra, caller-frame preservation laws, and 4-way
//! differential mismatch taxonomy.

use std::{
    collections::BTreeMap,
    fmt::{self, Write as _},
};

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::trace_observer::{ObservableEvent, ObservableSpine};

mod authority_and_ub;
mod caller_frame;
mod classify;
mod terminal;
mod values;

pub use self::{
    authority_and_ub::{
        AuthorityRunResult, ConservativeRefKind, DisclosedGapKind, DisclosedGapSpec,
        ExpectedConservativeSpec, ExpectedUbSpec, MetamorphicStatus, SpineCompareMode,
        UbFaultClass, classify_ub_fault_detail, is_rust_scheduled_return_decode_fault,
        ub_fault_causes_compatible,
    },
    caller_frame::{CallerFrameLaw, CallerFrameSnapshot},
    classify::{
        TraceVerdict, classify_four_way, classify_four_way_with_ub_guard, compare_spines,
        compare_ub_fault_results, normalize_unwind_reason, sha256_hex,
    },
    terminal::{
        TerminalOutcome, compute_boundary_mem_digest, validate_boundary_slots_for_outcome,
        validate_terminal_boundary_slots,
    },
    values::{IntKind, OrderingVal, TraceVal},
};
