// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Optional pluggable adapter for external `anneal-mir-eval` binaries.
//!
//! Probes `ANNEAL_MIR_EVAL_BIN` and `PATH`, returning
//! [`MirEvalAvailability::Unavailable`] cleanly when `ANNEAL_MIR_EVAL_BIN` is
//! unset and no executable is on `PATH`, failing closed with
//! [`MirEvalAvailability::InvalidConfig`] whenever an explicit
//! `ANNEAL_MIR_EVAL_BIN` override is invalid, and validating exit-code / JSON
//! protocol invariants strictly when invoked.

mod probe;
mod protocol;

pub use probe::{MirEvalAdapter, MirEvalAvailability, build_mir_eval_invocation_with_env};
pub use protocol::{parse_mir_eval_output, parse_mir_eval_output_with_expected_args};
