// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The `anneal_rt` prelude embedded in standalone `rustc` and Miri
//! harnesses, and the JSON line prefixes it emits.

mod capture;
mod emit;
mod schedule;

/// Prefix emitted right before invoking the subject entry function so Miri UB
/// runs still authenticate evaluated entry argument `boundary_slots`.
pub const PRE_ENTRY_JSON_PREFIX: &str = "ANNEAL_ITREE_PRE_ENTRY:";

/// Prefix emitted immediately before `std::process::abort()` when a scheduled
/// `EnvAction::Abort` fires inside a standalone `rustc` or `miri` harness.
pub const PRE_ABORT_JSON_PREFIX: &str = "ANNEAL_ITREE_PRE_ABORT:";

/// Render a self-contained, zero-dependency, Miri-clean Rust prelude module
/// (`mod anneal_rt`) embedded in standalone `rustc` and `miri` execution
/// harnesses so host binaries and Miri emit structured observable traces,
/// dynamic padding-mask checks, `EnvSchedule` actions (`ReturnBytes`, `Unwind`,
/// and real `std::process::abort()`), and boundary byte snapshots without
/// external crate dependencies.
pub fn render_embedded_trace_prelude() -> &'static str {
    concat!(capture::anneal_rt_capture!(), schedule::anneal_rt_schedule!(), emit::anneal_rt_emit!())
}
