// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Sections 1 through 5c: forged Pass 1 checked-environment keys, module
//! headers, `_unsafe_rec` headers, and `validateReplayMap` invariants.

use anneal_audit::Failure;

use super::*;

/// Runs sections 1 through 5c and returns the checker.
pub(super) fn rejects_forged_keys_headers_and_replay_maps(
    mut checker: Checker,
    stage: PathBuf,
    forged_lib: PathBuf,
    core_edge: Vec<ImportEdge>,
    inspect_pass1_mod: &impl Fn(&mut Checker, &str, &Path, bool, Vec<ImportEdge>) -> Failure,
) -> Checker {
    checker = headers::rejects_forged_keys_and_headers(
        checker,
        &stage,
        &forged_lib,
        core_edge.clone(),
        inspect_pass1_mod,
    );
    replay_map::rejects_forged_replay_maps(
        checker,
        &stage,
        &forged_lib,
        core_edge,
        inspect_pass1_mod,
    )
}

#[path = "pass1_replay_invariants/headers.rs"]
mod headers;
#[path = "pass1_replay_invariants/replay_map.rs"]
mod replay_map;
