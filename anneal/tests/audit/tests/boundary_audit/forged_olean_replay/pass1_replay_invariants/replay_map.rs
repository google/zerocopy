// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Sections 5 through 5c: forged `validateReplayMap` invariants.

use super::*;

#[path = "replay_map/ctors_and_asym.rs"]
mod ctors_and_asym;
#[path = "replay_map/mutual_all.rs"]
mod mutual_all;
#[path = "replay_map/variants.rs"]
mod variants;

/// Runs sections 5 through 5c and returns the checker.
pub(super) fn rejects_forged_replay_maps(
    mut checker: Checker,
    stage: &Path,
    forged_lib: &Path,
    core_edge: Vec<ImportEdge>,
    inspect_pass1_mod: &impl Fn(&mut Checker, &str, &Path, bool, Vec<ImportEdge>) -> Failure,
) -> Checker {
    checker = mutual_all::rejects_forged_mutual_all(
        checker,
        stage,
        forged_lib,
        core_edge.clone(),
        inspect_pass1_mod,
    );
    checker = ctors_and_asym::rejects_forged_ctors_and_asym(
        checker,
        stage,
        forged_lib,
        core_edge.clone(),
        inspect_pass1_mod,
    );
    variants::rejects_forged_replay_variants(
        checker,
        stage,
        forged_lib,
        core_edge,
        inspect_pass1_mod,
    )
}
