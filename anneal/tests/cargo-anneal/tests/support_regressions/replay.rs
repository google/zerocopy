// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Command replay: stdin handling, relocated evidence, external executables,
//! and recorded deadlines.

#[path = "replay/path_relocation.rs"]
mod path_relocation;
#[path = "replay/process_and_prefix.rs"]
mod process_and_prefix;

#[test]
fn replay_tolerates_a_wrapper_that_closes_stdin() {
    process_and_prefix::replay_tolerates_a_wrapper_that_closes_stdin();
}

#[cfg(unix)]
#[test]
fn relative_tmpdir_records_absolute_paths_and_replays_moved_evidence() {
    path_relocation::relative_tmpdir_records_absolute_paths_and_replays_moved_evidence();
}

#[test]
fn moved_replay_relocates_owned_paths_and_preserves_literal_values() {
    path_relocation::moved_replay_relocates_owned_paths_and_preserves_literal_values();
}

#[test]
fn replay_preserves_an_external_executable_with_a_similar_prefix() {
    process_and_prefix::replay_preserves_an_external_executable_with_a_similar_prefix();
}

#[test]
fn replay_reapplies_the_recorded_process_deadline() {
    process_and_prefix::replay_reapplies_the_recorded_process_deadline();
}
