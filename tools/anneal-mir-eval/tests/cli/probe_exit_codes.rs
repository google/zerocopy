// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `probe` exit code `3` for unsupported, empty, skipped, and unsafe
//! programs.

#[path = "probe_exit_codes/invalid_and_unsafe.rs"]
mod invalid_and_unsafe;
#[path = "probe_exit_codes/unsupported_program.rs"]
mod unsupported_program;

#[test]
fn cli_probe_exits_3_on_unsupported_program_even_with_empty_skipped_uninhabited_or_zero_cases() {
    unsupported_program::cli_probe_exits_3_on_unsupported_program_even_with_empty_skipped_uninhabited_or_zero_cases();
}

#[test]
fn cli_probe_exits_3_on_empty_64_invalid_skipped_unsafe_and_empty_identity() {
    invalid_and_unsafe::cli_probe_exits_3_on_empty_64_invalid_skipped_unsafe_and_empty_identity();
}
