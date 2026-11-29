// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `--allow-unstable-feature`: name validation, conflicts, taint, and
//! forwarding to capture.

use super::*;

#[path = "unstable_features/capture_forwarding.rs"]
mod capture_forwarding;
#[path = "unstable_features/flag_validation_and_taint.rs"]
mod flag_validation_and_taint;

#[test]
fn allow_unstable_feature_flag_validates_names_and_conflicts() {
    flag_validation_and_taint::allow_unstable_feature_flag_validates_names_and_conflicts();
}

#[test]
fn allow_unstable_feature_flag_marks_early_failure_receipt_tainted() {
    flag_validation_and_taint::allow_unstable_feature_flag_marks_early_failure_receipt_tainted();
}

#[test]
fn verify_forwards_allowed_unstable_features_and_authenticates_capture() {
    capture_forwarding::verify_forwards_allowed_unstable_features_and_authenticates_capture();
}

#[test]
fn allow_unstable_feature_conflicts_with_stdlib_crate_request() {
    flag_validation_and_taint::allow_unstable_feature_conflicts_with_stdlib_crate_request();
}
