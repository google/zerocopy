// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Seam 4: the closed positive `#![feature(...)]` allowlist, accepted
//! features, and operator-allowed unstable features.

use super::*;

#[path = "feature_allowlist/operator_unstable.rs"]
mod operator_unstable;
#[path = "feature_allowlist/positive_allowlist.rs"]
mod positive_allowlist;

#[test]
fn seam_4_positive_feature_allowlist_and_accepted_features() {
    positive_allowlist::seam_4_positive_feature_allowlist_and_accepted_features();
}

#[test]
fn seam_4b_operator_allowed_unstable_features() {
    operator_unstable::seam_4b_operator_allowed_unstable_features();
}
