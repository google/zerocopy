// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `--overwrite-artifacts` replacement and input-protection rules.

#[path = "overwrite/failure_and_shard_plan.rs"]
mod failure_and_shard_plan;
#[path = "overwrite/replace_and_refuse.rs"]
mod replace_and_refuse;

#[test]
fn overwrite_artifacts_replaces_only_earlier_artifacts() {
    replace_and_refuse::overwrite_artifacts_replaces_only_earlier_artifacts();
}

#[test]
fn overwrite_artifacts_refuses_destinations_holding_inputs() {
    replace_and_refuse::overwrite_artifacts_refuses_destinations_holding_inputs();
}

#[test]
fn overwrite_artifacts_drops_earlier_success_evidence_on_failure() {
    failure_and_shard_plan::overwrite_artifacts_drops_earlier_success_evidence_on_failure();
}

#[test]
fn overwrite_artifacts_replaces_retained_shard_plan_snapshot() {
    failure_and_shard_plan::overwrite_artifacts_replaces_retained_shard_plan_snapshot();
}
