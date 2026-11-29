// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Stdlib feature-filtered and constant-item Phase-0 capture tripwire tests.

use super::*;

#[test]
fn stdlib_core_crate_tripwire_observes_unstable_features_without_manifest_taint() {
    let stdlib_source = br#"#![feature(no_core, lang_items, f16)]
#![no_core]
#[lang = "pointee_sized"]
pub trait PointeeSized {}
#[lang = "meta_sized"]
pub trait MetaSized: PointeeSized {}
#[lang = "sized"]
pub trait Sized: MetaSized {}
#[lang = "copy"]
pub trait Copy {}
impl Copy for u8 {}
pub fn selected(x: u8) -> u8 { x }
"#;

    // Baseline `--stdlib-crate=core` capture succeeds while keeping
    // normal-crate manifest feature taint fields empty/omitted.
    let baseline = CaptureFixture::new(stdlib_source);
    let baseline_out = baseline
        .command_for_crate("core")
        .args(["--select=selected", "--stdlib-crate=core"])
        .output()
        .unwrap();
    assert!(baseline_out.status.success(), "{baseline_out:?}");
    assert_eq!(parse_status(&baseline_out)["status"], "captured");
    let baseline_cfg = &baseline.manifest()["configuration"];
    assert_eq!(baseline_cfg["stdlib_crate"], "core");
    for key in [
        "observed_unstable_features",
        "incomplete_observed_unstable_features",
        "stabilized_features_present",
    ] {
        assert!(baseline_cfg.get(key).is_none(), "unexpected stdlib manifest key {key}");
    }

    // Setting only the feature filter without activating the crate selftest
    // trigger has no effect.
    let filter_only = CaptureFixture::new(stdlib_source);
    let filter_only_out = filter_only
        .command_for_crate("core")
        .args([
            "--select=selected",
            "--stdlib-crate=core",
            "--env",
            "ANNEAL_PHASE0_TRIPWIRE_SELFTEST_FEATURE=f16",
        ])
        .output()
        .unwrap();
    assert!(filter_only_out.status.success(), "{filter_only_out:?}");
    assert_eq!(parse_status(&filter_only_out)["status"], "captured");

    // Activating the crate-level selftest filtered on an unstable feature
    // enabled by `--stdlib-crate=core` (`f16`) fails closed with zero
    // artifacts, proving `CrateFacts.observed_unstable_features` is populated
    // under stdlib captures.
    let tripped = CaptureFixture::new(stdlib_source);
    let tripped_out = tripped
        .command_for_crate("core")
        .args([
            "--select=selected",
            "--stdlib-crate=core",
            "--env",
            "ANNEAL_PHASE0_TRIPWIRE_SELFTEST=ITREE-DEMO_CRATE-000000000001",
            "--env",
            "ANNEAL_PHASE0_TRIPWIRE_SELFTEST_FEATURE=f16",
        ])
        .output()
        .unwrap();
    assert_eq!(tripped_out.status.code(), Some(1), "{tripped_out:?}");
    let failure = parse_status(&tripped_out);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    let diag = failure["diagnostics"][0].as_str().unwrap_or_default();
    assert!(
        diag.contains("[PHASE0_TRIPWIRE:ITREE-DEMO_CRATE-000000000001]"),
        "expected structured stdlib crate-hook tripwire tag, got: {diag}"
    );
    tripped.assert_no_capture_artifacts();

    // Filtering the same crate-level selftest on an allowed `core` feature not
    // enabled by the fixture (`adt_const_params`) admits capture while keeping
    // manifest feature taint fields empty.
    let non_matching = CaptureFixture::new(stdlib_source);
    let non_matching_out = non_matching
        .command_for_crate("core")
        .args([
            "--select=selected",
            "--stdlib-crate=core",
            "--env",
            "ANNEAL_PHASE0_TRIPWIRE_SELFTEST=ITREE-DEMO_CRATE-000000000001",
            "--env",
            "ANNEAL_PHASE0_TRIPWIRE_SELFTEST_FEATURE=adt_const_params",
        ])
        .output()
        .unwrap();
    assert!(non_matching_out.status.success(), "{non_matching_out:?}");
    assert_eq!(parse_status(&non_matching_out)["status"], "captured");
    let non_matching_cfg = &non_matching.manifest()["configuration"];
    assert_eq!(non_matching_cfg["stdlib_crate"], "core");
    for key in [
        "observed_unstable_features",
        "incomplete_observed_unstable_features",
        "stabilized_features_present",
    ] {
        assert!(non_matching_cfg.get(key).is_none(), "unexpected stdlib manifest key {key}");
    }
}

#[test]
fn whole_crate_const_assoc_const_and_anon_const_hit_body_tripwire() {
    let const_only_source = br#"
pub const NAMED_SUM: u32 = 1 + 2;

pub enum Tag {
    A = 1 + 1,
}

pub trait ValueProvider {
    const ASSOC_VAL: u32;
}

impl ValueProvider for Tag {
    const ASSOC_VAL: u32 = 3 + 4;
}

pub fn use_arr() -> [u8; 2 + 2] {
    [0; 2 + 2]
}
"#;
    let baseline = CaptureFixture::new(const_only_source);
    let ok_out = baseline.command().arg("--scope=crate").output().unwrap();
    assert!(ok_out.status.success(), "{ok_out:?}");
    assert_eq!(parse_status(&ok_out)["status"], "captured");

    // Under `--scope=crate` with an active per-body tripwire, `Const`,
    // `AssocConst`, and `AnonConst` CTFE MIR items must each enter
    // `unsupported` with `[PHASE0_TRIPWIRE:...]` alongside callable items.
    let tripped = CaptureFixture::new(const_only_source);
    let tripped_out = tripped
        .command()
        .args(["--scope=crate", "--env", "ANNEAL_PHASE0_TRIPWIRE_SELFTEST=ITREE-DEMO-000000000001"])
        .output()
        .unwrap();
    assert_eq!(tripped_out.status.code(), Some(1), "{tripped_out:?}");
    let failure = parse_status(&tripped_out);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    let unsupported = failure["unsupported"].as_array().expect("unsupported items array");
    for expected_path_substr in ["NAMED_SUM", "ASSOC_VAL", "{constant#"] {
        let matched = unsupported
            .iter()
            .find(|item| item["path"].as_str().is_some_and(|p| p.contains(expected_path_substr)));
        let item = matched.unwrap_or_else(|| {
            panic!("missing constant MIR refusal for {expected_path_substr:?} in {failure}")
        });
        let reason = item["reason"].as_str().unwrap_or_default();
        assert!(
            reason.contains("[PHASE0_TRIPWIRE:ITREE-DEMO-000000000001]"),
            "expected structured tripwire tag on constant MIR item {item}, got: {reason}"
        );
    }
    tripped.assert_no_capture_artifacts();
}
