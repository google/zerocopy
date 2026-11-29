// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests for `SuiteMetrics` red-flag gates, `ObservedOutcome` JSON encoding,
//! and scalar range validation.

use super::*;

pub(super) fn red_flags_reject_empty_missing_polarities_or_zero_kernel_checks() {
    let empty = SuiteMetrics::from_outcomes([]);
    assert!(empty.check_red_flags().is_err());

    let only_pass =
        SuiteMetrics::from_outcomes([(&Verdict::AgreeValue { value: int_u32(1) }, true)]);
    assert!(only_pass.check_red_flags().is_err());

    let missing_kernel_ub = SuiteMetrics::from_outcomes([
        (&Verdict::AgreeValue { value: int_u32(1) }, true),
        (&Verdict::AgreeUndefinedBehavior, false),
        (
            &Verdict::SoundConservativeAbstraction {
                miri: Box::new(ObservedOutcome::AbnormalAbort { detail: "abort".to_owned() }),
                lean_detail: "unsupported".to_owned(),
            },
            false,
        ),
    ]);
    assert!(missing_kernel_ub.check_red_flags().is_err());

    let complete = SuiteMetrics::from_outcomes([
        (&Verdict::AgreeValue { value: int_u32(1) }, true),
        (&Verdict::AgreeUndefinedBehavior, true),
        (
            &Verdict::SoundConservativeAbstraction {
                miri: Box::new(ObservedOutcome::AbnormalAbort { detail: "abort".to_owned() }),
                lean_detail: "unsupported".to_owned(),
            },
            false,
        ),
    ]);
    assert_eq!(complete.check_red_flags().unwrap(), 7);
}

pub(super) fn observed_outcome_json_has_no_duplicate_kind_keys_and_round_trips() {
    let returned = ret_u32(42);
    let serialized = serde_json::to_string(&returned).expect("serialize ObservedOutcome");
    assert_eq!(
        serialized.matches("\"kind\"").count(),
        2,
        "expected outer outcome kind + nested value.kind in {serialized}"
    );
    let top_val: serde_json::Value = serde_json::from_str(&serialized).unwrap();
    assert_eq!(top_val["kind"], "returned");
    assert_eq!(top_val["value"]["kind"], "int");
    let parsed: ObservedOutcome =
        serde_json::from_str(&serialized).expect("round-trip ObservedOutcome");
    assert_eq!(parsed, returned);
}

pub(super) fn scalar_range_validation_enforced() {
    assert_eq!(IntKind::I8.parse_decimal_bits("-128").unwrap(), 128);
    assert!(IntKind::I8.parse_decimal_bits("-129").is_err());
    assert!(IntKind::U8.parse_decimal_bits("256").is_err());
    assert_eq!(
        IntKind::I32.format_decimal(IntKind::I32.parse_decimal_bits("-2147483648").unwrap()),
        "-2147483648"
    );
    assert_eq!(IntKind::Isize.format_rust_literal((i64::MIN as u64) as u128), "isize::MIN");
}
