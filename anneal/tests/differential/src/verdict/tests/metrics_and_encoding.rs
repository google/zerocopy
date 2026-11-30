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

#[test]
fn int_kind_parses_all_widths_and_formats_scalars() {
    let all = [
        (IntKind::U8, "i8", false),
        (IntKind::U16, "i16", false),
        (IntKind::U32, "i32", false),
        (IntKind::U64, "i64", false),
        (IntKind::U128, "i128", false),
        (IntKind::Usize, "isize", false),
        (IntKind::I8, "i8", true),
        (IntKind::I16, "i16", true),
        (IntKind::I32, "i32", true),
        (IntKind::I64, "i64", true),
        (IntKind::I128, "i128", true),
        (IntKind::Isize, "isize", true),
    ];
    for (kind, width, signed) in all {
        assert_eq!(IntKind::parse_rust_name(kind.rust_name()), Ok(kind));
        assert_eq!(IntKind::parse_rust_name(&format!(" {} ", kind.rust_name())), Ok(kind));
        assert_eq!(IntKind::from_lean_parts(width, signed), Ok(kind));
    }
    for bad in ["u256", "", "bool"] {
        assert!(IntKind::parse_rust_name(bad).is_err(), "{bad:?}");
    }
    for (w, s) in [("u8", false), ("i256", true), ("", false)] {
        assert!(IntKind::from_lean_parts(w, s).is_err(), "{w:?}");
    }

    let i128_min =
        IntKind::I128.parse_decimal_bits("-170141183460469231731687303715884105728").unwrap();
    assert_eq!(IntKind::I128.format_decimal(i128_min), "-170141183460469231731687303715884105728");
    assert_eq!(IntKind::I128.format_rust_literal(i128_min), "i128::MIN");
    let i128_max =
        IntKind::I128.parse_decimal_bits("170141183460469231731687303715884105727").unwrap();
    assert_eq!(
        IntKind::I128.format_rust_literal(i128_max),
        "(170141183460469231731687303715884105727i128)"
    );
    let u128_max =
        IntKind::U128.parse_decimal_bits("340282366920938463463374607431768211455").unwrap();
    assert_eq!(
        IntKind::U128.format_rust_literal(u128_max),
        "340282366920938463463374607431768211455u128"
    );

    assert_eq!(IntKind::I8.format_rust_literal(128), "i8::MIN");
    assert_eq!(IntKind::I16.format_rust_literal(0x8000), "i16::MIN");
    assert_eq!(IntKind::I32.format_rust_literal(0x8000_0000), "i32::MIN");
    assert_eq!(IntKind::I64.format_rust_literal(i64::MIN as u64 as u128), "i64::MIN");
    assert_eq!(
        IntKind::I32.format_rust_literal(IntKind::I32.parse_decimal_bits("-1").unwrap()),
        "(-1i32)"
    );
    assert_eq!(IntKind::U8.format_rust_literal(0), "0u8");
    assert_eq!(IntKind::I8.format_rust_literal(0), "(0i8)");

    for (k, raw) in [
        (IntKind::U128, "340282366920938463463374607431768211456"),
        (IntKind::I8, "128"),
        (IntKind::U8, "-1"),
        (IntKind::I32, "abc"),
        (IntKind::U32, ""),
    ] {
        assert!(k.parse_decimal_bits(raw).is_err(), "{k:?}: {raw:?}");
    }

    assert_eq!(IntKind::I8.to_lean_scalar(0x1ff), "⟨.i8, true, BitVec.ofNat 128 255⟩");
    assert_eq!(IntKind::U8.to_lean_scalar(0x105), "⟨.i8, false, BitVec.ofNat 128 5⟩");
    assert_eq!(IntKind::Usize.to_lean_scalar(42), "⟨.isize, false, BitVec.ofNat 128 42⟩");
    assert_eq!(IntKind::I8.to_mir_eval_arg(255), "i8:-1");
    assert_eq!(IntKind::U16.to_mir_eval_arg(9), "u16:9");
    assert_eq!(IntKind::Isize.to_mir_eval_arg(u64::MAX as u128), "isize:-1");
}

#[test]
fn ordering_kind_and_to_terminal_outcome_cover_all_variants() {
    for (raw, expected) in [
        ("less", OrderingKind::Less),
        (" Equal ", OrderingKind::Equal),
        ("GREATER", OrderingKind::Greater),
    ] {
        assert_eq!(OrderingKind::parse(raw), Ok(expected));
    }
    for bad in ["", "lt", "eq"] {
        assert!(OrderingKind::parse(bad).is_err(), "{bad:?}");
    }

    assert_eq!(
        ret_u32(5).to_terminal_outcome(),
        Ok(TerminalOutcome::Returned { value: int_u32(5) })
    );
    assert_eq!(
        ObservedOutcome::Panic { detail: "p".into() }.to_terminal_outcome(),
        Ok(TerminalOutcome::Unwound { detail: "p".into() })
    );
    assert_eq!(
        ObservedOutcome::Unwound { detail: "u".into() }.to_terminal_outcome(),
        Ok(TerminalOutcome::Unwound { detail: "u".into() })
    );
    assert_eq!(
        ObservedOutcome::AbnormalAbort { detail: "a".into() }.to_terminal_outcome(),
        Ok(TerminalOutcome::Aborted { detail: "a".into() })
    );
    assert_eq!(
        ObservedOutcome::UndefinedBehavior { detail: "ub".into() }.to_terminal_outcome(),
        Ok(TerminalOutcome::UndefinedBehavior { detail: "ub".into() })
    );
    assert_eq!(
        ObservedOutcome::Unsupported { detail: "s".into() }.to_terminal_outcome(),
        Ok(TerminalOutcome::Unsupported { detail: "s".into() })
    );
    assert_eq!(
        ObservedOutcome::InitUnsupported { detail: "i".into() }.to_terminal_outcome(),
        Ok(TerminalOutcome::Unsupported { detail: "i".into() })
    );
    assert_eq!(
        ObservedOutcome::OutOfFuel { detail: "f".into() }.to_terminal_outcome(),
        Ok(TerminalOutcome::OutOfFuel { detail: "f".into() })
    );
    assert_eq!(
        ObservedOutcome::ToolError { detail: "err".into() }.to_terminal_outcome(),
        Err("err".into())
    );
}

#[test]
fn outcomes_agree_mir_enforces_exact_fault_and_value_matrix() {
    let ub = ObservedOutcome::UndefinedBehavior { detail: "ub".into() };
    let panic = ObservedOutcome::Panic { detail: "p".into() };
    let unwound = ObservedOutcome::Unwound { detail: "u".into() };
    let abort = ObservedOutcome::AbnormalAbort { detail: "a".into() };
    let unsup = ObservedOutcome::Unsupported { detail: "s".into() };
    let init_unsup = ObservedOutcome::InitUnsupported { detail: "i".into() };
    let fuel = ObservedOutcome::OutOfFuel { detail: "f".into() };
    let tool = ObservedOutcome::ToolError { detail: "t".into() };

    assert!(outcomes_agree_mir(&ret_u32(42), &ret_u32(42)));
    assert!(!outcomes_agree_mir(&ret_u32(42), &ret_u32(43)));
    assert!(outcomes_agree_mir(&ub, &ub));
    assert!(outcomes_agree_mir(&unsup, &unsup));
    assert!(outcomes_agree_mir(&init_unsup, &unsup));
    assert!(!outcomes_agree_mir(&unsup, &init_unsup));
    assert!(outcomes_agree_mir(&fuel, &fuel));
    assert!(outcomes_agree_mir(&abort, &abort));
    for (a, b) in [(&panic, &panic), (&panic, &unwound), (&unwound, &panic), (&unwound, &unwound)] {
        assert!(outcomes_agree_mir(a, b));
    }
    for (a, b) in [
        (&ub, &ret_u32(1)),
        (&panic, &ub),
        (&abort, &panic),
        (&fuel, &unsup),
        (&tool, &tool),
        (&tool, &ub),
    ] {
        assert!(!outcomes_agree_mir(a, b));
    }
}
