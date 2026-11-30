// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! JSON outcome parsing and `build_eval_args_raw` argument formatting tests.

use super::*;

pub(super) fn parses_mir_eval_json_variants_and_rejects_unmasked_or_exit_mismatch() {
    let ret_json = r#"{
        "body_id": 0,
        "identity": "rust-path-v1::demo",
        "steps_executed": 3,
        "fuel_limit": 200,
        "outcome": {
            "kind": "returned",
            "value": {
                "kind": "returned",
                "ret": { "kind": "scalar", "value": { "width": "i32", "signed": false, "bits": "42" } },
                "caller_mem": { "allocations": [] }
            }
        },
        "events": []
    }"#;
    assert_eq!(
        parse_mir_eval_output(Some(0), ret_json, ""),
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 42 } }
    );
    assert_eq!(
        parse_mir_eval_output_with_body(Some(0), ret_json, "", Some((0, "rust-path-v1::demo"))),
        (
            ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 42 } },
            Some(0),
        )
    );
    for wrong_expected in [(1, "rust-path-v1::demo"), (0, "rust-path-v1::other")] {
        let (out, bid) =
            parse_mir_eval_output_with_body(Some(0), ret_json, "", Some(wrong_expected));
        assert!(
            matches!(out, ObservedOutcome::ToolError { ref detail } if detail.contains("body identity mismatch")),
            "expected body identity mismatch for {wrong_expected:?}, got {out:?}"
        );
        assert_eq!(bid, None);
    }
    assert!(matches!(
        parse_mir_eval_output(Some(2), ret_json, ""),
        ObservedOutcome::ToolError { .. }
    ));

    let non_canonical_json = r#"{
        "outcome": {
            "kind": "returned",
            "value": {
                "kind": "returned",
                "ret": { "kind": "scalar", "value": { "width": "i32", "signed": false, "bits": "4294967300" } }
            }
        }
    }"#;
    assert!(matches!(
        parse_mir_eval_output(Some(0), non_canonical_json, ""),
        ObservedOutcome::ToolError { .. }
    ));

    let ovf_json = r#"{
        "outcome": {
            "kind": "returned",
            "value": {
                "kind": "returned",
                "ret": {
                    "kind": "tuple",
                    "value": [
                        { "kind": "scalar", "value": { "width": "i64", "signed": false, "bits": "4" } },
                        { "kind": "bool", "value": true }
                    ]
                }
            }
        }
    }"#;
    assert_eq!(
        parse_mir_eval_output(Some(0), ovf_json, ""),
        ObservedOutcome::Returned {
            value: MirValue::OverflowPair { int_kind: IntKind::U64, bits: 4, overflow: true }
        }
    );
    let (ovf_missing_ident_out, ovf_missing_ident_id) =
        parse_mir_eval_output_with_body(Some(0), ovf_json, "", Some((0, "rust-path-v1::demo")));
    assert_eq!(
        ovf_missing_ident_id, None,
        "trace missing body_id/identity must fail closed when identity is required"
    );
    assert!(
        matches!(
            &ovf_missing_ident_out,
            ObservedOutcome::ToolError { detail } if detail.contains("body identity mismatch")
        ),
        "expected ToolError containing `body identity mismatch`, got {ovf_missing_ident_out:?}"
    );

    let ub_json = r#"{
        "outcome": {
            "kind": "fault",
            "value": { "kind": "undefined", "reason": "division by zero" }
        }
    }"#;
    assert!(matches!(
        parse_mir_eval_output(Some(2), ub_json, ""),
        ObservedOutcome::UndefinedBehavior { .. }
    ));
    assert!(matches!(
        parse_mir_eval_output(Some(0), ub_json, ""),
        ObservedOutcome::ToolError { .. }
    ));

    let unsup_json = r#"{
        "outcome": {
            "kind": "fault",
            "value": { "kind": "unsupported", "reason": "unsupported terminator" }
        }
    }"#;
    assert!(matches!(
        parse_mir_eval_output(Some(3), unsup_json, ""),
        ObservedOutcome::Unsupported { .. }
    ));
    assert!(matches!(
        parse_mir_eval_output(Some(2), unsup_json, ""),
        ObservedOutcome::ToolError { .. }
    ));

    let aborted_json = r#"{
        "outcome": {
            "kind": "aborted",
            "value": { "caller_mem": { "slots": [] } }
        }
    }"#;
    assert!(matches!(
        parse_mir_eval_output(Some(4), aborted_json, ""),
        ObservedOutcome::AbnormalAbort { .. }
    ));
    assert!(matches!(
        parse_mir_eval_output(Some(0), aborted_json, ""),
        ObservedOutcome::ToolError { .. }
    ));
}

pub(super) fn build_eval_args_passes_resolved_body_index() {
    let case = LitmusCase {
        id: "c1".to_owned(),
        source_rel: std::path::PathBuf::from("src/a.rs"),
        source_abs: std::path::PathBuf::from("/tmp/src/a.rs"),
        function: "fn_name".to_owned(),
        category: "arith".to_owned(),
        expected: crate::verdict::Expectation::Pass,
        miri_ub_contains: None,
        expected_miri: None,
        args: vec![MirValue::Int { int_kind: IntKind::U32, bits: 7 }],
        expected_return: Some(MirValue::Int { int_kind: IntKind::U32, bits: 8 }),
        fuel: 42,
    };
    let args = build_eval_args_raw(Path::new("/tmp/cap.json"), 7, &case.args, case.fuel).unwrap();
    let strings: Vec<String> = args.into_iter().map(|s| s.to_string_lossy().into_owned()).collect();
    assert_eq!(
        strings,
        vec!["eval", "/tmp/cap.json", "--body", "7", "--fuel", "42", "--json", "--arg", "u32:7"]
    );
}

#[test]
fn parses_mir_eval_value_variants_unwound_out_of_fuel_and_errors() {
    let wrap = |inner: &str| format!(r#"{{"body_id":4,"outcome":{inner}}}"#);
    let ret = |v: &str| {
        wrap(&format!(r#"{{"kind":"returned","value":{{"kind":"returned","ret":{v}}}}}"#))
    };

    for (json_val, expected) in [
        (r#"{"kind":"bool","value":true}"#, MirValue::Bool { value: true }),
        (r#"{"kind":"char","value":"λ"}"#, MirValue::Char { scalar: 0x03BB }),
        (
            r#"{"kind":"ordering","value":"Equal"}"#,
            MirValue::Ordering { value: OrderingKind::Equal },
        ),
        (r#"{"kind":"unit"}"#, MirValue::Unit),
        (
            r#"{"kind":"enum_val","value":{"variant":2}}"#,
            MirValue::Enum {
                enum_type: String::new(),
                variant: "variant#2".into(),
                variant_index: 2,
            },
        ),
    ] {
        assert_eq!(
            parse_mir_eval_output_with_body(Some(0), &ret(json_val), "", None),
            (ObservedOutcome::Returned { value: expected }, Some(4))
        );
    }

    let unw = wrap(r#"{"kind":"returned","value":{"kind":"unwound"}}"#);
    let oof = wrap(r#"{"kind":"out_of_fuel"}"#);
    assert!(matches!(parse_mir_eval_output(Some(0), &unw, ""), ObservedOutcome::Unwound { .. }));
    assert!(matches!(parse_mir_eval_output(Some(3), &oof, ""), ObservedOutcome::OutOfFuel { .. }));

    let mystery = r#"{"outcome":{"kind":"fault","value":{"kind":"mystery","reason":"x"}}}"#;
    let bad_tup = ret(
        r#"{"kind":"tuple","value":[{"kind":"bool","value":true},{"kind":"bool","value":false}]}"#,
    );
    let short_tup = ret(r#"{"kind":"tuple","value":[{"kind":"unit"}]}"#);
    let bad_char = ret(r#"{"kind":"char","value":"ab"}"#);
    let bad_ord = ret(r#"{"kind":"ordering","value":"gt"}"#);
    let future = ret(r#"{"kind":"future_variant"}"#);
    for (code, out, err, needle) in [
        (Some(2), unw.as_str(), "", "Unwound JSON"),
        (Some(0), oof.as_str(), "", "out_of_fuel JSON"),
        (None, "", "  killed ", "failed (exit None): killed"),
        (Some(1), "", "bad", "failed (exit Some(1)): bad"),
        (Some(0), "{bad", "", "parse anneal-mir-eval JSON"),
        (Some(0), r#"{"outcome":{"kind":"bogus"}}"#, "", "parse anneal-mir-eval JSON"),
        (Some(2), mystery, "", "unknown anneal-mir-eval fault kind"),
        (Some(0), &bad_char, "", "parse anneal-mir-eval JSON"),
        (Some(0), &bad_ord, "", "invalid Ordering"),
        (Some(0), &bad_tup, "", "non-OverflowPair tuple"),
        (Some(0), &short_tup, "", "unsupported return value variant"),
        (Some(0), &future, "", "unsupported return value variant"),
    ] {
        let (parsed, body) = parse_mir_eval_output_with_body(code, out, err, None);
        assert!(
            matches!(parsed, ObservedOutcome::ToolError { ref detail } if detail.contains(needle)),
            "{parsed:?}"
        );
        assert_eq!(body, None);
    }
}

#[test]
fn build_eval_args_raw_formats_all_supported_variants_and_rejects_overflow_pair() {
    let vals = [
        MirValue::Int { int_kind: IntKind::I8, bits: 255 },
        MirValue::Int { int_kind: IntKind::U16, bits: 9 },
        MirValue::Bool { value: false },
        MirValue::Char { scalar: 0x03BB },
        MirValue::Ordering { value: OrderingKind::Greater },
        MirValue::Unit,
        MirValue::Enum { enum_type: "E".into(), variant: "B".into(), variant_index: 2 },
    ];
    let got: Vec<String> = build_eval_args_raw(Path::new("/c.json"), 3, &vals, 99)
        .unwrap()
        .into_iter()
        .map(|s| s.into_string().unwrap())
        .collect();
    assert_eq!(
        got.join(" "),
        "eval /c.json --body 3 --fuel 99 --json --arg i8:-1 --arg u16:9 --arg bool:false --arg char:U+03BB --arg ordering:greater --arg unit:() --arg variant:2"
    );
    let err = build_eval_args_raw(
        Path::new("/c.json"),
        0,
        &[MirValue::OverflowPair { int_kind: IntKind::U32, bits: 1, overflow: false }],
        10,
    )
    .unwrap_err();
    assert!(err.contains("OverflowPair"), "{err}");
}
