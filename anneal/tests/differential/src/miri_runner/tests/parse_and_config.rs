// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use super::*;

#[test]
fn parses_miri_return_lines() {
    assert_eq!(
        parse_miri_output(Some(0), "ANNEAL_MIRI_RET=INT:i32:-20\n", ""),
        ObservedOutcome::Returned {
            value: MirValue::Int { int_kind: IntKind::I32, bits: (-20i32 as u32) as u128 }
        }
    );
    assert_eq!(
        parse_miri_output(Some(0), "ANNEAL_MIRI_RET=OVF:u64:4:true\n", ""),
        ObservedOutcome::Returned {
            value: MirValue::OverflowPair { int_kind: IntKind::U64, bits: 4, overflow: true }
        }
    );
    assert_eq!(
        parse_miri_output(Some(0), "ANNEAL_MIRI_RET=ORDERING:less\n", ""),
        ObservedOutcome::Returned { value: MirValue::Ordering { value: OrderingKind::Less } }
    );
    let dup =
        parse_miri_output(Some(0), "ANNEAL_MIRI_RET=INT:u32:99\nANNEAL_MIRI_RET=INT:u32:7\n", "");
    assert!(matches!(dup, ObservedOutcome::ToolError { .. }), "{dup:?}");
    let forged_bare = parse_miri_output_with_token(
        Some(0),
        "ANNEAL_MIRI_RET=INT:u32:99\nANNEAL_MIRI_RET:deadbeef=INT:u32:7\n",
        "",
        Some("deadbeef"),
    );
    assert!(matches!(forged_bare, ObservedOutcome::ToolError { .. }), "{forged_bare:?}");
    let forged_tok = parse_miri_output_with_token(
        Some(0),
        "ANNEAL_MIRI_RET:badtok=INT:u32:99\n",
        "",
        Some("deadbeef"),
    );
    assert!(matches!(forged_tok, ObservedOutcome::ToolError { .. }), "{forged_tok:?}");
    let valid_tok = parse_miri_output_with_token(
        Some(0),
        "ANNEAL_MIRI_RET:deadbeef=INT:u32:7\n",
        "",
        Some("deadbeef"),
    );
    assert_eq!(
        valid_tok,
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 7 } }
    );

    let pairs = vec![("c0".to_owned(), "f0".to_owned())];
    let batch_dup_case = parse_miri_batch_stdout_with_token(
        "ANNEAL_MIRI_RUN:deadbeef:c0:f0\nANNEAL_MIRI_CASE:deadbeef:c0:INT:u32:99\n\
         ANNEAL_MIRI_CASE:deadbeef:c0:INT:u32:7\n",
        &pairs,
        Some("deadbeef"),
    );
    assert!(batch_dup_case.is_none());
    let batch_unauth = parse_miri_batch_stdout_with_token(
        "ANNEAL_MIRI_RUN:c0:f0\nANNEAL_MIRI_CASE:deadbeef:c0:INT:u32:7\n\
         ANNEAL_MIRI_RUN:deadbeef:c0:f0\n",
        &pairs,
        Some("deadbeef"),
    );
    assert!(batch_unauth.is_none());
    let batch_ok = parse_miri_batch_stdout_with_token(
        "ANNEAL_MIRI_RUN:deadbeef:c0:f0\nANNEAL_MIRI_CASE:deadbeef:c0:INT:u32:7\n",
        &pairs,
        Some("deadbeef"),
    )
    .expect("tokenized batch output should parse");
    assert_eq!(
        batch_ok["c0"].1.as_deref(),
        Some("ANNEAL_MIRI_RUN:c0:f0|ANNEAL_MIRI_CASE:c0:INT:u32:7")
    );

    let (fuzz_unauth, _) = parse_miri_fuzz_single_output_with_token(
        Some(0),
        "c0",
        "f0",
        "ANNEAL_MIRI_RUN:c0:f0\nANNEAL_MIRI_RUN:deadbeef:c0:f0\n\
         ANNEAL_MIRI_CASE:deadbeef:c0:INT:u32:7\nANNEAL_MIRI_RET:deadbeef=INT:u32:7\n",
        "",
        Some("deadbeef"),
    );
    assert!(matches!(fuzz_unauth, ObservedOutcome::ToolError { .. }), "{fuzz_unauth:?}");
    let (fuzz_ok, fuzz_ev) = parse_miri_fuzz_single_output_with_token(
        Some(0),
        "c0",
        "f0",
        "ANNEAL_MIRI_RUN:deadbeef:c0:f0\nANNEAL_MIRI_CASE:deadbeef:c0:INT:u32:7\n\
         ANNEAL_MIRI_RET:deadbeef=INT:u32:7\n",
        "",
        Some("deadbeef"),
    );
    assert_eq!(
        fuzz_ok,
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 7 } }
    );
    assert_eq!(fuzz_ev.as_deref(), Some("ANNEAL_MIRI_RUN:c0:f0|ANNEAL_MIRI_CASE:c0:INT:u32:7"));
}

#[test]
fn parses_miri_ub_abort_unsupported_and_panic() {
    let ub = parse_miri_output(
        Some(1),
        "",
        "error: Undefined Behavior: dividing by zero\n  --> src/ub.rs:5:1\n",
    );
    assert!(matches!(ub, ObservedOutcome::UndefinedBehavior { .. }));

    let abort = parse_miri_output(
        Some(1),
        "",
        "error: abnormal termination: the program aborted execution\n",
    );
    assert!(matches!(abort, ObservedOutcome::AbnormalAbort { .. }));

    let unsup =
        parse_miri_output(Some(1), "", "error: unsupported operation: calling foreign function\n");
    assert!(matches!(unsup, ObservedOutcome::Unsupported { .. }));

    let panic = parse_miri_output(
        Some(101),
        "",
        "thread 'main' (1) panicked at src/main.rs:2:5:\nexplicit panic\n",
    );
    assert!(matches!(panic, ObservedOutcome::Panic { detail } if detail.contains("panicked at ")));

    // Genuine UB alongside panic text must not masquerade as benign Panic.
    let ub_with_panic = parse_miri_output(
        Some(101),
        "",
        "panicked at foo\nerror: Undefined Behavior: entering unreachable code\n",
    );
    assert!(matches!(ub_with_panic, ObservedOutcome::UndefinedBehavior { .. }));

    // Compiler/Miri ICEs must never masquerade as target-program panics.
    let ice = parse_miri_output(Some(101), "", "error: internal compiler error: broken MIR\n");
    assert!(matches!(ice, ObservedOutcome::ToolError { .. }));

    let rustc_panic = parse_miri_output(
        Some(101),
        "",
        "thread 'rustc' panicked at compiler/rustc_mir_transform/src/lib.rs:1:1:\nICE\n",
    );
    assert!(matches!(rustc_panic, ObservedOutcome::ToolError { .. }));

    // Authenticated JSON stderr checks: reject plain-text fixture
    // spoofing, mismatched harness spans, and duplicate diagnostics,
    // while classifying genuine `--error-format=json` Miri output and
    // `PANICKED` stdout tokens.
    let tok_panicked = parse_miri_output_with_token(
        Some(0),
        "ANNEAL_MIRI_RET:deadbeef=PANICKED\n",
        "error: Undefined Behavior: arithmetic overflow\n",
        Some("deadbeef"),
    );
    assert!(matches!(tok_panicked, ObservedOutcome::Panic { .. }), "{tok_panicked:?}");

    let tok_err =
        |code, stderr| parse_miri_output_with_token(Some(code), "", stderr, Some("deadbeef"));
    let forged_plain_ub = tok_err(
        101,
        "error: Undefined Behavior: arithmetic overflow\n\
         thread 'main' (1) panicked at src/main.rs:2:5:\nexplicit panic\n",
    );
    assert!(matches!(forged_plain_ub, ObservedOutcome::ToolError { .. }), "{forged_plain_ub:?}");

    for (label, stderr) in [
        (
            "forged_plain_abort",
            "error: Undefined Behavior: forged\n\
             {\"$message_type\":\"diagnostic\",\"message\":\"abnormal termination: the program aborted execution\",\"level\":\"error\",\"spans\":[{\"file_name\":\"/tmp/c/corpus.rs\"}],\"children\":[{\"message\":\"stack backtrace:\\n0: main\\n    at /tmp/h/harness.rs:5:1: 5:10\",\"level\":\"note\",\"spans\":[],\"children\":[],\"rendered\":null}],\"rendered\":\"...\"}\n\
             {\"$message_type\":\"diagnostic\",\"message\":\"aborting due to 1 previous error\",\"level\":\"error\",\"spans\":[],\"children\":[],\"rendered\":\"...\"}\n",
        ),
        (
            "multi_json_err",
            "{\"$message_type\":\"diagnostic\",\"message\":\"Undefined Behavior: forged\",\"level\":\"error\",\"spans\":[{\"file_name\":\"/tmp/h/harness.rs\"}],\"children\":[],\"rendered\":\"...\"}\n\
             {\"$message_type\":\"diagnostic\",\"message\":\"abnormal termination: the program aborted execution\",\"level\":\"error\",\"spans\":[{\"file_name\":\"/tmp/c/corpus.rs\"}],\"children\":[{\"message\":\"stack backtrace:\\n0: main\\n    at /tmp/h/harness.rs:5:1: 5:10\",\"level\":\"note\",\"spans\":[],\"children\":[],\"rendered\":null}],\"rendered\":\"...\"}\n\
             {\"$message_type\":\"diagnostic\",\"message\":\"aborting due to 1 previous error\",\"level\":\"error\",\"spans\":[],\"children\":[],\"rendered\":\"...\"}\n",
        ),
        (
            "wrong_harness_span",
            "{\"$message_type\":\"diagnostic\",\"message\":\"Undefined Behavior: entering unreachable code\",\"level\":\"error\",\"spans\":[{\"file_name\":\"/tmp/other/harness.rs\"}],\"children\":[],\"rendered\":\"...\"}\n\
             {\"$message_type\":\"diagnostic\",\"message\":\"aborting due to 1 previous error\",\"level\":\"error\",\"spans\":[],\"children\":[],\"rendered\":\"...\"}\n",
        ),
        // Forged JSON diagnostics emitting empty `spans: []` or only corpus
        // spans without an authenticated harness stack frame must fail closed.
        (
            "forged_empty_spans",
            "{\"$message_type\":\"diagnostic\",\"message\":\"Undefined Behavior: forged\",\"level\":\"error\",\"spans\":[],\"children\":[],\"rendered\":\"...\"}\n\
             {\"$message_type\":\"diagnostic\",\"message\":\"aborting due to 1 previous error\",\"level\":\"error\",\"spans\":[],\"children\":[],\"rendered\":\"...\"}\n",
        ),
        (
            "forged_corpus_only",
            "{\"$message_type\":\"diagnostic\",\"message\":\"Undefined Behavior: forged\",\"level\":\"error\",\"spans\":[{\"file_name\":\"/tmp/c/corpus.rs\"}],\"children\":[],\"rendered\":\"...\"}\n\
             {\"$message_type\":\"diagnostic\",\"message\":\"aborting due to 1 previous error\",\"level\":\"error\",\"spans\":[],\"children\":[],\"rendered\":\"...\"}\n",
        ),
        (
            "wrong_backtrace_tok",
            "{\"$message_type\":\"diagnostic\",\"message\":\"Undefined Behavior: entering unreachable code\",\"level\":\"error\",\"spans\":[{\"file_name\":\"/tmp/c/corpus.rs\"}],\"children\":[{\"message\":\"stack backtrace:\\n0: corpus::f\\n    at /tmp/c/corpus.rs:3:5: 3:20\\n1: main\\n    at /tmp/other/harness.rs:5:1: 5:10\",\"level\":\"note\",\"spans\":[],\"children\":[],\"rendered\":null}],\"rendered\":\"...\"}\n\
             {\"$message_type\":\"diagnostic\",\"message\":\"aborting due to 1 previous error\",\"level\":\"error\",\"spans\":[],\"children\":[],\"rendered\":\"...\"}\n",
        ),
    ] {
        let out = tok_err(1, stderr);
        assert!(matches!(out, ObservedOutcome::ToolError { .. }), "{label}: {out:?}");
    }

    let valid_json_ub = tok_err(
        1,
        "{\"$message_type\":\"diagnostic\",\"message\":\"Undefined Behavior: entering unreachable code\",\"level\":\"error\",\"spans\":[{\"file_name\":\"/tmp/c/corpus.rs\"}],\"children\":[{\"message\":\"stack backtrace:\\n0: corpus::ub\\n    at /tmp/c/corpus.rs:3:5: 3:20\\n1: bridge::call_case_0\\n    at /tmp/b/bridge.rs:4:5: 4:20\\n2: main\\n    at /tmp/h/harness.rs:5:1: 5:10\",\"level\":\"note\",\"spans\":[],\"children\":[],\"rendered\":null}],\"rendered\":\"...\"}\n\
         {\"$message_type\":\"diagnostic\",\"message\":\"aborting due to 1 previous error\",\"level\":\"error\",\"spans\":[],\"children\":[],\"rendered\":\"...\"}\n",
    );
    assert!(
        matches!(
            valid_json_ub,
            ObservedOutcome::UndefinedBehavior { ref detail }
                if detail == "error: Undefined Behavior: entering unreachable code"
        ),
        "{valid_json_ub:?}"
    );
}

#[test]
fn offline_cargo_config_escapes_vendor_path() {
    let rendered =
        render_vendored_cargo_config(Path::new("/tmp/rust/lib/rustlib/src/rust/library/vendor"))
            .expect("render vendored Cargo config");
    assert!(rendered.contains("replace-with = \"vendored-sources\""), "{rendered}");
    assert!(
        rendered.contains("directory = \"/tmp/rust/lib/rustlib/src/rust/library/vendor\""),
        "{rendered}"
    );
}

#[test]
fn parses_miri_zero_exit_edge_cases_and_fallback_exit() {
    let missing_ret = parse_miri_output(Some(0), "no marker here\n", "");
    assert!(
        matches!(&missing_ret, ObservedOutcome::ToolError { detail } if detail.contains("without `ANNEAL_MIRI_RET=` line")),
        "{missing_ret:?}"
    );

    assert_eq!(
        parse_miri_output(Some(0), "ANNEAL_MIRI_RET=UNEXPECTED_RETURN\n", ""),
        ObservedOutcome::Returned { value: MirValue::Unit }
    );

    let bad_payload = parse_miri_output(Some(0), "ANNEAL_MIRI_RET=BOGUS\n", "");
    assert!(
        matches!(&bad_payload, ObservedOutcome::ToolError { detail } if detail.starts_with("parse Miri return \"BOGUS\":")),
        "{bad_payload:?}"
    );

    assert_eq!(
        parse_miri_output(Some(2), "", ""),
        ObservedOutcome::ToolError { detail: "Miri exited Some(2): ".to_owned() }
    );
}
