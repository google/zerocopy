// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The full target-audit pipeline through the stubs, and fail-closed
//! handling of stub kernel rejections.

use super::*;

#[test]
fn synthetic_ndjson_comparator_runs_full_target_audit_pipeline_without_v435_install() {
    let (harness, res) =
        run_synthetic_ndjson_pipeline(StubBehavior::Accept, StubBehavior::Accept);
    let report = res.expect("synthetic NDJSON comparator run_target must succeed");
    assert_eq!(report["auditMode"], json!("ndjson_comparator"));
    assert_eq!(report["replay"], json!(true));
    assert_eq!(report["kernelsPassed"], json!(["nanoda_bin", "con-ron"]));
    for key in ["leanexportSha256", "nanodaBinSha256", "conRonSha256"] {
        assert!(cargo_anneal::is_sha256_hex(report[key].as_str().unwrap()));
    }

    // The report carries the admitted import graph, and each closure lists
    // exactly the declarations it reaches, attributed to their modules, so
    // the unreached `Trusted.Unused` model module appears in no closure and
    // receives no `moduleIdentities` entry.
    let graph = report["graph"].as_object().expect("audit.graph must be an object");
    for module in [
        "Trusted.MirSemantics",
        "Trusted.Unused",
        "Captured",
        "Spec",
        "Expected",
        "Init.Prelude",
        "Init.Core",
    ] {
        assert!(graph.contains_key(module), "audit.graph lacks {module}: {graph:?}");
    }
    let closure = |key: &str| -> Vec<(String, String)> {
        report[key]
            .as_array()
            .unwrap_or_else(|| panic!("missing {key}"))
            .iter()
            .map(|e| {
                (
                    e["name"].as_str().unwrap().to_owned(),
                    e["module"].as_str().unwrap().to_owned(),
                )
            })
            .collect()
    };
    let model = closure("modelClosure");
    assert!(model.contains(&(
        "Trusted.MirSemantics.UnitTheorem".to_owned(),
        "Trusted.MirSemantics".to_owned()
    )));
    assert!(model.iter().all(|(_, m)| m == "Trusted.MirSemantics" || m.starts_with("Init.")));
    assert!(
        closure("subjectClosure")
            .contains(&("Captured.program".to_owned(), "Captured".to_owned()))
    );
    assert!(
        closure("specificationClosure")
            .contains(&("Spec.specs".to_owned(), "Spec".to_owned()))
    );
    for key in ["subjectClosure", "modelClosure", "specificationClosure"] {
        assert!(
            closure(key)
                .iter()
                .all(|(n, m)| n != m && m != "Trusted.Unused" && graph.contains_key(m)),
            "{key}"
        );
    }
    let identities = report["moduleIdentities"].as_object().expect("moduleIdentities");
    assert!(identities.contains_key("Trusted.MirSemantics"), "{identities:?}");
    assert!(!identities.contains_key("Trusted.Unused"), "{identities:?}");

    // Confirm both inspecting kernel stubs actually ran in order and
    // validated exact CLI flags, config JSON, and NDJSON declarations.
    let calls = harness.invocations();
    let tools: Vec<&str> = calls.iter().map(|c| c["tool"].as_str().unwrap()).collect();
    assert_eq!(tools, vec!["nanoda_bin", "con-ron"]);
    assert_eq!(calls[0]["config"]["unpermitted_axiom_hard_error"], json!(true));
    assert_eq!(calls[0]["config"]["nat_extension"], json!(true));
    assert_eq!(calls[0]["config"]["string_extension"], json!(true));
    assert_eq!(calls[1]["argv"][0], json!("--verified"));
    assert!(calls[0]["stats"]["decl_count"].as_u64().is_some_and(|n| n >= 6));
    assert!(calls[1]["stats"]["decl_count"].as_u64().is_some_and(|n| n >= 6));
}

/// The comparator route fails closed whenever either required kernel
/// rejects the export, by a nonzero exit or by a Lean panic marker on
/// stderr despite exit code 0, without a `v4.35.0` install.
#[test]
fn synthetic_ndjson_comparator_fails_closed_when_a_stub_kernel_rejects() {
    let rejecting = StubBehavior::Fail { exit_code: 1, diagnostic: "type mismatch" };
    let panicking = StubBehavior::PanicAtExitZero { diagnostic: "PANIC at Lean.Kernel" };
    for (label, nanoda_bin, con_ron, code, needle) in [
        (
            "nanoda_bin exit 1",
            rejecting,
            StubBehavior::Accept,
            1,
            "nanoda_bin rejected proof export",
        ),
        (
            "con-ron exit 1",
            StubBehavior::Accept,
            rejecting,
            1,
            "con-ron rejected proof export",
        ),
        ("nanoda_bin panic", panicking, StubBehavior::Accept, 2, "Lean runtime panic marker"),
        ("con-ron panic", StubBehavior::Accept, panicking, 2, "Lean runtime panic marker"),
    ] {
        let (harness, res) = run_synthetic_ndjson_pipeline(nanoda_bin, con_ron);
        let err = res.expect_err(label);
        assert_eq!(err.code, code, "{label}: {err}");
        assert!(err.message.contains(needle), "{label}: {err}");
        let (phase, expected_tools): (&str, &[&str]) = if nanoda_bin == StubBehavior::Accept {
            ("con-ron", &["nanoda_bin", "con-ron"])
        } else {
            ("nanoda", &["nanoda_bin"])
        };
        assert!(err.phase.contains(phase), "{label}: {err}");
        let calls = harness.invocations();
        let tools: Vec<&str> = calls.iter().map(|c| c["tool"].as_str().unwrap()).collect();
        assert_eq!(tools, expected_tools, "{label}");
    }
}

#[test]
fn synthetic_ndjson_comparator_rejects_nanoda_nonzero_exit() {
    let (harness, res) = run_synthetic_ndjson_pipeline(
        StubBehavior::Fail {
            exit_code: 1,
            diagnostic: "injected nanoda_bin kernel rejection",
        },
        StubBehavior::Accept,
    );
    let err = res.unwrap_err();
    assert_eq!(err.code, 1, "nanoda_bin failure must fail with policy code 1: {err}");
    assert_eq!(err.phase, "ndjson-nanoda", "{err}");
    assert!(err.message.contains("injected nanoda_bin kernel rejection"), "{err}");

    // Must fail closed before invoking `con-ron`.
    let calls = harness.invocations();
    let tools: Vec<&str> = calls.iter().map(|c| c["tool"].as_str().unwrap()).collect();
    assert_eq!(tools, vec!["nanoda_bin"]);
}

#[test]
fn synthetic_ndjson_comparator_rejects_con_ron_nonzero_exit() {
    let (harness, res) = run_synthetic_ndjson_pipeline(
        StubBehavior::Accept,
        StubBehavior::Fail { exit_code: 1, diagnostic: "injected con-ron kernel rejection" },
    );
    let err = res.unwrap_err();
    assert_eq!(err.code, 1, "con-ron failure must fail with policy code 1: {err}");
    assert_eq!(err.phase, "ndjson-con-ron", "{err}");
    assert!(err.message.contains("injected con-ron kernel rejection"), "{err}");

    let calls = harness.invocations();
    let tools: Vec<&str> = calls.iter().map(|c| c["tool"].as_str().unwrap()).collect();
    assert_eq!(tools, vec!["nanoda_bin", "con-ron"]);
}
