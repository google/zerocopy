// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Synthetic CLI argument, diagnostic escaping, and ordering tests.

use super::*;

#[test]
fn help_and_usage_errors() {
    for args in [&["--help"][..], &["anneal-obligations", "-h"]] {
        let out = run(args);
        assert!(out.status.success(), "{}", stderr(&out));
        assert!(stdout(&out).contains("--audit-assumptions"));
    }
    for (args, needle) in [
        (&[][..], "at least one --receipt"),
        (&["--format", "yaml", "--spec", "x.rs"], "unknown format"),
        (&["--receipt"], "--receipt needs a value"),
        (&["--bogus"], "unknown argument"),
        (&["--spec-src-root", "src", "--receipt", "r.json"], "needs at least one --spec"),
        (&["--crate", "a", "--crate", "b", "--spec", "x.rs"], "--crate may be given once"),
    ] {
        let out = run(args);
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(stderr(&out).contains(needle), "{args:?}: {}", stderr(&out));
    }
}

#[test]
fn malformed_inputs_exit_2() {
    let dir = Scratch::new("malformed");
    let mut bad = receipt();
    bad["taint_reasons"] = json!(["unpinned_lean"]);
    let bad = dir.write("bad.json", &bad);
    let out = run([Path::new("--receipt"), &bad]);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr(&out).contains("disagrees with taint_reasons"), "{}", stderr(&out));

    let text = dir.0.join("text.json");
    fs::write(&text, "not json").unwrap();
    let out = run([Path::new("--request"), &text]);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr(&out).contains("is not valid JSON"), "{}", stderr(&out));

    let out = run(["--receipt", "/nonexistent/receipt.json"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr(&out).contains("cannot read"), "{}", stderr(&out));

    // `--spec` diagnostics and CLI flag diagnostics escape control, bidi, and
    // Unicode line/paragraph-separator characters before printing to stderr.
    let bad_spec = dir.0.join("bad_spec.rs");
    fs::write(&bad_spec, "#[anneal::spec(bogus(\"\x1b[2J\u{202e}\u{2028}\r\"))]\npub fn f() {}\n")
        .unwrap();
    let out = run([Path::new("--spec"), &bad_spec]);
    assert_eq!(out.status.code(), Some(2));
    let err = stderr(&out);
    assert!(
        !err.contains('\x1b')
            && !err.contains('\r')
            && !err.contains('\u{202e}')
            && !err.contains('\u{2028}'),
        "{err:?}"
    );
    assert!(err.contains("\\u{1b}[2J"), "{err}");

    let out = run(["--unknown-\x1b[31m\u{202e}"]);
    assert_eq!(out.status.code(), Some(2));
    let err = stderr(&out);
    assert!(!err.contains('\x1b') && !err.contains('\u{202e}'), "{err:?}");
}

#[test]
fn json_ledger_is_independent_of_argument_order() {
    let dir = Scratch::new("order");
    let r = dir.write("r.json", &receipt());
    let q = dir.write("q.json", &request(&["b"]));
    // Repeating an input changes nothing.
    let repeated = run([
        Path::new("--format"),
        Path::new("json"),
        Path::new("--receipt"),
        &r,
        Path::new("--receipt"),
        &r,
        Path::new("--request"),
        &q,
    ]);
    let forward = run([
        Path::new("--format"),
        Path::new("json"),
        Path::new("--receipt"),
        &r,
        Path::new("--request"),
        &q,
    ]);
    let backward = run([
        Path::new("--request"),
        &q,
        Path::new("--receipt"),
        &r,
        Path::new("--format"),
        Path::new("json"),
    ]);
    assert!(forward.status.success(), "{}", stderr(&forward));
    assert_eq!(forward.stdout, backward.stdout);
    assert_eq!(forward.stdout, repeated.stdout);
    let ledger: Value = serde_json::from_slice(&forward.stdout).unwrap();
    assert_eq!(ledger["schema"], json!("anneal-obligations/1"));
    assert_eq!(ledger["crate"], json!("demo"));
    let items: Vec<(&str, &str)> = ledger["items"]
        .as_array()
        .unwrap()
        .iter()
        .map(|i| (i["id"].as_str().unwrap(), i["tier"].as_str().unwrap()))
        .collect();
    assert_eq!(items, [("rust-path-v1::a", "proven_conditional"), ("rust-path-v1::b", "deferred")]);
    assert_eq!(
        ledger["items"][0]["conditions"],
        json!(["candidate_tier_model", "selected_unit_scope"])
    );
}
