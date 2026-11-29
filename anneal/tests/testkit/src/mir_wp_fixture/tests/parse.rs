// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Parsers for `verifyMirWpCoreTheorems` in `TrustedBoundary.lean`.

/// Extract the `def verifyMirWpCoreTheorems` function body from
/// `TrustedBoundary.lean`.
pub(super) fn extract_verify_mir_wp_body(source: &str) -> &str {
    let start = source
        .find("def verifyMirWpCoreTheorems")
        .expect("verifyMirWpCoreTheorems must exist in TrustedBoundary.lean");
    let tail = &source[start..];
    let end = tail[1..]
        .find("\n/-- ")
        .or_else(|| tail[1..].find("\ndef "))
        .map(|offset| offset + 1)
        .unwrap_or(tail.len());
    &tail[..end]
}

/// Scan every backtick-quoted Lean name (`Foo.Bar.baz`) inside `text`.
pub(super) fn backtick_names(text: &str) -> Vec<&str> {
    let bytes = text.as_bytes();
    let mut names = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'`' {
            let start = i + 1;
            let mut end = start;
            while end < bytes.len()
                && (bytes[end].is_ascii_alphanumeric() || matches!(bytes[end], b'.' | b'_'))
            {
                end += 1;
            }
            if end > start {
                names.push(&text[start..end]);
            }
            i = end;
        } else {
            i += 1;
        }
    }
    names
}

/// Return `true` iff `expr` contains `ident` as a whole Lean identifier
/// token (delimited by non-identifier characters, not a mere substring).
pub(super) fn contains_lean_ident_token(expr: &str, ident: &str) -> bool {
    expr.split(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '_' | '.')))
        .any(|tok| tok == ident)
}

/// Parse every core `requireClaimProof` call preceding the canary loop in
/// `body`, returning `(claim, wp_param, proof, reqs)`.
pub(super) fn parse_core_require_claim_proofs(
    body: &str,
) -> Vec<(String, String, String, Vec<String>)> {
    let core_end = body.find("let posClaim").expect("canary section marker `let posClaim`");
    let core = &body[..core_end];
    let mut results = Vec::new();
    let mut idx = 0;
    while let Some(rel) = core[idx..].find("requireClaimProof ") {
        let start = idx + rel;
        let tail = &core[start..];
        let next_stmt =
            tail[1..].find("requireClaimProof ").map(|off| off + 1).unwrap_or(tail.len());
        let call = &tail[..next_stmt];
        let open_b = call.find('[').unwrap_or_else(|| panic!("missing reqConsts `[` in {call}"));
        let close_b = call.find(']').unwrap_or_else(|| panic!("missing reqConsts `]` in {call}"));
        let header = &call[..open_b];
        let header_names = backtick_names(header);
        assert_eq!(
            header_names.len(),
            3,
            "expected (claim, wp_param, proof) before reqConsts: {call}"
        );
        let claim = header_names[0]
            .strip_prefix("Trusted.MirSemantics.")
            .unwrap_or_else(|| panic!("unexpected core claim: {}", header_names[0]))
            .to_string();
        let wp_param = header_names[1]
            .strip_prefix("Anneal.MirWp.")
            .unwrap_or_else(|| panic!("unexpected core param: {}", header_names[1]))
            .to_string();
        let proof = header_names[2]
            .strip_prefix("Anneal.MirWp.")
            .unwrap_or_else(|| panic!("unexpected core proof: {}", header_names[2]))
            .to_string();
        let reqs = backtick_names(&call[open_b + 1..close_b])
            .into_iter()
            .map(|name| name.strip_prefix("Trusted.MirSemantics.").unwrap_or(name).to_string())
            .collect();
        results.push((claim, wp_param, proof, reqs));
        idx = start + next_stmt;
    }
    results
}

#[test]
fn extract_verify_mir_wp_body_stops_at_doc_def_or_eof() {
    let doc_first = "hdr\ndef verifyMirWpCoreTheorems := 1\n/-- next\ndef other := 2";
    assert_eq!(extract_verify_mir_wp_body(doc_first), "def verifyMirWpCoreTheorems := 1");
    let def_next = "hdr\ndef verifyMirWpCoreTheorems := 1\ndef other := 2";
    assert_eq!(extract_verify_mir_wp_body(def_next), "def verifyMirWpCoreTheorems := 1");
    let eof_only = "hdr\ndef verifyMirWpCoreTheorems := 1\n  body";
    assert_eq!(extract_verify_mir_wp_body(eof_only), "def verifyMirWpCoreTheorems := 1\n  body");
}

#[test]
#[should_panic(expected = "verifyMirWpCoreTheorems must exist")]
fn extract_verify_mir_wp_body_panics_when_missing() {
    let _ = extract_verify_mir_wp_body("def unrelated := 1");
}

#[test]
fn backtick_names_and_ident_token_boundaries() {
    assert_eq!(
        backtick_names("`Foo.bar_1` `` `!bad` ` ` `Baz_2.qux`"),
        vec!["Foo.bar_1", "Baz_2.qux"]
    );

    assert!(contains_lean_ident_token("(Foo.bar_1 + x)", "Foo.bar_1"));
    assert!(!contains_lean_ident_token("xFoo.bar_1", "Foo.bar_1"));
    assert!(!contains_lean_ident_token("Foo.bar_1y", "Foo.bar_1"));
    assert!(!contains_lean_ident_token("x_Foo.bar_1", "Foo.bar_1"));
    assert!(!contains_lean_ident_token("Foo.bar_1_y", "Foo.bar_1"));
    assert!(!contains_lean_ident_token("A.Foo.bar_1", "Foo.bar_1"));
    assert!(!contains_lean_ident_token("Foo.bar_1.B", "Foo.bar_1"));
    assert!(contains_lean_ident_token("A + B_1", "B_1"));
    assert!(!contains_lean_ident_token("A + B_1_c", "B_1"));
}

#[test]
fn parse_core_require_claim_proofs_strips_prefixes_and_stops_at_pos_claim() {
    let body = "\
        requireClaimProof `Trusted.MirSemantics.c1` `Anneal.MirWp.p1` `Anneal.MirWp.pr1` [`Trusted.MirSemantics.r1`, `Other.r2`]\n\
        requireClaimProof `Trusted.MirSemantics.c2` `Anneal.MirWp.p2` `Anneal.MirWp.pr2` []\n\
        let posClaim := 0\n\
        requireClaimProof `Trusted.MirSemantics.ignored` `Anneal.MirWp.p3` `Anneal.MirWp.pr3` [`r3`]\n";
    assert_eq!(
        parse_core_require_claim_proofs(body),
        vec![
            (
                "c1".to_string(),
                "p1".to_string(),
                "pr1".to_string(),
                vec!["r1".to_string(), "Other.r2".to_string()],
            ),
            ("c2".to_string(), "p2".to_string(), "pr2".to_string(), vec![]),
        ]
    );
}

#[test]
#[should_panic(expected = "unexpected core claim")]
fn parse_core_require_claim_proofs_panics_on_unexpected_claim_prefix() {
    let bad =
        "requireClaimProof `Wrong.c` `Anneal.MirWp.p` `Anneal.MirWp.pr` []\nlet posClaim := 0";
    let _ = parse_core_require_claim_proofs(bad);
}

#[test]
#[should_panic(expected = "unexpected core param")]
fn parse_core_require_claim_proofs_panics_on_unexpected_param_prefix() {
    let bad = "requireClaimProof `Trusted.MirSemantics.c` `Wrong.p` `Anneal.MirWp.pr` []\nlet posClaim := 0";
    let _ = parse_core_require_claim_proofs(bad);
}

#[test]
#[should_panic(expected = "unexpected core proof")]
fn parse_core_require_claim_proofs_panics_on_unexpected_proof_prefix() {
    let bad = "requireClaimProof `Trusted.MirSemantics.c` `Anneal.MirWp.p` `Wrong.pr` []\nlet posClaim := 0";
    let _ = parse_core_require_claim_proofs(bad);
}
