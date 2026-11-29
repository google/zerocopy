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
