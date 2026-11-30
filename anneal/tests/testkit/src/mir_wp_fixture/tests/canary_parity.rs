// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Synthetic canary parity assertions against `TrustedBoundary.lean`.

use super::parse::{backtick_names, contains_lean_ident_token};
use crate::mir_wp_fixture::SYNTHETIC_CANARIES;

pub(super) fn verify_canary_list_parity(body: &str) {
    // 1. Parse the canary `(claim, proof, reqConsts)` list inside
    //    `for (claimName, proofName, reqConsts) in [ ... ] do`.
    let list_marker = "for (claimName, proofName, reqConsts) in [";
    let list_start =
        body.find(list_marker).expect("canary loop in verifyMirWpCoreTheorems") + list_marker.len();
    let list_end = body[list_start..].find("] do").expect("closing `] do` for canary loop");
    let canary_block = &body[list_start..list_start + list_end];

    let mut parsed_canaries: Vec<(String, String, Vec<String>)> = Vec::new();
    let mut idx = 0;
    while let Some(open_rel) = canary_block[idx..].find('(') {
        let start = idx + open_rel;
        let mut depth = 0usize;
        let mut end = None;
        for (off, ch) in canary_block[start..].char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 {
                        end = Some(start + off + 1);
                        break;
                    }
                }
                _ => {}
            }
        }
        let end = end.expect("balanced tuple in canary list");
        let tuple = &canary_block[start..end];
        let names = backtick_names(tuple);
        assert!(names.len() >= 2, "expected (claim, proof, reqConsts) tuple, got: {tuple}");
        let claim = names[0]
            .strip_prefix("Trusted.MirSemantics.")
            .unwrap_or_else(|| panic!("unexpected claim name: {}", names[0]))
            .to_string();
        let proof = names[1]
            .strip_prefix("Anneal.MirWp.")
            .unwrap_or_else(|| panic!("unexpected proof name: {}", names[1]))
            .to_string();

        // Collect required constants (expanding `posClaim`/`negClaim`/
        // `widthClaim` shorthands).
        let bracket_start =
            tuple.find('[').unwrap_or_else(|| panic!("missing reqConsts in {tuple}"));
        let bracket_end =
            tuple.rfind(']').unwrap_or_else(|| panic!("missing closing `]` in {tuple}"));
        let req_slice = &tuple[bracket_start + 1..bracket_end];
        let mut reqs = Vec::new();
        for token in req_slice.split(',') {
            let tok = token.trim();
            if tok.is_empty() {
                continue;
            }
            let mapped = match tok {
                "posClaim" => "PositiveCanaryClaim".to_string(),
                "negClaim" => "NegativeCanaryClaim".to_string(),
                "widthClaim" => "IntWidthBoundaryCanary".to_string(),
                other => {
                    let stripped = other
                        .strip_prefix('`')
                        .unwrap_or_else(|| panic!("unexpected reqConst token: {other}"));
                    stripped.strip_prefix("Trusted.MirSemantics.").unwrap_or(stripped).to_string()
                }
            };
            reqs.push(mapped);
        }
        parsed_canaries.push((claim, proof, reqs));
        idx = end;
    }

    // Exact 1:1 parity on canary count, order, claim names, proof names,
    // and whole-token required constant references in every synthetic body.
    assert_eq!(
        parsed_canaries.len(),
        SYNTHETIC_CANARIES.len(),
        "SYNTHETIC_CANARIES count drifted from TrustedBoundary.lean"
    );
    for ((tb_claim, tb_proof, tb_reqs), fixture_canary) in
        parsed_canaries.iter().zip(SYNTHETIC_CANARIES.iter())
    {
        assert_eq!(
            tb_claim.as_str(),
            fixture_canary.claim,
            "canary claim mismatch against TrustedBoundary.lean"
        );
        assert_eq!(tb_proof.as_str(), fixture_canary.proof, "canary proof mismatch for {tb_claim}");
        for req in tb_reqs {
            assert!(
                contains_lean_ident_token(fixture_canary.body, req),
                "synthetic body for {tb_claim} missing required constant \
                 token {req:?}: {}",
                fixture_canary.body
            );
        }
    }
}

#[cfg(test)]
mod unit_tests {
    use super::*;

    const LIST_HDR: &str = "for (claimName, proofName, reqConsts) in [\n";

    fn make_valid_body(with_nested_parens: bool) -> String {
        let mut out = String::from(LIST_HDR);
        for (idx, c) in SYNTHETIC_CANARIES.iter().enumerate() {
            let reqs = match c.body {
                "PositiveCanaryClaim" => "[posClaim , , ]".to_string(),
                "NegativeCanaryClaim" => "[ negClaim ]".to_string(),
                "IntWidthBoundaryCanary" => "[widthClaim]".to_string(),
                body => {
                    let mut toks = Vec::new();
                    for tok in body
                        .split(|ch: char| !(ch.is_ascii_alphanumeric() || matches!(ch, '_' | '.')))
                    {
                        if !tok.is_empty() && tok != "And" {
                            let fmt = if tok == "CrateTheorem" {
                                format!("`Trusted.MirSemantics.{tok}")
                            } else {
                                format!("`{tok}")
                            };
                            if !toks.contains(&fmt) {
                                toks.push(fmt);
                            }
                        }
                    }
                    format!("[{}]", toks.join(", "))
                }
            };
            let pad = if with_nested_parens && idx == 0 { "(nested) " } else { "" };
            out.push_str(&format!(
                "  ({pad}`Trusted.MirSemantics.{}, `Anneal.MirWp.{}, {reqs}),\n",
                c.claim, c.proof
            ));
        }
        out.push_str("] do\n");
        out
    }

    #[test]
    fn valid_synthetic_body_expands_shorthands_and_nested_parens() {
        verify_canary_list_parity(&make_valid_body(true));
    }

    #[test]
    #[should_panic(expected = "canary loop in verifyMirWpCoreTheorems")]
    fn rejects_missing_list_marker() {
        verify_canary_list_parity("no loop here");
    }

    #[test]
    #[should_panic(expected = "closing `] do` for canary loop")]
    fn rejects_missing_list_end() {
        verify_canary_list_parity(&format!("{LIST_HDR}()"));
    }

    #[test]
    #[should_panic(expected = "balanced tuple in canary list")]
    fn rejects_unbalanced_tuple_paren() {
        verify_canary_list_parity(&format!(
            "{LIST_HDR} ((`Trusted.MirSemantics.A`, `Anneal.MirWp.b`, []) ] do"
        ));
    }

    #[test]
    #[should_panic(expected = "expected (claim, proof, reqConsts) tuple")]
    fn rejects_tuple_arity_under_two() {
        verify_canary_list_parity(&format!("{LIST_HDR} (`Trusted.MirSemantics.A`, []) ] do"));
    }

    #[test]
    #[should_panic(expected = "unexpected claim name")]
    fn rejects_bad_claim_prefix() {
        verify_canary_list_parity(&format!(
            "{LIST_HDR} (`Wrong.Claim`, `Anneal.MirWp.b`, []) ] do"
        ));
    }

    #[test]
    #[should_panic(expected = "unexpected proof name")]
    fn rejects_bad_proof_prefix() {
        verify_canary_list_parity(&format!(
            "{LIST_HDR} (`Trusted.MirSemantics.A`, `Wrong.Proof`, []) ] do"
        ));
    }

    #[test]
    #[should_panic(expected = "missing reqConsts")]
    fn rejects_missing_req_open_bracket() {
        verify_canary_list_parity(&format!(
            "{LIST_HDR} (`Trusted.MirSemantics.A`, `Anneal.MirWp.b`) ] do"
        ));
    }

    #[test]
    #[should_panic(expected = "missing closing `]`")]
    fn rejects_missing_req_close_bracket() {
        verify_canary_list_parity(&format!(
            "{LIST_HDR} (`Trusted.MirSemantics.A`, `Anneal.MirWp.b`, [posClaim) ] do"
        ));
    }

    #[test]
    #[should_panic(expected = "unexpected reqConst token")]
    fn rejects_unbackticked_req_const() {
        verify_canary_list_parity(&format!(
            "{LIST_HDR} (`Trusted.MirSemantics.A`, `Anneal.MirWp.b`, [bareTok]) ] do"
        ));
    }

    #[test]
    #[should_panic(expected = "SYNTHETIC_CANARIES count drifted")]
    fn rejects_canary_count_mismatch() {
        let valid = make_valid_body(false);
        let mut lines: Vec<&str> = valid.lines().collect();
        lines.remove(1);
        verify_canary_list_parity(&lines.join("\n"));
    }

    #[test]
    #[should_panic(expected = "canary claim mismatch")]
    fn rejects_canary_claim_mismatch() {
        let body =
            make_valid_body(false).replacen("CanaryPositiveAddAnnealClaim", "WrongCanaryClaim", 1);
        verify_canary_list_parity(&body);
    }

    #[test]
    #[should_panic(expected = "canary proof mismatch")]
    fn rejects_canary_proof_mismatch() {
        let body =
            make_valid_body(false).replacen("canary_positive_add_anneal", "wrong_canary_proof", 1);
        verify_canary_list_parity(&body);
    }

    #[test]
    #[should_panic(expected = "missing required constant token")]
    fn rejects_substring_constant_false_positive() {
        let body = make_valid_body(false).replacen("[posClaim , , ]", "[`PositiveCanary]", 1);
        verify_canary_list_parity(&body);
    }
}
