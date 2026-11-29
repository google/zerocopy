// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Export-corruption helper and per-kernel ill-typed rejection checks.

use super::*;

/// Rewrite `proof_full.ndjson` so `theorem_name`'s value is its own type: the
/// export stays structurally valid (every referenced name and expression
/// exists, and the declaration's type and dependencies are unchanged), but
/// the theorem is ill-typed, so only a type-checking kernel can reject it.
fn ill_typed_theorem_export(ndjson: &str, theorem_name: &str) -> String {
    let mut names: std::collections::HashMap<u64, String> =
        std::collections::HashMap::from([(0, String::new())]);
    let mut lines: Vec<Value> =
        ndjson.lines().map(|l| serde_json::from_str(l).expect("ndjson line")).collect();
    for v in &lines {
        let Some(id) = v["in"].as_u64() else { continue };
        // Numeric components (`"num"`) only occur in names the target
        // theorem's own name does not use; any name under one stays unnamed.
        let (Some(s), Some(pre)) =
            (v.get("str"), v["str"]["pre"].as_u64().and_then(|p| names.get(&p)))
        else {
            continue;
        };
        let seg = s["str"].as_str().unwrap();
        let full = if pre.is_empty() { seg.to_owned() } else { format!("{pre}.{seg}") };
        names.insert(id, full);
    }
    let name_id =
        names.iter().find(|(_, n)| n.as_str() == theorem_name).map(|(id, _)| *id).unwrap();
    let mut rewritten = 0;
    for v in &mut lines {
        if let Some(thm) = v.get_mut("thm").filter(|t| t["name"].as_u64() == Some(name_id)) {
            assert_ne!(thm["value"], thm["type"]);
            thm["value"] = thm["type"].clone();
            rewritten += 1;
        }
    }
    assert_eq!(rewritten, 1, "{theorem_name} theorem record");
    lines.iter().map(|v| format!("{v}\n")).collect()
}

pub(super) fn run_ndjson_kernels_reject_ill_typed_proof_export() {
    let Some(lean) = require_or_skip_v435_lean("ndjson_kernels_reject_ill_typed_proof_export")
    else {
        return;
    };
    let tmp = TempDir::new().unwrap();
    let req = build_scalar_target_request(tmp.path(), SCALAR_SPEC, SCALAR_PROOF, false);
    let mut checker = new_v435_checker(&lean);
    checker.set_paranoid_quorum(true);
    checker.run_target(&req).expect("scalar NDJSON comparator must pass");
    let exported = fs::read_to_string(checker.stage().join("ndjson/proof_full.ndjson")).unwrap();

    let kernels = ["nanoda_bin", "con-ron", "con-leche", "lean4lean"];
    let good = tmp.path().join("good.ndjson");
    fs::write(&good, &exported).unwrap();
    let verdicts = checker.run_ndjson_kernels(&good).unwrap();
    assert_eq!(verdicts.iter().map(|(k, _)| *k).collect::<Vec<_>>(), kernels);
    for (kernel, verdict) in &verdicts {
        assert!(verdict.is_ok(), "{kernel} must accept the well-typed export: {verdict:?}");
    }

    let bad = tmp.path().join("bad.ndjson");
    fs::write(&bad, ill_typed_theorem_export(&exported, "Proof.verify")).unwrap();
    let verdicts = checker.run_ndjson_kernels(&bad).unwrap();
    assert_eq!(verdicts.iter().map(|(k, _)| *k).collect::<Vec<_>>(), kernels);
    // `nanoda_bin`, `con-ron`, and `con-leche` report the failed definitional
    // equality check; `lean4lean` currently fails while reporting the error,
    // which the kernel runner's panic-marker check turns into a rejection.
    for (kernel, verdict) in verdicts {
        let err = verdict.expect_err(kernel);
        eprintln!("{kernel} rejected the ill-typed export: {err}");
        let reason = match kernel {
            "nanoda_bin" => "def_eq",
            "con-ron" | "con-leche" => "type mismatch in theorem",
            _ => continue,
        };
        assert_eq!(err.code, 1, "{kernel}: {err}");
        assert!(err.message.contains(reason), "{kernel}: {err}");
    }
}
