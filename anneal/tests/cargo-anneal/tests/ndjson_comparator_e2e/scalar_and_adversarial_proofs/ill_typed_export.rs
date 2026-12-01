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
    verify_additional_kernel_cases(&mut checker, tmp.path(), &exported, &good, &bad);
}

fn verify_additional_kernel_cases(
    checker: &mut Checker,
    tmp: &Path,
    exported: &str,
    good: &Path,
    bad: &Path,
) {
    checker.set_paranoid_quorum(false);
    assert!(!checker.paranoid_quorum());
    let g2 = checker.run_ndjson_kernels(good).unwrap();
    assert_eq!(g2.iter().map(|(k, _)| *k).collect::<Vec<_>>(), ["nanoda_bin", "con-ron"]);
    for (k, v) in g2 {
        assert!(v.is_ok(), "{k}: {v:?}");
    }
    let b2 = checker.run_ndjson_kernels(bad).unwrap();
    assert_eq!(b2.iter().map(|(k, _)| *k).collect::<Vec<_>>(), ["nanoda_bin", "con-ron"]);
    for (k, v) in b2 {
        assert_eq!(v.expect_err(k).code, 1, "{k}");
    }

    checker.set_paranoid_quorum(true);
    assert!(checker.paranoid_quorum());
    for (k, v) in checker.run_ndjson_kernels(bad).unwrap() {
        let e = v.expect_err(k);
        match k {
            "nanoda_bin" => {
                assert_eq!((e.code, e.phase.as_str()), (1, "ndjson-nanoda"), "{e}");
                assert!(
                    e.message.contains("def_eq") && e.message.contains("exit Some(101)"),
                    "{e}"
                );
            }
            "con-ron" | "con-leche" => {
                let ph = if k == "con-ron" { "ndjson-con-ron" } else { "ndjson-con-leche" };
                assert_eq!((e.code, e.phase.as_str()), (1, ph), "{e}");
                assert!(
                    e.message.contains("type mismatch in theorem")
                        && e.message.contains("(--verified)")
                        && e.message.contains("exit Some(1)"),
                    "{e}"
                );
            }
            "lean4lean" => {
                assert_eq!((e.code, e.phase.as_str()), (2, "ndjson-lean4lean"), "{e}");
                assert!(
                    e.message.contains("Lean runtime panic marker")
                        && e.message.contains("PANIC at "),
                    "{e}"
                );
            }
            other => panic!("unexpected kernel {other}"),
        }
    }

    let (wt_nd, bc_nd) = build_corrupt_exports(exported);
    for (name, body) in [
        ("wrong_type.ndjson", wt_nd),
        ("bad_const.ndjson", bc_nd),
        (
            "trunc.ndjson",
            format!("{}{{bad\n", exported.lines().take(2).collect::<Vec<_>>().join("\n") + "\n"),
        ),
    ] {
        let p = tmp.join(name);
        fs::write(&p, body).unwrap();
        let vs = checker.run_ndjson_kernels(&p).unwrap();
        assert_eq!(vs.len(), 4, "{name}");
        for (k, v) in vs {
            let e = v.unwrap_err();
            assert_ne!(e.code, 0, "{name}/{k}: {e}");
            assert!(!e.message.is_empty(), "{name}/{k}: {e}");
        }
    }

    let miss = checker.run_ndjson_kernels(&tmp.join("missing.ndjson")).unwrap_err();
    assert_eq!((miss.code, miss.phase.as_str()), (2, "ndjson-kernels"), "{miss}");
}

fn build_corrupt_exports(ndjson: &str) -> (String, String) {
    let lines: Vec<Value> = ndjson.lines().map(|l| serde_json::from_str(l).unwrap()).collect();
    let max_in = lines.iter().filter_map(|v| v["in"].as_u64()).max().unwrap();
    let max_ie = lines.iter().filter_map(|v| v["ie"].as_u64()).max().unwrap();
    let sort0 = lines
        .iter()
        .find_map(|v| {
            (v.get("sort").and_then(|s| s.as_u64()) == Some(0)).then(|| v["ie"].as_u64().unwrap())
        })
        .unwrap();
    let thm_idx = lines.iter().rposition(|v| v.get("thm").is_some()).unwrap();

    let mut wt = lines.clone();
    wt[thm_idx]["thm"]["type"] = json!(sort0);

    let mut bc = lines;
    bc.insert(thm_idx, json!({"ie": max_ie + 1, "const": {"name": max_in + 99, "us": []}}));
    bc[thm_idx + 1]["thm"]["value"] = json!(max_ie + 1);

    let ser = |ls: Vec<Value>| ls.into_iter().map(|v| format!("{v}\n")).collect::<String>();
    (ser(wt), ser(bc))
}
