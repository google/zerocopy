// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! CLI errors, strict JSON intake, unknown fields, sanitization, and ledgers.

use super::super::*;

pub(super) fn cli_help_argument_conflicts_and_strict_json_errors() {
    let help = run_inspect(&["--help"], None);
    assert!(help.status.success(), "{help:?}");
    let cargo_help = run_cargo_subcommand_inspect(&["--help"]);
    assert!(cargo_help.status.success(), "{cargo_help:?}");
    assert_eq!(help.stdout, cargo_help.stdout);

    let tmp = tempfile::tempdir().unwrap();
    let r_path = tmp.path().join("r.json");
    let (valid, ..) = sample_receipt_bundle(&tmp.path().join("art"));
    fs::write(&r_path, serde_json::to_vec(&valid).unwrap()).unwrap();

    // Parse-time argument conflicts exit 2.
    for bad_args in [
        vec!["--diff", "-", "-"],
        vec!["--diff", r_path.to_str().unwrap(), r_path.to_str().unwrap(), "--check"],
        vec![r_path.to_str().unwrap(), "--require-exact-artifacts"],
    ] {
        let out = run_inspect(&bad_args, None);
        assert_eq!(out.status.code(), Some(2), "{bad_args:?}: {out:?}");
    }

    // Duplicate keys (even nested) must fail cleanly with exit 2.
    let dup_path = tmp.path().join("dup.json");
    fs::write(&dup_path, br#"{"schema_version":3,"schema_version":3,"status":"crate_verified"}"#)
        .unwrap();
    let dup_out = run_inspect(&[dup_path.to_str().unwrap()], None);
    assert_eq!(dup_out.status.code(), Some(2), "{dup_out:?}");
    assert!(String::from_utf8_lossy(&dup_out.stderr).contains("duplicate"));

    // Symlink receipt must fail closed via O_NOFOLLOW with exit 2.
    let sym_receipt = tmp.path().join("sym.json");
    symlink(&r_path, &sym_receipt).unwrap();
    let sym_out = run_inspect(&[sym_receipt.to_str().unwrap()], None);
    assert_eq!(sym_out.status.code(), Some(2), "{sym_out:?}");
}

pub(super) fn strict_gates_extensions_sanitization_and_ledger(tmp: &Path) {
    let art_dir = tmp.join("artifacts");
    let (mut clean, ..) = sample_receipt_bundle(&art_dir);
    let clean_bytes = serde_json::to_vec(&clean).unwrap();
    let clean_path = tmp.join("clean.json");
    fs::write(&clean_path, &clean_bytes).unwrap();

    // Clean verified crate passes all strict gates, stdin, and JSON rendering.
    let ok = run_inspect(
        &[
            "-",
            "--check",
            "--require-untainted",
            "--require-crate-scope",
            "--require-containment",
            "--require-kernel-replay",
            "1",
            "--allowed-axioms",
            "propext,Classical.choice,Quot.sound",
            "--unknown-fields",
            "deny",
            "--format",
            "json",
        ],
        Some(&clean_bytes),
    );
    assert_eq!(ok.status.code(), Some(0), "stderr={}", String::from_utf8_lossy(&ok.stderr));
    let parsed_out: Value = serde_json::from_slice(&ok.stdout).unwrap();
    assert_eq!(parsed_out["profile"]["scope"]["kind"], "whole_crate");
    assert_eq!(parsed_out["invariant_violations"].as_array().unwrap().len(), 0);

    // Unknown fields: default `warn` renders UNVERIFIED EXTENSIONS, warns on
    // stderr, and fails validator mode (`exit 1`) while passing under
    // `--passive` (`exit 0`); `deny` exits `2`.
    clean["future_ext_field"] = json!({"k": 1});
    clean["unknown_test_field"] = json!(["fake"]);
    clean["census"][0]["extra_census"] = json!(true);
    let ext_path = tmp.join("ext.json");
    fs::write(&ext_path, serde_json::to_vec(&clean).unwrap()).unwrap();
    let warn_out = run_inspect(&[ext_path.to_str().unwrap(), "--unknown-fields", "warn"], None);
    assert_eq!(warn_out.status.code(), Some(1), "{}", String::from_utf8_lossy(&warn_out.stdout));
    let warn_stdout = String::from_utf8_lossy(&warn_out.stdout);
    assert!(warn_stdout.contains("UNVERIFIED EXTENSIONS"), "{warn_stdout}");
    let warn_err = String::from_utf8_lossy(&warn_out.stderr);
    assert!(warn_err.contains("/future_ext_field"), "{warn_err}");
    assert!(warn_err.contains("/unknown_test_field"), "{warn_err}");
    assert!(warn_err.contains("/census/0/extra_census"), "{warn_err}");
    let passive_warn_out =
        run_inspect(&[ext_path.to_str().unwrap(), "--unknown-fields", "warn", "--passive"], None);
    assert_eq!(passive_warn_out.status.code(), Some(0));
    let deny_out = run_inspect(&[ext_path.to_str().unwrap(), "--unknown-fields", "deny"], None);
    assert_eq!(deny_out.status.code(), Some(2));

    // Nonzero `checkedAlternateProofs` (kernel-checked alternate proof bodies
    // of realized theorems) is accepted and diffs as Tier C (not a regression).
    let (mut nonzero_alt, ..) = sample_receipt_bundle(&tmp.join("art_alt"));
    nonzero_alt["audit"]["checkedAlternateProofs"] = json!(2);
    let nonzero_alt_path = tmp.join("nonzero_alt.json");
    fs::write(&nonzero_alt_path, serde_json::to_vec(&nonzero_alt).unwrap()).unwrap();
    let alt_out = run_inspect(&[nonzero_alt_path.to_str().unwrap()], None);
    assert_eq!(alt_out.status.code(), Some(0), "{}", String::from_utf8_lossy(&alt_out.stdout));
    let alt_diff = run_inspect(
        &[
            "--diff",
            clean_path.to_str().unwrap(),
            nonzero_alt_path.to_str().unwrap(),
            "--no-regressions",
            "--format",
            "json",
        ],
        None,
    );
    assert_eq!(alt_diff.status.code(), Some(0), "{}", String::from_utf8_lossy(&alt_diff.stdout));
    let alt_diff_json: Value = serde_json::from_slice(&alt_diff.stdout).unwrap();
    assert!(
        alt_diff_json["changes"]
            .as_array()
            .unwrap()
            .iter()
            .any(|c| { c["field"] == "audit.checkedAlternateProofs" && c["tier"] == "tier_c" }),
        "{alt_diff_json}"
    );

    // Adversarial terminal/Bidi/Tag/GFM injection must be sanitized cleanly.
    let (mut evil, ..) = sample_receipt_bundle(&tmp.join("art_evil"));
    evil["audit"]["theorem"] = json!("bad\x1b[31m|`<x>\u{202E}\u{E0001}\u{0085}\r\n## FakeHeading");
    let evil_path = tmp.join("evil.json");
    fs::write(&evil_path, serde_json::to_vec(&evil).unwrap()).unwrap();
    for fmt in ["human", "ledger", "markdown"] {
        let out = run_inspect(&[evil_path.to_str().unwrap(), "--format", fmt, "--passive"], None);
        assert_eq!(out.status.code(), Some(0), "fmt={fmt}");
        let s = String::from_utf8(out.stdout).unwrap();
        assert!(!s.contains('\x1b'), "raw ESC in {fmt}");
        assert!(!s.contains('\r'), "raw CR in {fmt}");
        assert!(!s.contains('\u{202E}'), "raw RLO in {fmt}");
        assert!(!s.contains('\u{E0001}'), "raw TAG in {fmt}");
        assert!(!s.contains('\u{0085}'), "raw NEL in {fmt}");
        assert!(s.lines().all(|l| !l.trim_start().starts_with("## FakeHeading")));
    }

    // --output atomic write & --compare-ledger round-trip.
    let ledger_path = tmp.join("golden.ledger");
    let gen_ledger = run_inspect(
        &[
            clean_path.to_str().unwrap(),
            "--format",
            "ledger",
            "--output",
            ledger_path.to_str().unwrap(),
        ],
        None,
    );
    assert_eq!(gen_ledger.status.code(), Some(0));
    let match_ledger = run_inspect(
        &[clean_path.to_str().unwrap(), "--compare-ledger", ledger_path.to_str().unwrap()],
        None,
    );
    assert_eq!(match_ledger.status.code(), Some(0));
    fs::write(&ledger_path, b"stale=true\n").unwrap();
    let mismatch_ledger = run_inspect(
        &[clean_path.to_str().unwrap(), "--compare-ledger", ledger_path.to_str().unwrap()],
        None,
    );
    assert_eq!(mismatch_ledger.status.code(), Some(1));
}

#[cfg(unix)]
#[test]
fn compare_ledger_diff_and_output_guards_fail_closed() {
    let tmp = tempfile::tempdir().unwrap();
    let t = tmp.path();
    let (clean, ..) = sample_receipt_bundle(&t.join("art_a"));
    let (mut alt, ..) = sample_receipt_bundle(&t.join("art_b"));
    alt["audit"]["checkedAlternateProofs"] = json!(2);
    let clean_b = serde_json::to_vec(&clean).unwrap();
    let s = |n: &str| t.join(n).to_str().unwrap().to_owned();
    let (cs, as_, d, sl, o, b) = (s("a.json"), s("b.json"), s("d.l"), s("s.l"), s("d.j"), s("b.j"));
    fs::write(&cs, &clean_b).unwrap();
    fs::write(&as_, serde_json::to_vec(&alt).unwrap()).unwrap();
    let chk = |a: &[&str], inp, c| {
        let out = run_inspect(a, inp);
        assert_eq!((out.status.code(), out.stdout.is_empty()), (Some(c), true), "{a:?}");
        out
    };
    chk(&[&cs, "--compare-ledger", &s("n.l")], None, 2);
    chk(&["--diff", &cs, &as_, "--format", "ledger", "--output", &d], None, 0);
    symlink(&d, &sl).unwrap();
    chk(&["--diff", &cs, &as_, "--compare-ledger", &sl], None, 2);
    chk(&["--diff", &cs, &as_, "--compare-ledger", &d, "--format=json", "--output", &o], None, 0);
    assert!(fs::read_to_string(&o).unwrap().contains("checkedAlternateProofs"));
    fs::write(&d, b"stale=1\n").unwrap();
    let diff_err = "rendered ledger differs from expected ledger at";
    for args in [
        vec!["--diff", &cs, &as_, "--compare-ledger", &d, "--output", &b],
        vec![&cs, "--passive", "--format", "json", "--compare-ledger", &d, "--output", &b],
    ] {
        let bad = chk(&args, None, 1);
        assert!(String::from_utf8_lossy(&bad.stderr).contains(diff_err) && !t.join("b.j").exists());
    }
    let (dir_out, keep, sym_out) = (s("d"), s("k"), s("s"));
    fs::create_dir(&dir_out).unwrap();
    fs::write(&keep, b"keep\n").unwrap();
    symlink(&keep, &sym_out).unwrap();
    let ref_err = "refusing symlink or non-regular output destination";
    for (dest, c) in [(s("no/o.json"), false), (dir_out, true), (sym_out, true)] {
        let out = chk(&["-", "--output", &dest], Some(&clean_b), 2);
        assert!(!c || String::from_utf8_lossy(&out.stderr).contains(ref_err));
    }
    assert_eq!(fs::read(&keep).unwrap(), b"keep\n");
    let out_dir = t.join("exports");
    fs::create_dir(&out_dir).unwrap();
    let (oj, om) = (s("exports/out.json"), s("exports/out.md"));
    fs::write(&oj, b"old\n").unwrap();
    let ex = [("json", &oj, "crate_verified"), ("markdown", &om, "## Anneal Receipt v3")];
    for (fmt, p, want) in ex {
        chk(&["-", "--format", fmt, "--output", p], Some(&clean_b), 0);
        assert!(fs::read_to_string(p).unwrap().contains(want));
    }
    assert_eq!(fs::read_dir(&out_dir).unwrap().count(), 2);
}

#[test]
fn markdown_escaping_unknown_fields_policies_and_json_depth_limit() {
    let tmp = tempfile::tempdir().unwrap();
    let (mut ok, ..) = sample_receipt_bundle(&tmp.path().join("art_ok"));
    ok["configuration"]["crate_name"] = json!(r"c\|`<x>");
    let ok_b = serde_json::to_vec(&ok).unwrap();
    let md_o = run_inspect(&["-", "--format=markdown", "--passive"], Some(&ok_b));
    let md_os = String::from_utf8(md_o.stdout).unwrap();
    assert!(md_os.contains("<code>c&#92;&#124;&#96;&lt;x&gt;</code>"));
    let fail = json!({"schema_version": 3, "status": "tool_failed", "phase": "cap|`", "detail": "bad|`<>", "taint_reasons": []});
    let fb = serde_json::to_vec(&fail).unwrap();
    let md_f = run_inspect(&["-", "--format=markdown", "--passive"], Some(&fb));
    let mds = String::from_utf8(md_f.stdout).unwrap();
    assert!(mds.contains(r"`` cap\|` ``") && mds.contains(r"| Detail | bad\|\`\<\> |"), "{mds}");
    ok["extra_k"] = json!(1);
    let ext_b = serde_json::to_vec(&ok).unwrap();
    let wj = run_inspect(&["-", "--unknown-fields=warn", "--format=json"], Some(&ext_b));
    let p: Value = serde_json::from_slice(&wj.stdout).unwrap();
    assert!(wj.status.code() == Some(1) && p["unrecognized_fields"] == json!(["/extra_k"]));
    assert!(!p["policy_violations"].as_array().unwrap().is_empty());
    assert!(String::from_utf8_lossy(&wj.stderr).contains("/extra_k"));
    let chk2 = |a: &[&str], b: Option<&[u8]>, sub: &str| {
        let o = run_inspect(a, b);
        assert_eq!((o.status.code(), o.stdout.is_empty()), (Some(2), true));
        assert!(String::from_utf8_lossy(&o.stderr).contains(sub));
    };
    chk2(&["-", "--unknown-fields=deny"], Some(&ext_b), "--unknown-fields=deny: /extra_k");
    chk2(&["-", "--unknown-fields=allow"], None, "invalid value 'allow'");
    let dp = format!("{}1{}", "{\"a\":".repeat(66), "}".repeat(66));
    chk2(&["-"], Some(dp.as_bytes()), "JSON nesting depth exceeds 64");
}
