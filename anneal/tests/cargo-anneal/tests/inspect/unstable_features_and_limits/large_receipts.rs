// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Large (`>64 MiB` and `>128 MiB`) receipt bounds and retained-artifact
//! checks.

use super::*;

pub(super) fn assert_large_receipt_limits(root: &Path, clean_p: &str, clean_bytes: &[u8]) {
    // Build a valid receipt strictly larger than the 64 MiB default via leading
    // JSON whitespace.
    let over_64_mib_len = 64 * 1024 * 1024 + 64;
    let pad_len = over_64_mib_len - clean_bytes.len();
    let large_path = root.join("large_clean.json");
    {
        use std::io::Write;
        let mut f = fs::File::create(&large_path).unwrap();
        let chunk = [b' '; 65536];
        let mut remaining = pad_len;
        while remaining > 0 {
            let n = remaining.min(chunk.len());
            f.write_all(&chunk[..n]).unwrap();
            remaining -= n;
        }
        f.write_all(clean_bytes).unwrap();
    }
    let large_p = large_path.to_str().unwrap();

    // Stock default (64 MiB) rejects the >64 MiB receipt with exit 2 and hints
    // `--max-receipt-bytes`.
    let rejected = run_inspect(&[large_p, "--unknown-fields", "deny"], None);
    assert_eq!(rejected.status.code(), Some(2), "{rejected:?}");
    let err = String::from_utf8_lossy(&rejected.stderr);
    assert!(err.contains("exceeds") && err.contains("--max-receipt-bytes"), "{err}");

    // Raising `--max-receipt-bytes` accepts the >64 MiB receipt from file,
    // `--diff`, and stdin (`-`) with `--unknown-fields deny`.
    let raised = run_inspect(
        &[large_p, "--max-receipt-bytes", "134217728", "--unknown-fields", "deny"],
        None,
    );
    assert_eq!(raised.status.code(), Some(0), "{raised:?}");

    let diff = run_inspect(
        &[
            "--diff",
            large_p,
            clean_p,
            "--max-receipt-bytes",
            "134217728",
            "--unknown-fields",
            "deny",
        ],
        None,
    );
    assert_eq!(diff.status.code(), Some(0), "{diff:?}");

    let mut large_stdin = vec![b' '; over_64_mib_len];
    large_stdin[pad_len..].copy_from_slice(clean_bytes);
    let stdin_ok = run_inspect(
        &["-", "--max-receipt-bytes", "134217728", "--unknown-fields", "deny"],
        Some(&large_stdin),
    );
    assert_eq!(stdin_ok.status.code(), Some(0), "{stdin_ok:?}");

    // Also verify `--verify-artifacts --require-exact-artifacts` scales above
    // the 128 MiB retained-artifact ceiling when `--max-receipt-bytes` exceeds
    // 128 MiB (using a >128 MiB padded valid failure receipt).
    let fail_json = serde_json::to_vec(&json!({
        "schema_version": 3,
        "status": "proof_failed",
        "taint_reasons": [],
        "phase": "audit",
        "detail": "boom",
    }))
    .unwrap();
    let over_128_mib_len = 128 * 1024 * 1024 + 64;
    let fail_pad = over_128_mib_len - fail_json.len();
    let fail_dir = root.join("fail_artifacts");
    fs::create_dir_all(&fail_dir).unwrap();
    let fail_receipt = root.join("large_fail.json");
    let fail_retained = fail_dir.join("result.json");
    for target in [&fail_receipt, &fail_retained] {
        use std::io::Write;
        let mut f = fs::File::create(target).unwrap();
        let chunk = [b' '; 65536];
        let mut remaining = fail_pad;
        while remaining > 0 {
            let n = remaining.min(chunk.len());
            f.write_all(&chunk[..n]).unwrap();
            remaining -= n;
        }
        f.write_all(&fail_json).unwrap();
    }
    let fail_artifacts_passive_ok = run_inspect(
        &[
            fail_receipt.to_str().unwrap(),
            "--passive",
            "--unknown-fields",
            "deny",
            "--verify-artifacts",
            fail_dir.to_str().unwrap(),
            "--max-receipt-bytes",
            "268435456",
        ],
        None,
    );
    assert_eq!(fail_artifacts_passive_ok.status.code(), Some(0), "{fail_artifacts_passive_ok:?}");

    let fail_artifacts_exact = run_inspect(
        &[
            fail_receipt.to_str().unwrap(),
            "--unknown-fields",
            "deny",
            "--verify-artifacts",
            fail_dir.to_str().unwrap(),
            "--require-exact-artifacts",
            "--max-receipt-bytes",
            "268435456",
        ],
        None,
    );
    // Exits `1` due to `proof_failed`, with clean retained-artifact check
    // (no SHA mismatch or 128 MiB artifact cap failure).
    assert_eq!(fail_artifacts_exact.status.code(), Some(1), "{fail_artifacts_exact:?}");
    let exact_stdout = String::from_utf8_lossy(&fail_artifacts_exact.stdout);
    assert!(
        !exact_stdout.contains("exceeds") && !exact_stdout.contains("mismatch"),
        "{exact_stdout}"
    );
}

#[test]
fn max_receipt_bytes_exact_boundaries_diff_stdin_and_ceiling() {
    let tmp = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(&tmp.path().join("art"));
    let exact_bytes = serde_json::to_vec(&clean).unwrap();
    let exact_s = exact_bytes.len().to_string();
    let (exact_p, over_p) = (tmp.path().join("exact.json"), tmp.path().join("over.json"));
    let mut over_bytes = vec![b' '];
    over_bytes.extend_from_slice(&exact_bytes);
    fs::write(&exact_p, &exact_bytes).unwrap();
    fs::write(&over_p, &over_bytes).unwrap();
    let (ep, op) = (exact_p.to_str().unwrap(), over_p.to_str().unwrap());

    for (args, stdin) in [
        (&[ep, "--max-receipt-bytes", &exact_s, "--unknown-fields", "deny"][..], None),
        (&["--diff", ep, ep, "--max-receipt-bytes", &exact_s, "--unknown-fields", "deny"], None),
        (
            &["-", "--max-receipt-bytes", &exact_s, "--unknown-fields", "deny"],
            Some(&exact_bytes[..]),
        ),
    ] {
        let o = run_inspect(args, stdin);
        assert_eq!(o.status.code(), Some(0), "{args:?}");
    }

    let rej = |a: &[&str], s, p1: &str, p2: &str| {
        let o = run_inspect(a, s);
        let e = String::from_utf8_lossy(&o.stderr);
        assert!(
            o.status.code() == Some(2) && o.stdout.is_empty() && e.contains(p1) && e.contains(p2)
        );
    };
    let hint = "pass `--max-receipt-bytes` up to 1073741824";
    rej(&[op, "--max-receipt-bytes", &exact_s], None, "regular file exceeds", hint);
    rej(&["--diff", op, ep, "--max-receipt-bytes", &exact_s], None, "regular file exceeds", hint);
    rej(&["--diff", ep, op, "--max-receipt-bytes", &exact_s], None, "regular file exceeds", hint);
    rej(
        &["-", "--max-receipt-bytes", &exact_s],
        Some(&over_bytes[..]),
        "stdin receipt exceeds",
        hint,
    );

    let ceil_p = tmp.path().join("ceil.json");
    fs::File::create(&ceil_p).unwrap().set_len((1u64 << 30) + 1).unwrap();
    let co = run_inspect(&[ceil_p.to_str().unwrap(), "--max-receipt-bytes", "1073741824"], None);
    let cerr = String::from_utf8_lossy(&co.stderr);
    assert!(
        co.status.code() == Some(2)
            && cerr.contains("1073741824-byte limit")
            && !cerr.contains(hint)
    );
}

#[test]
fn max_receipt_bytes_validation_strict_json_and_retained_result_bounds() {
    let tmp = tempfile::tempdir().unwrap();
    let art = tmp.path().join("art");
    let (mut clean, ..) = sample_receipt_bundle(&art);
    clean.as_object_mut().unwrap().remove("artifacts");
    let clean_p = tmp.path().join("c.json");
    fs::write(&clean_p, serde_json::to_vec(&clean).unwrap()).unwrap();
    let cp = clean_p.to_str().unwrap();

    for (val, pat) in [
        ("0", "must be at least 1"),
        ("1073741825", "exceeds hard ceiling"),
        ("abc", "expected a positive integer"),
    ] {
        let o = run_inspect(&[cp, "--max-receipt-bytes", val], None);
        assert!(
            o.status.code() == Some(2) && String::from_utf8_lossy(&o.stderr).contains(pat),
            "{val}"
        );
    }

    let bad_p = tmp.path().join("bad.json");
    let bp = bad_p.to_str().unwrap();
    let deep = [b"[".repeat(65), b"0".to_vec(), b"]".repeat(65)].concat();
    for (raw, pat) in [
        (b"\xff\xfe" as &[u8], "not valid UTF-8"),
        (br#"{"a":1,"a":2}"#, "duplicate JSON object key"),
        (b"{} 1", "trailing tokens"),
        (&deep[..], "nesting depth exceeds 64"),
    ] {
        fs::write(&bad_p, raw).unwrap();
        let o = run_inspect(&[bp], None);
        assert!(o.status.code() == Some(2) && String::from_utf8_lossy(&o.stderr).contains(pat));
    }

    let ad = art.to_str().unwrap();
    let mut with_art = clean.clone();
    with_art["artifacts"] = json!(ad);
    let wp = tmp.path().join("with_art.json");
    fs::write(&wp, serde_json::to_vec(&with_art).unwrap()).unwrap();
    let va = [wp.to_str().unwrap(), "--verify-artifacts", ad, "--require-exact-artifacts"];

    fs::write(art.join("result.json"), serde_json::to_vec_pretty(&with_art).unwrap()).unwrap();
    let bad_ret = run_inspect(&va, None);
    assert!(
        bad_ret.status.code() == Some(1)
            && String::from_utf8_lossy(&bad_ret.stdout).contains("result.json` SHA-256 mismatch")
    );

    fs::write(art.join("result.json"), serde_json::to_vec(&clean).unwrap()).unwrap();
    assert_eq!(run_inspect(&va, None).status.code(), Some(0));

    fs::File::create(art.join("result.json")).unwrap().set_len((1u64 << 27) + 1).unwrap();
    let big_ret = run_inspect(&va, None);
    assert!(
        big_ret.status.code() == Some(1)
            && String::from_utf8_lossy(&big_ret.stdout).contains("exceeds 134217728-byte cap")
    );
}
