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
