// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `--max-receipt-bytes` toggle validation and size-limit enforcement.

use super::*;

#[test]
fn max_receipt_bytes_toggle_enforces_default_accepts_large_receipts_and_rejects_invalid() {
    let tmp = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(&tmp.path().join("artifacts"));
    let clean_bytes = serde_json::to_vec(&clean).unwrap();
    let clean_path = tmp.path().join("clean.json");
    fs::write(&clean_path, &clean_bytes).unwrap();
    let clean_p = clean_path.to_str().unwrap();

    // Help mentions `--max-receipt-bytes`, and out-of-range values fail usage.
    let help = run_inspect(&["--help"], None);
    assert_eq!(help.status.code(), Some(0));
    assert!(
        String::from_utf8_lossy(&help.stdout).contains("--max-receipt-bytes"),
        "{}",
        String::from_utf8_lossy(&help.stdout)
    );
    for bad in ["0", "1073741825", "-1", "abc"] {
        let flag = format!("--max-receipt-bytes={bad}");
        let out = run_inspect(&[clean_p, &flag], None);
        assert_eq!(out.status.code(), Some(2), "bad={bad}: {out:?}");
        assert!(out.stdout.is_empty(), "bad={bad} wrote stdout");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains("max-receipt-bytes"), "bad={bad}: {stderr}");
    }

    // Explicit lower cap rejects a normal clean receipt, while a compact
    // stdout receipt (`<= --max-receipt-bytes`) whose pretty/padded retained
    // `result.json` or `capture/capture_shards.json` exceeds
    // `--max-receipt-bytes` (within the 128 MiB artifact ceiling) still passes
    // `--verify-artifacts --require-exact-artifacts`.
    let too_small = run_inspect(&[clean_p, "--max-receipt-bytes", "64"], None);
    assert_eq!(too_small.status.code(), Some(2), "{too_small:?}");
    assert!(
        String::from_utf8_lossy(&too_small.stderr).contains("exceeds"),
        "{}",
        String::from_utf8_lossy(&too_small.stderr)
    );

    sharded_parity::assert_sharded_artifact_parity(tmp.path(), &clean);
    large_receipts::assert_large_receipt_limits(tmp.path(), clean_p, &clean_bytes);
}
