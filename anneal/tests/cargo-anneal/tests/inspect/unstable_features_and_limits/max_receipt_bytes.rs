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

#[test]
fn max_receipt_bytes_exact_file_stdin_and_cargo_route_boundaries() {
    let d = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(&d.path().join("art"));
    let bytes = serde_json::to_vec(&clean).unwrap();
    let n = bytes.len();
    let mut padded = bytes.clone();
    padded.push(b' ');
    let (ok_p, pad_p) = (d.path().join("ok.json"), d.path().join("pad.json"));
    fs::write(&ok_p, &bytes).unwrap();
    fs::write(&pad_p, &padded).unwrap();
    let (ok_s, pad_s, n_s, nm1_s) =
        (ok_p.to_str().unwrap(), pad_p.to_str().unwrap(), n.to_string(), (n - 1).to_string());

    for out in [
        run_inspect(&[ok_s, "--max-receipt-bytes", &n_s], None),
        run_cargo_subcommand_inspect(&[ok_s, "--max-receipt-bytes", &n_s]),
        run_inspect(&["-", "--max-receipt-bytes", &n_s], Some(&bytes)),
        run_inspect(&[ok_s, "--max-receipt-bytes", "1073741824"], None),
    ] {
        assert_eq!(out.status.code(), Some(0), "{out:?}");
    }

    for (args, stdin, needles) in [
        (
            &[ok_s, "--max-receipt-bytes", &nm1_s][..],
            None,
            [
                format!("{}-byte limit", n - 1),
                "exceeds".into(),
                ok_s.into(),
                "pass `--max-receipt-bytes`".into(),
            ],
        ),
        (
            &[pad_s, "--max-receipt-bytes", &n_s],
            None,
            [
                format!("{n}-byte limit"),
                "exceeds".into(),
                pad_s.into(),
                "pass `--max-receipt-bytes`".into(),
            ],
        ),
        (
            &["-", "--max-receipt-bytes", &n_s],
            Some(&padded[..]),
            [
                "stdin receipt exceeds".into(),
                format!("{n}-byte limit"),
                "pass `--max-receipt-bytes`".into(),
                "up to 1073741824".into(),
            ],
        ),
        (
            &[ok_s, "--max-receipt-bytes", "1"],
            None,
            ["1-byte limit".into(), "exceeds".into(), ok_s.into(), String::new()],
        ),
        (
            &[ok_s, "--max-receipt-bytes", "0"],
            None,
            ["at least 1".into(), "max-receipt-bytes".into(), String::new(), String::new()],
        ),
        (
            &[ok_s, "--max-receipt-bytes", "1073741825"],
            None,
            ["exceeds hard ceiling".into(), "1 GiB".into(), String::new(), String::new()],
        ),
        (
            &[ok_s, "--max-receipt-bytes", "abc"],
            None,
            [
                "expected a positive integer".into(),
                "max-receipt-bytes".into(),
                String::new(),
                String::new(),
            ],
        ),
    ] {
        let out = run_inspect(args, stdin);
        assert_eq!(out.status.code(), Some(2), "{args:?}: {out:?}");
        assert!(out.stdout.is_empty(), "{args:?} wrote stdout");
        let err = String::from_utf8_lossy(&out.stderr);
        for nd in needles.iter().filter(|s| !s.is_empty()) {
            assert!(err.contains(nd.as_str()), "{args:?} missing {nd:?} in: {err}");
        }
        assert!(!err.contains("invalid strict receipt JSON"), "{args:?}: {err}");
    }
}

#[test]
fn max_receipt_bytes_diff_enforces_both_sides_independently() {
    let d = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(&d.path().join("art"));
    let bytes = serde_json::to_vec(&clean).unwrap();
    let n_s = bytes.len().to_string();
    let mut padded = bytes.clone();
    padded.push(b' ');
    let (ok_p, pad_p, out_p) =
        (d.path().join("ok.json"), d.path().join("pad.json"), d.path().join("diff-out.txt"));
    fs::write(&ok_p, &bytes).unwrap();
    fs::write(&pad_p, &padded).unwrap();
    let (ok_s, pad_s, out_s) =
        (ok_p.to_str().unwrap(), pad_p.to_str().unwrap(), out_p.to_str().unwrap());

    for (args, stdin) in
        [([ok_s, ok_s], None), (["-", ok_s], Some(&bytes[..])), ([ok_s, "-"], Some(&bytes[..]))]
    {
        let out = run_inspect(&["--diff", args[0], args[1], "--max-receipt-bytes", &n_s], stdin);
        assert_eq!(out.status.code(), Some(0), "{args:?}: {out:?}");
    }

    for (args, stdin, side) in [
        ([pad_s, ok_s], None, pad_s),
        ([ok_s, pad_s], None, pad_s),
        (["-", ok_s], Some(&padded[..]), "stdin receipt exceeds"),
        ([ok_s, "-"], Some(&padded[..]), "stdin receipt exceeds"),
    ] {
        let out = run_inspect(
            &["--diff", args[0], args[1], "--max-receipt-bytes", &n_s, "--output", out_s],
            stdin,
        );
        assert_eq!(out.status.code(), Some(2), "{args:?}: {out:?}");
        assert!(out.stdout.is_empty(), "{args:?} wrote stdout");
        assert!(!out_p.exists(), "{args:?} wrote --output");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.contains("exceeds")
                && err.contains(side)
                && err.contains("pass `--max-receipt-bytes`"),
            "{args:?}: {err}"
        );
    }

    let both_stdin = run_inspect(&["--diff", "-", "-", "--max-receipt-bytes", &n_s], None);
    assert_eq!(both_stdin.status.code(), Some(2), "{both_stdin:?}");
    assert!(both_stdin.stdout.is_empty(), "both_stdin wrote stdout");
    assert!(String::from_utf8_lossy(&both_stdin.stderr).contains("cannot read both"));
}

#[test]
fn max_receipt_bytes_fails_before_parse_across_formats_and_modes() {
    let d = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(&d.path().join("art"));
    let bytes = serde_json::to_vec(&clean).unwrap();
    let n_s = bytes.len().to_string();
    let mut bad = b"{bad".to_vec();
    bad.resize(bytes.len() + 1, b' ');
    let (ok_p, bad_p, out_p) =
        (d.path().join("ok.json"), d.path().join("bad.json"), d.path().join("out.txt"));
    fs::write(&ok_p, &bytes).unwrap();
    fs::write(&bad_p, &bad).unwrap();
    let (ok_s, bad_s, out_s) =
        (ok_p.to_str().unwrap(), bad_p.to_str().unwrap(), out_p.to_str().unwrap());

    for extra in [
        &["--format", "json"][..],
        &["--format", "ledger"],
        &["--passive"],
        &["--unknown-fields", "deny"],
    ] {
        let ok_out = run_inspect(
            &[ok_s, "--max-receipt-bytes", &n_s]
                .iter()
                .copied()
                .chain(extra.iter().copied())
                .collect::<Vec<_>>(),
            None,
        );
        assert_eq!(ok_out.status.code(), Some(0), "{extra:?}: {ok_out:?}");
        if extra == ["--format", "json"] {
            assert!(serde_json::from_slice::<serde_json::Value>(&ok_out.stdout).is_ok());
        } else if extra == ["--format", "ledger"] {
            assert!(!ok_out.stdout.is_empty());
            assert!(serde_json::from_slice::<serde_json::Value>(&ok_out.stdout).is_err());
        }

        let fail_args: Vec<&str> = [bad_s, "--max-receipt-bytes", &n_s, "--output", out_s]
            .into_iter()
            .chain(extra.iter().copied())
            .collect();
        let fail_out = run_inspect(&fail_args, None);
        assert_eq!(fail_out.status.code(), Some(2), "{extra:?}: {fail_out:?}");
        assert!(fail_out.stdout.is_empty(), "{extra:?} wrote stdout");
        assert!(!out_p.exists(), "{extra:?} wrote --output");
        let err = String::from_utf8_lossy(&fail_out.stderr);
        assert!(
            err.contains("exceeds")
                && err.contains(bad_s)
                && !err.contains("invalid strict receipt JSON"),
            "{extra:?}: {err}"
        );
    }
}
