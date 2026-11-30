// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Conflicting host policy flags exit 2 on stderr with empty stdout.

use super::*;

#[test]
fn host_policy_conflicts_exit_2_on_stderr_with_empty_stdout() {
    let project = tempfile::tempdir().unwrap();
    let base_rustc = [
        "verify",
        "rustc",
        "lib.rs",
        "--crate-name",
        "fixture",
        "--spec-file",
        "Spec=Spec.lean",
        "--proof-file",
        "Proof=Proof.lean",
    ];

    let bad_cases: Vec<Vec<&str>> = vec![
        vec!["verify", "--request", "r.json", "--export-lean-lib"],
        vec!["verify", "--request", "r.json", "--capture", "cap", "--lean", "lean"],
        vec!["verify", "--request", "r.json", "--sysroot", "sys", "--lean", "lean"],
        vec![
            "verify",
            "--request",
            "r.json",
            "--capture",
            "cap",
            "--sysroot",
            "sys",
            "--allow-unpinned-lean",
        ],
        vec![
            "verify",
            "--request",
            "r.json",
            "--capture",
            "cap",
            "--sysroot",
            "sys",
            "--lean",
            "lean",
            "--lean-memory-mb",
            "0",
        ],
        vec![
            "verify",
            "--request",
            "r.json",
            "--capture",
            "cap",
            "--sysroot",
            "sys",
            "--lean",
            "lean",
            "--select",
            "foo",
        ],
        [
            &[
                "verify",
                "--request",
                "r.json",
                "--capture",
                "cap",
                "--sysroot",
                "sys",
                "--lean",
                "lean",
            ][..],
            &base_rustc[1..],
        ]
        .concat(),
        [
            &[
                "verify",
                "--manifest-path",
                "Cargo.toml",
                "--proof-dir",
                "proof",
                "--capture",
                "cap",
                "--sysroot",
                "sys",
                "--lean",
                "lean",
            ][..],
            &base_rustc[1..],
        ]
        .concat(),
        [
            &base_rustc[..],
            &[
                "--capture",
                "cap",
                "--sysroot",
                "sys",
                "--lean",
                "lean",
                "--spec-file",
                "Spec=Other.lean",
            ],
        ]
        .concat(),
        [
            &base_rustc[..],
            &["--capture", "cap", "--sysroot", "sys", "--lean", "lean", "--export-lean-lib"],
        ]
        .concat(),
        vec![
            "verify",
            "--request",
            "r.json",
            "--panic",
            "abort",
            "--capture",
            "cap",
            "--sysroot",
            "sys",
            "--lean",
            "lean",
        ],
        [
            &[
                "verify",
                "--panic",
                "abort",
                "--capture",
                "cap",
                "--sysroot",
                "sys",
                "--lean",
                "lean",
            ][..],
            &base_rustc[1..],
        ]
        .concat(),
        vec![
            "verify",
            "--manifest-path",
            "Cargo.toml",
            "--proof-dir",
            "proof",
            "--panic",
            "bogus",
            "--capture",
            "cap",
            "--sysroot",
            "sys",
            "--lean",
            "lean",
        ],
    ];

    for args in bad_cases {
        let output = command(Route::Direct, project.path()).args(&args).output().unwrap();
        assert_result(&output, 2, "", "error:");
        assert!(output.stdout.is_empty(), "{args:?}: {output:?}");
    }
}

#[test]
fn host_policy_diagnostics_pin_exact_guard_and_both_routes() {
    let p = tempfile::tempdir().unwrap();
    let tools = "--capture c --sysroot s --lean l";
    let cases = [
        (true, "--request r.json --export-lean-lib", "`--export-lean-lib` requires `--artifacts"),
        (true, "--request r.json --overwrite-artifacts", "`--overwrite-artifacts` requires"),
        (false, "--request r.json --capture c --lean l", "ABI-paired"),
        (false, "--request r.json --sysroot s --lean l", "ABI-paired"),
        (
            false,
            "--request r.json --capture c --sysroot s --allow-unpinned-lean",
            "explicit `--lean",
        ),
        (true, "--request r.json --no-cache --no-rebuild-bundled", "cannot be used with"),
        (true, "--request r.json --no-cache --olean-cache-dir d", "cannot be used with"),
        (true, "--request r.json --no-cache --prebuilt-dir p", "cannot be used with"),
        (true, "", "specify one of `--request"),
        (true, "--manifest-path Cargo.toml", "--proof-dir <PROOF_DIR>"),
        (true, "--proof-dir proof", "--manifest-path <MANIFEST_PATH>"),
    ];
    for route in [Route::Direct, Route::Cargo] {
        for (add_t, args, want) in cases {
            let mut cmd = command(route, p.path());
            cmd.arg("verify");
            if !args.is_empty() {
                cmd.args(args.split(' '));
            }
            if add_t {
                cmd.args(tools.split(' '));
            }
            let out = cmd.output().unwrap();
            assert_result(&out, 2, "", want);
            assert!(out.stdout.is_empty(), "{route:?} {args}: {out:?}");
        }
    }
}

#[test]
fn rustc_mode_conflicts_empty_crate_and_duplicate_env_and_modules() {
    let p = tempfile::tempdir().unwrap();
    let tools = "--capture c --sysroot s --lean l";
    let head = "rustc lib.rs --crate-name f --spec-file Spec=S --proof-file Proof=P";
    for fl in "--request r.json|--manifest-path Cargo.toml|--proof-dir p|--panic abort|--overflow-checks|--select foo|--instantiate {\"path\":\"f\",\"args\":[]}|--exclude-trait core::fmt::Debug|-F feat|--all-features|--no-default-features".split('|') {
        let out = command(Route::Direct, p.path()).arg("verify").args(fl.split(' ')).args(head.split(' ')).args(tools.split(' ')).output().unwrap();
        assert_result(&out, 2, "", "cannot be used with the `rustc` subcommand");
        assert!(out.stdout.is_empty(), "{fl}: {out:?}");
    }
    let rs = "rustc lib.rs --spec-file Spec=S";
    for (pfx, args, want) in [
        (rs, "--crate-name= --proof-file Proof=P", "--crate-name must not"),
        (rs, "--crate-name f --proof-file Spec=P", "duplicate Lean module `Spec`"),
        (head, "--env A=1 --env A=2", "duplicate --env binding for `A`"),
        (head, "--select id --exclude-trait core::fmt::Debug", "cannot be used with"),
        (head, "--exclude-trait bogus", "closed --exclude-trait allowlist"),
    ] {
        let out = command(Route::Direct, p.path())
            .arg("verify")
            .args(pfx.split(' '))
            .args(args.split_terminator(' '))
            .args(tools.split(' '))
            .output()
            .unwrap();
        assert_result(&out, 2, "", want);
        assert!(out.stdout.is_empty(), "{pfx} {args}: {out:?}");
    }
}

#[test]
fn numeric_bounds_and_invalid_enum_values_rejected() {
    let p = tempfile::tempdir().unwrap();
    let base = "verify --request r.json --capture c --sysroot s --lean l";
    for (flag, want) in [
        ("--lean-memory-mb 0", "0 is not in 1.."),
        ("--max-inspector-output-bytes 0", "must be at least 1"),
        ("--max-inspector-output-bytes 1073741825", "exceeds hard ceiling"),
        ("--max-inspector-output-bytes abc", "expected a positive integer"),
        ("--child-timeout-secs 0", "0 is not in 1..=86400"),
        ("--child-timeout-secs 86401", "86401 is not in 1..=86400"),
    ] {
        let out = command(Route::Direct, p.path())
            .args(base.split(' '))
            .args(flag.split(' '))
            .output()
            .unwrap();
        assert_result(&out, 2, "", want);
        assert!(out.stdout.is_empty(), "{flag}: {out:?}");
    }
    let panic_out = command(Route::Direct, p.path()).args("verify --manifest-path Cargo.toml --proof-dir p --panic bogus --capture c --sysroot s --lean l".split(' ')).output().unwrap();
    assert_result(&panic_out, 2, "", "invalid value 'bogus'");
    assert!(panic_out.stdout.is_empty(), "{panic_out:?}");
}
