// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Help, version, and malformed-argument handling, and the bundled skill
//! and example.

use super::*;

#[test]
fn help_and_version_work_through_direct_and_cargo_invocation() {
    let project = tempfile::tempdir().expect("create external working directory");
    for route in [Route::Direct, Route::Cargo] {
        for args in [
            &[][..],
            &["help"],
            &["-h"],
            &["--help"],
            #[cfg(feature = "setup")]
            &["setup", "-h"],
            #[cfg(feature = "setup")]
            &["setup", "--help"],
            #[cfg(feature = "setup")]
            &["help", "setup"],
            &["verify", "-h"],
            &["verify", "--help"],
            &["help", "verify"],
        ] {
            let output = command(route, project.path())
                .args(args)
                .output()
                .unwrap_or_else(|error| panic!("launch {route:?}: {error}"));
            assert_result(&output, 0, "Usage:", "");
            assert!(output.stderr.is_empty(), "{output:?}");
        }
        for arg in ["-V", "--version"] {
            let output = command(route, project.path())
                .arg(arg)
                .output()
                .unwrap_or_else(|error| panic!("launch {route:?}: {error}"));
            assert_result(
                &output,
                0,
                &format!("cargo-anneal {}", cargo_anneal::cli::PKG_VERSION),
                "",
            );
            assert!(output.stderr.is_empty(), "{output:?}");
        }
    }
}

#[test]
fn bundled_skill_is_discoverable_and_matches_the_source_file() {
    let project = tempfile::tempdir().expect("create external working directory");
    for route in [Route::Direct, Route::Cargo] {
        for (args, hint) in [
            (&["--help"][..], "Print the bundled agent skill"),
            (&["verify", "--help"][..], "cargo anneal skill"),
        ] {
            let output = command(route, project.path())
                .args(args)
                .output()
                .unwrap_or_else(|error| panic!("launch {route:?}: {error}"));
            assert_result(&output, 0, hint, "");
            assert!(output.stderr.is_empty(), "{output:?}");
        }

        let output = command(route, project.path())
            .arg("skill")
            .output()
            .unwrap_or_else(|error| panic!("launch {route:?}: {error}"));
        assert_result(&output, 0, "", "");
        assert!(output.stderr.is_empty(), "{output:?}");
        assert_eq!(
            output.stdout,
            include_bytes!("../../../../trusted/cargo-anneal/skills/cargo-anneal/SKILL.md")
        );

        // Companion skills print byte-for-byte from their packaged copies,
        // which `ci/check_skills.py` keeps identical to `anneal/skills/`.
        const SPEC_AUTHORING: &[u8] = include_bytes!(
            "../../../../trusted/cargo-anneal/assets/skills/spec-authoring/SKILL.md"
        );
        const PROOF_SCALING: &[u8] =
            include_bytes!("../../../../trusted/cargo-anneal/assets/skills/proof-scaling/SKILL.md");
        for (topic, canonical) in [
            (
                "cargo-anneal",
                &include_bytes!("../../../../trusted/cargo-anneal/skills/cargo-anneal/SKILL.md")[..],
            ),
            ("spec-authoring", SPEC_AUTHORING),
            ("proof-scaling", PROOF_SCALING),
        ] {
            let output = command(route, project.path())
                .args(["skill", topic])
                .output()
                .unwrap_or_else(|error| panic!("launch {route:?}: {error}"));
            assert_result(&output, 0, "", "");
            assert!(output.stderr.is_empty(), "{output:?}");
            assert_eq!(output.stdout, canonical, "skill {topic}");
        }
        let output = command(route, project.path())
            .args(["skill", "list"])
            .output()
            .unwrap_or_else(|error| panic!("launch {route:?}: {error}"));
        for topic in ["cargo-anneal", "spec-authoring", "proof-scaling"] {
            assert_result(&output, 0, topic, "");
        }
        let output = command(route, project.path())
            .args(["skill", "no-such-topic"])
            .output()
            .unwrap_or_else(|error| panic!("launch {route:?}: {error}"));
        assert_result(&output, 2, "", "no-such-topic");
    }
}

#[test]
fn bundled_example_matches_the_verified_fixture() {
    let project = tempfile::tempdir().expect("create external working directory");
    for route in [Route::Direct, Route::Cargo] {
        let output = command(route, project.path())
            .args(["skill", "--example"])
            .output()
            .unwrap_or_else(|error| panic!("launch {route:?}: {error}"));
        assert_result(&output, 0, "cargo anneal verify --request request.json", "");
        assert!(output.stderr.is_empty(), "{output:?}");
        let stdout = String::from_utf8(output.stdout).expect("UTF-8 example");
        let sections: Vec<_> = stdout.trim_end().split("\n\n## ").skip(1).collect();
        assert_eq!(
            sections,
            [
                concat!(
                    "`lib.rs`\n\n```rust\n",
                    include_str!("../../../../trusted/cargo-anneal/assets/scalar/lib.rs"),
                    "```",
                ),
                concat!(
                    "`request.json`\n\n```json\n",
                    include_str!("../../../../trusted/cargo-anneal/assets/scalar/request.json"),
                    "```",
                ),
                concat!(
                    "`Spec.lean`\n\n```lean\n",
                    include_str!("../../../../trusted/cargo-anneal/assets/scalar/Spec.lean"),
                    "```",
                ),
                concat!(
                    "`Proof.lean`\n\n```lean\n",
                    include_str!("../../../../trusted/cargo-anneal/assets/scalar/Proof.lean"),
                    "```",
                ),
            ],
        );
    }
}

#[test]
fn malformed_arguments_fail_through_direct_and_cargo_invocation() {
    let project = tempfile::tempdir().expect("create external working directory");
    for route in [Route::Direct, Route::Cargo] {
        for args in [
            &["unknown"][..],
            &["--unknown"],
            #[cfg(not(feature = "setup"))]
            &["setup"],
            #[cfg(feature = "setup")]
            &["setup", "--unknown"],
            #[cfg(feature = "setup")]
            &["setup", "--local-archive"],
            &["verify"],
            &["verify", "--request"],
            &["verify", "--request", "request.json", "--unknown"],
            &["verify", "--request", "request.json", "--manifest-path", "Cargo.toml"],
        ] {
            let output = command(route, project.path())
                .args(args)
                .output()
                .unwrap_or_else(|error| panic!("launch {route:?}: {error}"));
            assert_result(&output, 2, "", "error:");
            assert!(output.stdout.is_empty(), "{output:?}");
        }
    }
}

#[test]
fn help_subcommands_version_and_skill_routing_work() {
    let p = tempfile::tempdir().unwrap();
    let ver = format!("cargo-anneal {}\n", cargo_anneal::cli::PKG_VERSION);
    let list = "Bundled skills (print one with `cargo anneal skill <TOPIC>`):\n  cargo-anneal    Verify Rust code with Anneal\n  spec-authoring  Author and audit Anneal specifications\n  proof-scaling   Scale Anneal Lean proofs\n";
    let top = "Formally verify Rust programs in Lean 4|Usage: cargo anneal [OPTIONS] [COMMAND]|--color <WHEN>|-q, --quiet|-v, --verbose|init|skill|verify|inspect|shard-plan|Also accepts direct invocation as cargo-anneal <COMMAND>.";
    for route in [Route::Direct, Route::Cargo] {
        let run_ok = |args: &[&str]| {
            let out = command(route, p.path()).args(args).output().unwrap();
            assert!(out.status.code() == Some(0) && out.stderr.is_empty(), "{args:?}: {out:?}");
            String::from_utf8(out.stdout).unwrap()
        };
        for args in [&[][..], &["--help"]] {
            let s = run_ok(args);
            assert!(top.split('|').all(|nd| s.contains(nd)), "{args:?}:\n{s}");
            assert_eq!(s.contains("\n  setup "), cfg!(feature = "setup"), "{s}");
        }
        for flag in ["-V", "--version"] {
            assert_eq!(run_ok(&[flag]), ver);
        }
        for (sub, n1, n2) in [
            ("init", "\n      --standalone", "--profile <PROFILE>"),
            ("skill", "--example", "proof-scaling"),
            ("verify", "--max-inspector-output-bytes", "--child-timeout-secs"),
            ("inspect", "--max-receipt-bytes", "\n      --diff <BASE> <HEAD>"),
            ("shard-plan", "--write <PATH>", "--check <PATH>"),
        ] {
            for args in [[sub, "--help"], ["help", sub]] {
                let s = run_ok(&args);
                assert!(s.contains("Usage:") && s.contains(n1) && s.contains(n2), "{args:?}:\n{s}");
            }
        }
        assert_eq!(run_ok(&["skill", "list"]), list);
        assert!(run_ok(&["skill", "-q", "--example"]).starts_with("# Verify that `zero()`"));
    }
}

#[test]
fn malformed_arguments_emit_distinguishing_diagnostics() {
    let p = tempfile::tempdir().unwrap();
    let cases = [
        ("unknown", "unrecognized subcommand 'unknown'"),
        ("--unknown", "unexpected argument '--unknown'"),
        #[cfg(not(feature = "setup"))]
        ("setup", "unrecognized subcommand 'setup'"),
        #[cfg(feature = "setup")]
        ("setup --unknown", "unexpected argument '--unknown'"),
        #[cfg(feature = "setup")]
        ("setup --local-archive", "a value is required for '--local-archive <path>'"),
        ("verify", "specify one of `--request <JSON>`"),
        ("verify --request", "a value is required for '--request <REQUEST>'"),
        ("verify --artifacts", "a value is required for '--artifacts <ARTIFACTS>'"),
        ("verify --proof-dir", "a value is required for '--proof-dir <PROOF_DIR>'"),
        ("verify --request r.json --unknown", "unexpected argument '--unknown'"),
        (
            "verify --request r.json --manifest-path Cargo.toml",
            "cannot be used with '--manifest-path",
        ),
        ("skill --example cargo-anneal", "'--example' cannot be used with '[TOPIC]'"),
        ("skill --example list", "'--example' cannot be used with '[TOPIC]'"),
        ("skill --unknown", "unexpected argument '--unknown'"),
        ("-q -v skill", "'--quiet' cannot be used with '--verbose'"),
        ("--color bogus skill", "invalid value 'bogus' for '--color <WHEN>'"),
        ("shard-plan", "specify one of `--request <JSON>` or `--manifest-path <Cargo.toml>`"),
        ("inspect", "required arguments were not provided"),
    ];
    for route in [Route::Direct, Route::Cargo] {
        for (args, nd) in cases {
            let out = command(route, p.path()).args(args.split(' ')).output().unwrap();
            assert!(out.status.code() == Some(2) && out.stdout.is_empty(), "{args}: {out:?}");
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(err.contains(nd), "{route:?} {args} missing {nd:?}:\n{err}");
        }
    }
}
