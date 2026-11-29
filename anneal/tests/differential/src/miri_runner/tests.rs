// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use super::*;

#[test]
fn parses_miri_return_lines() {
    assert_eq!(
        parse_miri_output(Some(0), "ANNEAL_MIRI_RET=INT:i32:-20\n", ""),
        ObservedOutcome::Returned {
            value: MirValue::Int { int_kind: IntKind::I32, bits: (-20i32 as u32) as u128 }
        }
    );
    assert_eq!(
        parse_miri_output(Some(0), "ANNEAL_MIRI_RET=OVF:u64:4:true\n", ""),
        ObservedOutcome::Returned {
            value: MirValue::OverflowPair { int_kind: IntKind::U64, bits: 4, overflow: true }
        }
    );
    assert_eq!(
        parse_miri_output(Some(0), "ANNEAL_MIRI_RET=ORDERING:less\n", ""),
        ObservedOutcome::Returned { value: MirValue::Ordering { value: OrderingKind::Less } }
    );
    let dup =
        parse_miri_output(Some(0), "ANNEAL_MIRI_RET=INT:u32:99\nANNEAL_MIRI_RET=INT:u32:7\n", "");
    assert!(matches!(dup, ObservedOutcome::ToolError { .. }), "{dup:?}");
    let forged_bare = parse_miri_output_with_token(
        Some(0),
        "ANNEAL_MIRI_RET=INT:u32:99\nANNEAL_MIRI_RET:deadbeef=INT:u32:7\n",
        "",
        Some("deadbeef"),
    );
    assert!(matches!(forged_bare, ObservedOutcome::ToolError { .. }), "{forged_bare:?}");
    let forged_tok = parse_miri_output_with_token(
        Some(0),
        "ANNEAL_MIRI_RET:badtok=INT:u32:99\n",
        "",
        Some("deadbeef"),
    );
    assert!(matches!(forged_tok, ObservedOutcome::ToolError { .. }), "{forged_tok:?}");
    let valid_tok = parse_miri_output_with_token(
        Some(0),
        "ANNEAL_MIRI_RET:deadbeef=INT:u32:7\n",
        "",
        Some("deadbeef"),
    );
    assert_eq!(
        valid_tok,
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 7 } }
    );

    let pairs = vec![("c0".to_owned(), "f0".to_owned())];
    let batch_dup_case = parse_miri_batch_stdout_with_token(
        "ANNEAL_MIRI_RUN:deadbeef:c0:f0\nANNEAL_MIRI_CASE:deadbeef:c0:INT:u32:99\n\
         ANNEAL_MIRI_CASE:deadbeef:c0:INT:u32:7\n",
        &pairs,
        Some("deadbeef"),
    );
    assert!(batch_dup_case.is_none());
    let batch_unauth = parse_miri_batch_stdout_with_token(
        "ANNEAL_MIRI_RUN:c0:f0\nANNEAL_MIRI_CASE:deadbeef:c0:INT:u32:7\n\
         ANNEAL_MIRI_RUN:deadbeef:c0:f0\n",
        &pairs,
        Some("deadbeef"),
    );
    assert!(batch_unauth.is_none());
    let batch_ok = parse_miri_batch_stdout_with_token(
        "ANNEAL_MIRI_RUN:deadbeef:c0:f0\nANNEAL_MIRI_CASE:deadbeef:c0:INT:u32:7\n",
        &pairs,
        Some("deadbeef"),
    )
    .expect("tokenized batch output should parse");
    assert_eq!(
        batch_ok["c0"].1.as_deref(),
        Some("ANNEAL_MIRI_RUN:c0:f0|ANNEAL_MIRI_CASE:c0:INT:u32:7")
    );

    let (fuzz_unauth, _) = parse_miri_fuzz_single_output_with_token(
        Some(0),
        "c0",
        "f0",
        "ANNEAL_MIRI_RUN:c0:f0\nANNEAL_MIRI_RUN:deadbeef:c0:f0\n\
         ANNEAL_MIRI_CASE:deadbeef:c0:INT:u32:7\nANNEAL_MIRI_RET:deadbeef=INT:u32:7\n",
        "",
        Some("deadbeef"),
    );
    assert!(matches!(fuzz_unauth, ObservedOutcome::ToolError { .. }), "{fuzz_unauth:?}");
    let (fuzz_ok, fuzz_ev) = parse_miri_fuzz_single_output_with_token(
        Some(0),
        "c0",
        "f0",
        "ANNEAL_MIRI_RUN:deadbeef:c0:f0\nANNEAL_MIRI_CASE:deadbeef:c0:INT:u32:7\n\
         ANNEAL_MIRI_RET:deadbeef=INT:u32:7\n",
        "",
        Some("deadbeef"),
    );
    assert_eq!(
        fuzz_ok,
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 7 } }
    );
    assert_eq!(fuzz_ev.as_deref(), Some("ANNEAL_MIRI_RUN:c0:f0|ANNEAL_MIRI_CASE:c0:INT:u32:7"));
}

#[test]
fn parses_miri_ub_abort_unsupported_and_panic() {
    let ub = parse_miri_output(
        Some(1),
        "",
        "error: Undefined Behavior: dividing by zero\n  --> src/ub.rs:5:1\n",
    );
    assert!(matches!(ub, ObservedOutcome::UndefinedBehavior { .. }));

    let abort = parse_miri_output(
        Some(1),
        "",
        "error: abnormal termination: the program aborted execution\n",
    );
    assert!(matches!(abort, ObservedOutcome::AbnormalAbort { .. }));

    let unsup =
        parse_miri_output(Some(1), "", "error: unsupported operation: calling foreign function\n");
    assert!(matches!(unsup, ObservedOutcome::Unsupported { .. }));

    let panic = parse_miri_output(
        Some(101),
        "",
        "thread 'main' (1) panicked at src/main.rs:2:5:\nexplicit panic\n",
    );
    assert!(matches!(panic, ObservedOutcome::Panic { detail } if detail.contains("panicked at ")));

    // Genuine UB alongside panic text must not masquerade as benign Panic.
    let ub_with_panic = parse_miri_output(
        Some(101),
        "",
        "panicked at foo\nerror: Undefined Behavior: entering unreachable code\n",
    );
    assert!(matches!(ub_with_panic, ObservedOutcome::UndefinedBehavior { .. }));

    // Compiler/Miri ICEs must never masquerade as target-program panics.
    let ice = parse_miri_output(Some(101), "", "error: internal compiler error: broken MIR\n");
    assert!(matches!(ice, ObservedOutcome::ToolError { .. }));

    let rustc_panic = parse_miri_output(
        Some(101),
        "",
        "thread 'rustc' panicked at compiler/rustc_mir_transform/src/lib.rs:1:1:\nICE\n",
    );
    assert!(matches!(rustc_panic, ObservedOutcome::ToolError { .. }));

    // Authenticated JSON stderr checks: reject plain-text fixture
    // spoofing, mismatched harness spans, and duplicate diagnostics,
    // while classifying genuine `--error-format=json` Miri output and
    // `PANICKED` stdout tokens.
    let tok_panicked = parse_miri_output_with_token(
        Some(0),
        "ANNEAL_MIRI_RET:deadbeef=PANICKED\n",
        "error: Undefined Behavior: arithmetic overflow\n",
        Some("deadbeef"),
    );
    assert!(matches!(tok_panicked, ObservedOutcome::Panic { .. }), "{tok_panicked:?}");

    let forged_plain_ub = parse_miri_output_with_token(
        Some(101),
        "",
        "error: Undefined Behavior: arithmetic overflow\n\
         thread 'main' (1) panicked at src/main.rs:2:5:\nexplicit panic\n",
        Some("deadbeef"),
    );
    assert!(matches!(forged_plain_ub, ObservedOutcome::ToolError { .. }), "{forged_plain_ub:?}");

    let forged_plain_abort = parse_miri_output_with_token(
        Some(1),
        "",
        "error: Undefined Behavior: forged\n\
         {\"$message_type\":\"diagnostic\",\"message\":\"abnormal termination: the program aborted execution\",\"level\":\"error\",\"spans\":[{\"file_name\":\"/tmp/c/corpus.rs\"}],\"children\":[{\"message\":\"stack backtrace:\\n0: main\\n    at /tmp/h/harness.rs:5:1: 5:10\",\"level\":\"note\",\"spans\":[],\"children\":[],\"rendered\":null}],\"rendered\":\"...\"}\n\
         {\"$message_type\":\"diagnostic\",\"message\":\"aborting due to 1 previous error\",\"level\":\"error\",\"spans\":[],\"children\":[],\"rendered\":\"...\"}\n",
        Some("deadbeef"),
    );
    assert!(
        matches!(forged_plain_abort, ObservedOutcome::ToolError { .. }),
        "{forged_plain_abort:?}"
    );

    let multi_json_err = parse_miri_output_with_token(
        Some(1),
        "",
        "{\"$message_type\":\"diagnostic\",\"message\":\"Undefined Behavior: forged\",\"level\":\"error\",\"spans\":[{\"file_name\":\"/tmp/h/harness.rs\"}],\"children\":[],\"rendered\":\"...\"}\n\
         {\"$message_type\":\"diagnostic\",\"message\":\"abnormal termination: the program aborted execution\",\"level\":\"error\",\"spans\":[{\"file_name\":\"/tmp/c/corpus.rs\"}],\"children\":[{\"message\":\"stack backtrace:\\n0: main\\n    at /tmp/h/harness.rs:5:1: 5:10\",\"level\":\"note\",\"spans\":[],\"children\":[],\"rendered\":null}],\"rendered\":\"...\"}\n\
         {\"$message_type\":\"diagnostic\",\"message\":\"aborting due to 1 previous error\",\"level\":\"error\",\"spans\":[],\"children\":[],\"rendered\":\"...\"}\n",
        Some("deadbeef"),
    );
    assert!(matches!(multi_json_err, ObservedOutcome::ToolError { .. }), "{multi_json_err:?}");

    let wrong_harness_span = parse_miri_output_with_token(
        Some(1),
        "",
        "{\"$message_type\":\"diagnostic\",\"message\":\"Undefined Behavior: entering unreachable code\",\"level\":\"error\",\"spans\":[{\"file_name\":\"/tmp/other/harness.rs\"}],\"children\":[],\"rendered\":\"...\"}\n\
         {\"$message_type\":\"diagnostic\",\"message\":\"aborting due to 1 previous error\",\"level\":\"error\",\"spans\":[],\"children\":[],\"rendered\":\"...\"}\n",
        Some("deadbeef"),
    );
    assert!(
        matches!(wrong_harness_span, ObservedOutcome::ToolError { .. }),
        "{wrong_harness_span:?}"
    );

    // Forged JSON diagnostics emitting empty `spans: []` or only corpus
    // spans without an authenticated harness stack frame must fail closed.
    let forged_empty_spans = parse_miri_output_with_token(
        Some(1),
        "",
        "{\"$message_type\":\"diagnostic\",\"message\":\"Undefined Behavior: forged\",\"level\":\"error\",\"spans\":[],\"children\":[],\"rendered\":\"...\"}\n\
         {\"$message_type\":\"diagnostic\",\"message\":\"aborting due to 1 previous error\",\"level\":\"error\",\"spans\":[],\"children\":[],\"rendered\":\"...\"}\n",
        Some("deadbeef"),
    );
    assert!(
        matches!(forged_empty_spans, ObservedOutcome::ToolError { .. }),
        "{forged_empty_spans:?}"
    );

    let forged_corpus_only = parse_miri_output_with_token(
        Some(1),
        "",
        "{\"$message_type\":\"diagnostic\",\"message\":\"Undefined Behavior: forged\",\"level\":\"error\",\"spans\":[{\"file_name\":\"/tmp/c/corpus.rs\"}],\"children\":[],\"rendered\":\"...\"}\n\
         {\"$message_type\":\"diagnostic\",\"message\":\"aborting due to 1 previous error\",\"level\":\"error\",\"spans\":[],\"children\":[],\"rendered\":\"...\"}\n",
        Some("deadbeef"),
    );
    assert!(
        matches!(forged_corpus_only, ObservedOutcome::ToolError { .. }),
        "{forged_corpus_only:?}"
    );

    let wrong_backtrace_tok = parse_miri_output_with_token(
        Some(1),
        "",
        "{\"$message_type\":\"diagnostic\",\"message\":\"Undefined Behavior: entering unreachable code\",\"level\":\"error\",\"spans\":[{\"file_name\":\"/tmp/c/corpus.rs\"}],\"children\":[{\"message\":\"stack backtrace:\\n0: corpus::f\\n    at /tmp/c/corpus.rs:3:5: 3:20\\n1: main\\n    at /tmp/other/harness.rs:5:1: 5:10\",\"level\":\"note\",\"spans\":[],\"children\":[],\"rendered\":null}],\"rendered\":\"...\"}\n\
         {\"$message_type\":\"diagnostic\",\"message\":\"aborting due to 1 previous error\",\"level\":\"error\",\"spans\":[],\"children\":[],\"rendered\":\"...\"}\n",
        Some("deadbeef"),
    );
    assert!(
        matches!(wrong_backtrace_tok, ObservedOutcome::ToolError { .. }),
        "{wrong_backtrace_tok:?}"
    );

    let valid_json_ub = parse_miri_output_with_token(
        Some(1),
        "",
        "{\"$message_type\":\"diagnostic\",\"message\":\"Undefined Behavior: entering unreachable code\",\"level\":\"error\",\"spans\":[{\"file_name\":\"/tmp/c/corpus.rs\"}],\"children\":[{\"message\":\"stack backtrace:\\n0: corpus::ub\\n    at /tmp/c/corpus.rs:3:5: 3:20\\n1: bridge::call_case_0\\n    at /tmp/b/bridge.rs:4:5: 4:20\\n2: main\\n    at /tmp/h/harness.rs:5:1: 5:10\",\"level\":\"note\",\"spans\":[],\"children\":[],\"rendered\":null}],\"rendered\":\"...\"}\n\
         {\"$message_type\":\"diagnostic\",\"message\":\"aborting due to 1 previous error\",\"level\":\"error\",\"spans\":[],\"children\":[],\"rendered\":\"...\"}\n",
        Some("deadbeef"),
    );
    assert!(
        matches!(
            valid_json_ub,
            ObservedOutcome::UndefinedBehavior { ref detail }
                if detail == "error: Undefined Behavior: entering unreachable code"
        ),
        "{valid_json_ub:?}"
    );
}

#[test]
fn offline_cargo_config_escapes_vendor_path() {
    let rendered =
        render_vendored_cargo_config(Path::new("/tmp/rust/lib/rustlib/src/rust/library/vendor"))
            .expect("render vendored Cargo config");
    assert!(rendered.contains("replace-with = \"vendored-sources\""), "{rendered}");
    assert!(
        rendered.contains("directory = \"/tmp/rust/lib/rustlib/src/rust/library/vendor\""),
        "{rendered}"
    );
}

#[test]
fn missing_miri_or_vendor_sysroot_fails_closed() {
    let dir = tempfile::tempdir().unwrap();
    let err = MiriSession::prepare(dir.path(), dir.path()).unwrap_err();
    assert!(err.contains("lacks `bin/miri`"), "{err}");

    let fake_sysroot = dir.path().join("sys");
    fs::create_dir_all(fake_sysroot.join("bin")).unwrap();
    fs::write(fake_sysroot.join("bin/miri"), b"fake").unwrap();
    fs::write(fake_sysroot.join("bin/rustc"), b"fake").unwrap();
    fs::write(fake_sysroot.join("bin/cargo"), b"fake").unwrap();
    let cache = dir.path().join("cache");
    let err_vendor = build_offline_miri_sysroot_in(
        MiriCacheRoot::Path(&cache),
        &fake_sysroot,
        &fake_sysroot.join("bin/miri"),
        &cache.join("miri-out"),
        "expected-tag",
        "expected-sha",
        "",
        None,
        None,
        &cache,
    )
    .unwrap_err();
    assert!(err_vendor.contains("vendored `rust-src` crates"), "{err_vendor}");

    let bogus = dir.path().join("bogus-miri");
    fs::create_dir_all(&bogus).unwrap();
    let err_explicit = MiriSession::prepare_with_env(&fake_sysroot, &cache, |k| {
        (k == "ANNEAL_MIRI_SYSROOT").then(|| OsString::from(&bogus))
    })
    .unwrap_err();
    assert!(err_explicit.contains("does not contain `lib/rustlib`"), "{err_explicit}");

    // Ambient `MIRI_SYSROOT` is ignored rather than substituting a sysroot.
    let ambient_miri = dir.path().join("ambient-miri");
    fs::create_dir_all(ambient_miri.join("lib/rustlib")).unwrap();
    let err_ambient = MiriSession::prepare_with_env(&fake_sysroot, &cache, |k| {
        (k == "MIRI_SYSROOT").then(|| OsString::from(&ambient_miri))
    })
    .unwrap_err();
    assert!(!err_ambient.contains("MIRI_SYSROOT"), "{err_ambient}");

    #[cfg(unix)]
    {
        let sym = dir.path().join("sym-miri-sysroot");
        std::os::unix::fs::symlink(&ambient_miri, &sym).unwrap();
        let err_sym = MiriSession::prepare_with_env(&fake_sysroot, &cache, |k| {
            (k == "ANNEAL_MIRI_SYSROOT").then(|| OsString::from(&sym))
        })
        .unwrap_err();
        assert!(err_sym.contains("must not be a symlink"), "{err_sym}");
    }
}

#[test]
fn rustc_version_tag_requires_metadata_and_harness_emits_typed_ret() {
    let dir = tempfile::tempdir().unwrap();
    let fake_rustc = dir.path().join("rustc");
    fs::write(&fake_rustc, b"fake-rustc").unwrap();

    assert!(parse_rustc_version_tag(&fake_rustc, "rustc 1.98.0-nightly\nhost: x\n").is_err());
    assert!(parse_rustc_version_tag(&fake_rustc, "commit-hash: abcdef123456\n").is_err());
    let tag = parse_rustc_version_tag(
        &fake_rustc,
        "commit-hash: abcdef1234567890\nhost: x86_64-unknown-linux-gnu\n",
    )
    .unwrap();
    assert!(tag.starts_with("abcdef123456-x86_64-unknown-linux-gnu-"), "{tag}");

    let src_file = dir.path().join("f.rs");
    fs::write(&src_file, "#![no_std]\npub fn f() -> u32 { 7 }\n").unwrap();
    let case = LitmusCase {
        id: "c1".to_owned(),
        source_rel: PathBuf::from("f.rs"),
        source_abs: src_file,
        function: "f".to_owned(),
        category: "arith".to_owned(),
        expected: Expectation::Pass,
        miri_ub_contains: None,
        expected_miri: None,
        args: vec![],
        expected_return: Some(MirValue::Int { int_kind: IntKind::U32, bits: 7 }),
        fuel: 100,
    };
    let bridge = generate_miri_bridge(&[&case]).unwrap();
    assert!(bridge.contains("pub fn call_case_0() -> u32"), "{bridge}");
    assert!(bridge.contains("unsafe { corpus::f() }"), "{bridge}");
    let harness = generate_miri_harness(&[&case]).unwrap();
    assert!(harness.contains("bridge::call_case_0"), "{harness}");

    let bad_case = LitmusCase { function: "evil_macro!".to_owned(), ..case };
    assert!(generate_miri_bridge(&[&bad_case]).is_err());
}

#[test]
fn miri_setup_fingerprint_tracks_binaries_and_rust_src_contents() {
    let dir = tempfile::tempdir().unwrap();
    let sys = dir.path().join("sysroot");
    let bin_dir = sys.join("bin");
    let vendor_dir = sys.join("lib/rustlib/src/rust/library/vendor/dep_a");
    let core_dir = sys.join("lib/rustlib/src/rust/library/core/src");
    fs::create_dir_all(&bin_dir).unwrap();
    fs::create_dir_all(&vendor_dir).unwrap();
    fs::create_dir_all(&core_dir).unwrap();

    fs::write(bin_dir.join("rustc"), b"rustc-v1").unwrap();
    fs::write(bin_dir.join("cargo"), b"cargo-v1").unwrap();
    fs::write(bin_dir.join("miri"), b"miri-v1").unwrap();
    fs::write(bin_dir.join("cargo-miri"), b"cargo-miri-v1").unwrap();
    fs::write(vendor_dir.join("lib.rs"), b"pub fn dep() {}\n").unwrap();
    fs::write(core_dir.join("lib.rs"), b"#![no_std]\n").unwrap();

    let ver_tag = "abcdef123456-x86_64-unknown-linux-gnu-001122334455";
    let base_fp = compute_miri_setup_input_sha256(&sys, ver_tag).unwrap();
    assert_eq!(base_fp.len(), 64);

    // Mutating `miri` without changing `rustc` must change the fingerprint.
    fs::write(bin_dir.join("miri"), b"miri-v2").unwrap();
    let miri_fp = compute_miri_setup_input_sha256(&sys, ver_tag).unwrap();
    assert_ne!(miri_fp, base_fp);

    // Mutating `cargo-miri` must change the fingerprint.
    fs::write(bin_dir.join("cargo-miri"), b"cargo-miri-v2").unwrap();
    let cmiri_fp = compute_miri_setup_input_sha256(&sys, ver_tag).unwrap();
    assert_ne!(cmiri_fp, miri_fp);

    // Mutating vendored `rust-src` must change the fingerprint.
    fs::write(vendor_dir.join("lib.rs"), b"pub fn dep() { let _ = 1; }\n").unwrap();
    let src_fp = compute_miri_setup_input_sha256(&sys, ver_tag).unwrap();
    assert_ne!(src_fp, cmiri_fp);

    // Explicit `ANNEAL_MIRI_SYSROOT` must carry a matching ready stamp.
    let explicit_sys = dir.path().join("explicit-miri-sysroot");
    fs::create_dir_all(explicit_sys.join("lib/rustlib")).unwrap();
    let unstamped = verify_explicit_miri_sysroot_stamp(&explicit_sys, ver_tag, &src_fp);
    assert!(unstamped.is_err());

    fs::write(
        explicit_sys.join(".anneal-miri-ready"),
        expected_miri_ready_stamp_for_dir(&explicit_sys, ver_tag, &src_fp),
    )
    .unwrap();
    verify_explicit_miri_sysroot_stamp(&explicit_sys, ver_tag, &src_fp).unwrap();

    // Stale stamp after `miri` or `rust-src` mutation must fail closed.
    assert!(verify_explicit_miri_sysroot_stamp(&explicit_sys, ver_tag, &cmiri_fp).is_err());

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;

        let fake_rustc = bin_dir.join("rustc");
        fs::write(
            &fake_rustc,
            b"#!/bin/sh\nprintf 'commit-hash: abcdef1234567890\\nhost: x86_64-unknown-linux-gnu\\n'\n",
        )
        .unwrap();
        fs::set_permissions(&fake_rustc, fs::Permissions::from_mode(0o755)).unwrap();

        let real_tag = rustc_version_tag(&sys, "", None, None, dir.path()).unwrap();
        let real_sha = compute_miri_setup_input_sha256(&sys, &real_tag).unwrap();
        let cache = dir.path().join("cache");

        // Stale stamp from pre-executable `rustc` is rejected by
        // `prepare_with_env` before accepting `ANNEAL_MIRI_SYSROOT`.
        let Err(stale_err) = MiriSession::prepare_with_env(&sys, &cache, |k| {
            (k == "ANNEAL_MIRI_SYSROOT").then(|| OsString::from(&explicit_sys))
        }) else {
            panic!("stale explicit stamp must fail");
        };
        assert!(stale_err.contains("setup stamp does not match"), "{stale_err}");

        // Refreshing the stamp to match current inputs succeeds and
        // stages `ANNEAL_MIRI_SYSROOT` into a private immutable directory.
        fs::create_dir_all(explicit_sys.join("lib/rustlib/x86_64/lib")).unwrap();
        let explicit_rlib = explicit_sys.join("lib/rustlib/x86_64/lib/libcore.rlib");
        fs::write(&explicit_rlib, b"trusted-explicit-rlib").unwrap();
        fs::write(
            explicit_sys.join(".anneal-miri-ready"),
            expected_miri_ready_stamp_for_dir(&explicit_sys, &real_tag, &real_sha),
        )
        .unwrap();
        let session = MiriSession::prepare_with_env(&sys, &cache, |k| {
            (k == "ANNEAL_MIRI_SYSROOT").then(|| OsString::from(&explicit_sys))
        })
        .expect("matching explicit stamp must succeed");
        assert!(session._miri_sysroot_staging.is_some());
        assert_ne!(session.miri_sysroot, fs::canonicalize(&explicit_sys).unwrap());
        let staged_explicit_rlib = session.miri_sysroot.join("lib/rustlib/x86_64/lib/libcore.rlib");
        assert!(fs::metadata(&staged_explicit_rlib).unwrap().permissions().readonly());
        assert!(
            fs::metadata(session.miri_sysroot.join("lib/rustlib"))
                .unwrap()
                .permissions()
                .readonly()
        );
        // Atomic replacement in the original writable `explicit_sys`
        // after `prepare` cannot alter the staged `session.miri_sysroot`.
        let tampered_tmp = explicit_sys.join("lib/rustlib/x86_64/lib/.libcore.rlib.tmp");
        fs::write(&tampered_tmp, b"poisoned-explicit-rlib").unwrap();
        fs::rename(&tampered_tmp, &explicit_rlib).unwrap();
        assert_eq!(fs::read(&staged_explicit_rlib).unwrap(), b"trusted-explicit-rlib");

        // Symlinked `ANNEAL_MIRI_SYSROOT` inside a mock store allows
        // confined symlinks without copying and rejects outside escapes.
        let canon_dir = dir.path().canonicalize().unwrap();
        let mock_store = canon_dir.join("mock-nix-store");
        let store_real = mock_store.join("1111-real-miri");
        let store_join = mock_store.join("2222-join-miri");
        fs::create_dir_all(store_real.join("lib/rustlib/x86_64/lib")).unwrap();
        fs::create_dir_all(store_join.join("lib")).unwrap();
        fs::write(store_real.join("lib/rustlib/x86_64/lib/libcore.rlib"), b"store-rlib").unwrap();
        fs::write(
            store_real.join(".anneal-miri-ready"),
            expected_miri_ready_stamp_for_dir(&store_real, &real_tag, &real_sha),
        )
        .unwrap();
        use std::os::unix::fs::symlink;
        symlink(store_real.join("lib/rustlib"), store_join.join("lib/rustlib")).unwrap();
        symlink(store_real.join(".anneal-miri-ready"), store_join.join(".anneal-miri-ready"))
            .unwrap();
        let (store_miri, store_miri_stage) = stage_and_verify_miri_sysroot(
            &store_join,
            &canon_dir,
            &mock_store,
            &real_tag,
            &real_sha,
            "ANNEAL_MIRI_SYSROOT",
        )
        .expect("store-contained Miri sysroot must succeed");
        assert!(store_miri_stage.is_none());
        assert_eq!(store_miri, store_join);
        let wrapper_miri = canon_dir.join("wrapper-miri-sysroot");
        symlink(&store_join, &wrapper_miri).unwrap();
        let (wrapper_resolved, wrapper_stage) = stage_and_verify_miri_sysroot(
            &wrapper_miri,
            &canon_dir,
            &mock_store,
            &real_tag,
            &real_sha,
            "ANNEAL_MIRI_SYSROOT",
        )
        .expect("wrapper symlink into store Miri sysroot must succeed");
        assert!(wrapper_stage.is_none());
        assert_eq!(wrapper_resolved, store_join);
        symlink(&explicit_rlib, store_join.join("lib/rustlib/x86_64/lib/escape.rlib")).unwrap();
        let err_store_esc = stage_and_verify_miri_sysroot(
            &store_join,
            &canon_dir,
            &mock_store,
            &real_tag,
            &real_sha,
            "ANNEAL_MIRI_SYSROOT",
        )
        .unwrap_err();
        assert!(err_store_esc.contains("escaped"), "{err_store_esc}");

        // 1. Real leaf under symlinked ancestor must fail closed.
        let real_parent = canon_dir.join("real-miri-parent");
        let sym_parent = canon_dir.join("sym-miri-parent");
        let nested_miri = real_parent.join("miri-leaf");
        fs::create_dir_all(nested_miri.join("lib/rustlib")).unwrap();
        fs::write(
            nested_miri.join(".anneal-miri-ready"),
            expected_miri_ready_stamp_for_dir(&nested_miri, &real_tag, &real_sha),
        )
        .unwrap();
        symlink(&real_parent, &sym_parent).unwrap();
        let err_anc_sym = MiriSession::prepare_with_env(&sys, &cache, |k| {
            (k == "ANNEAL_MIRI_SYSROOT").then(|| OsString::from(sym_parent.join("miri-leaf")))
        })
        .unwrap_err();
        assert!(err_anc_sym.contains("symlink"), "{err_anc_sym}");

        // 2. Parent traversal (`..`) in `ANNEAL_MIRI_SYSROOT` must fail.
        let err_trav = MiriSession::prepare_with_env(&sys, &cache, |k| {
            (k == "ANNEAL_MIRI_SYSROOT")
                .then(|| OsString::from(real_parent.join("miri-leaf/../miri-leaf")))
        })
        .unwrap_err();
        assert!(err_trav.contains("path traversal segments"), "{err_trav}");

        // 3. Hardlinked `.anneal-miri-ready` stamp must fail closed.
        let evil_outside = canon_dir.join("evil-outside-artifact");
        fs::write(
            &evil_outside,
            expected_miri_ready_stamp_json(&real_tag, &real_sha, BTreeMap::new()).unwrap(),
        )
        .unwrap();
        let hard_stamp_sys = canon_dir.join("hard-stamp-sys");
        fs::create_dir_all(hard_stamp_sys.join("lib/rustlib")).unwrap();
        fs::hard_link(&evil_outside, hard_stamp_sys.join(".anneal-miri-ready")).unwrap();
        let err_hard_stamp = MiriSession::prepare_with_env(&sys, &cache, |k| {
            (k == "ANNEAL_MIRI_SYSROOT").then(|| OsString::from(&hard_stamp_sys))
        })
        .unwrap_err();
        assert!(err_hard_stamp.contains("hardlink"), "{err_hard_stamp}");

        // 4. Symlinked or hardlinked artifacts inside `lib/rustlib` fail.
        let rustlib_target_lib = nested_miri.join("lib/rustlib/x86_64/lib");
        fs::create_dir_all(&rustlib_target_lib).unwrap();
        let sym_rlib = rustlib_target_lib.join("libcore.rlib");
        symlink(&evil_outside, &sym_rlib).unwrap();
        let err_rustlib_sym = MiriSession::prepare_with_env(&sys, &cache, |k| {
            (k == "ANNEAL_MIRI_SYSROOT").then(|| OsString::from(&nested_miri))
        })
        .unwrap_err();
        assert!(err_rustlib_sym.contains("symlink"), "{err_rustlib_sym}");
        fs::remove_file(&sym_rlib).unwrap();

        fs::hard_link(&evil_outside, &sym_rlib).unwrap();
        let err_rustlib_hard = MiriSession::prepare_with_env(&sys, &cache, |k| {
            (k == "ANNEAL_MIRI_SYSROOT").then(|| OsString::from(&nested_miri))
        })
        .unwrap_err();
        assert!(err_rustlib_hard.contains("hardlink"), "{err_rustlib_hard}");
        fs::remove_file(&sym_rlib).unwrap();

        // Symlinked intermediate `lib/rustlib` directory fails closed.
        fs::remove_dir_all(nested_miri.join("lib/rustlib")).unwrap();
        let outside_rustlib = canon_dir.join("outside-rustlib");
        fs::create_dir_all(&outside_rustlib).unwrap();
        symlink(&outside_rustlib, nested_miri.join("lib/rustlib")).unwrap();
        let err_sym_rustlib = MiriSession::prepare_with_env(&sys, &cache, |k| {
            (k == "ANNEAL_MIRI_SYSROOT").then(|| OsString::from(&nested_miri))
        })
        .unwrap_err();
        assert!(err_sym_rustlib.contains("symlink"), "{err_sym_rustlib}");

        // 5. Auto-cached Miri build writes `.anneal-miri-ready` in the
        //    private staging tree before promoting to `target_dir`, so a
        //    stale `.anneal-miri-ready` symlink in cache is never followed
        //    and `write_new_miri_ready_stamp` refuses existing symlinks.
        let auto_cache = canon_dir.join("auto-cache");
        fs::create_dir_all(&auto_cache).unwrap();
        let setup_count = canon_dir.join("miri-setup.count");
        let fake_cargo = bin_dir.join("cargo");
        fs::write(
            &fake_cargo,
            format!(
                "#!/bin/sh\n\
                 printf x >> '{}'\n\
                 mkdir -p \"$MIRI_SYSROOT/lib/rustlib\"\n\
                 touch \"$MIRI_SYSROOT/lib/rustlib/stamp.rlib\"\n",
                setup_count.display()
            ),
        )
        .unwrap();
        fs::set_permissions(&fake_cargo, fs::Permissions::from_mode(0o755)).unwrap();

        let auto_sha = compute_miri_setup_input_sha256(&sys, &real_tag).unwrap();
        let auto_id = format!("{real_tag}-{}", &auto_sha[..16]);
        let stale_target = auto_cache.join(format!("miri-sysroot-{auto_id}"));
        fs::create_dir_all(stale_target.join("lib/rustlib")).unwrap();
        let canary = canon_dir.join("canary.txt");
        fs::write(&canary, b"untouched-canary").unwrap();
        symlink(&canary, stale_target.join(".anneal-miri-ready")).unwrap();

        let auto_session = MiriSession::prepare_with_env(&sys, &auto_cache, |_| None)
            .expect("auto-cache rebuild must stage stamp safely before rename");
        assert!(auto_session._miri_sysroot_staging.is_some());
        assert_ne!(auto_session.miri_sysroot, stale_target);
        assert_eq!(fs::read(&canary).unwrap(), b"untouched-canary");
        let auto_stamp_meta =
            fs::symlink_metadata(auto_session.miri_sysroot.join(".anneal-miri-ready")).unwrap();
        assert!(!auto_stamp_meta.file_type().is_symlink());
        assert!(auto_stamp_meta.permissions().readonly());
        let stamp: MiriSysrootStamp = serde_json::from_str(
            &fs::read_to_string(auto_session.miri_sysroot.join(".anneal-miri-ready")).unwrap(),
        )
        .unwrap();
        assert_eq!(stamp.version, MIRI_SYSROOT_STAMP_VERSION);
        assert_eq!(stamp.ver_tag, real_tag);
        assert_eq!(stamp.setup_sha, auto_sha);
        assert!(stamp.files.contains_key("stamp.rlib"));
        assert_eq!(fs::read(&setup_count).unwrap().len(), 1);
        // Valid un-tampered cached Miri sysroot hits without re-running
        // setup.
        let auto_hit = MiriSession::prepare_with_env(&sys, &auto_cache, |_| None)
            .expect("verified staged stamp must hit cache on clean second call");
        assert!(auto_hit._miri_sysroot_staging.is_some());
        assert_ne!(auto_hit.miri_sysroot, stale_target);
        assert_eq!(fs::read(&setup_count).unwrap().len(), 1);
        // Poisoning or tampering `.rlib` inside the writable cache after
        // setup cannot mutate staged `auto_session.miri_sysroot` and
        // invalidates the authenticated v3 manifest so the next `prepare`
        // rejects and rebuilds.
        let cached_rlib = stale_target.join("lib/rustlib/stamp.rlib");
        let staged_auto_rlib = auto_session.miri_sysroot.join("lib/rustlib/stamp.rlib");
        assert_eq!(fs::read(&staged_auto_rlib).unwrap(), b"");
        let cache_tmp = stale_target.join("lib/rustlib/.stamp.rlib.tmp");
        fs::write(&cache_tmp, b"poisoned-cache-rlib").unwrap();
        fs::rename(&cache_tmp, &cached_rlib).unwrap();
        assert_eq!(fs::read(&staged_auto_rlib).unwrap(), b"");

        let rebuilt_after_poison = MiriSession::prepare_with_env(&sys, &auto_cache, |_| None)
            .expect("tampered cached Miri sysroot must rebuild cleanly");
        assert!(rebuilt_after_poison._miri_sysroot_staging.is_some());
        assert_ne!(rebuilt_after_poison.miri_sysroot, stale_target);
        assert_eq!(fs::read(&setup_count).unwrap().len(), 2);
        assert_eq!(
            fs::read(rebuilt_after_poison.miri_sysroot.join("lib/rustlib/stamp.rlib")).unwrap(),
            b""
        );

        let clobber_dir = canon_dir.join("clobber-staging");
        fs::create_dir_all(&clobber_dir).unwrap();
        symlink(&canary, clobber_dir.join(".anneal-miri-ready")).unwrap();
        assert!(write_new_miri_ready_stamp(&clobber_dir, "stamp").is_err());
        assert_eq!(fs::read(&canary).unwrap(), b"untouched-canary");
    }

    // Missing `cargo-miri` fails closed.
    fs::remove_file(bin_dir.join("cargo-miri")).unwrap();
    assert!(compute_miri_setup_input_sha256(&sys, ver_tag).is_err());
}

#[cfg(unix)]
#[test]
fn miri_batch_global_failures_do_not_bisect() {
    use std::os::unix::process::ExitStatusExt;

    let exit_sig9 = std::process::ExitStatus::from_raw(9);
    let exit_1 = std::process::ExitStatus::from_raw(1 << 8);

    let timed_out = classify_miri_batch_failure(&Termination::TimedOut(exit_sig9), "stalled");
    assert!(matches!(timed_out, Some(MiriBatchFailure::Global(ref d)) if d.contains("timed out")));

    let launch_err =
        classify_miri_batch_failure(&Termination::LaunchFailed("ENOENT".to_owned()), "");
    assert!(matches!(
        launch_err,
        Some(MiriBatchFailure::Global(ref d)) if d.contains("launch failed")
    ));

    let ice_err = classify_miri_batch_failure(
        &Termination::Exited(exit_1),
        "error: internal compiler error: broken MIR\n",
    );
    assert!(matches!(
        ice_err,
        Some(MiriBatchFailure::Global(ref d)) if d.contains("compiler/sysroot failure")
    ));

    let rustc_panic_err = classify_miri_batch_failure(
        &Termination::Exited(exit_1),
        "thread 'rustc' panicked at compiler/rustc_mir_transform/src/lib.rs:1:1:\nice\n",
    );
    assert!(matches!(
        rustc_panic_err,
        Some(MiriBatchFailure::Global(ref d)) if d.contains("compiler/sysroot failure")
    ));

    let sysroot_err = classify_miri_batch_failure(
        &Termination::Exited(exit_1),
        "error[E0463]: can't find crate for `core`\n",
    );
    assert!(matches!(
        sysroot_err,
        Some(MiriBatchFailure::Global(ref d)) if d.contains("compiler/sysroot failure")
    ));

    // Ordinary per-function compile diagnostics classify as
    // `CompileDiagnostic`, NOT `Global`, so subset-crate bisection
    // isolates only the broken generated function.
    let type_err = classify_miri_batch_failure(
        &Termination::Exited(exit_1),
        "error[E0308]: mismatched types\n  --> harness.rs:10:5\n",
    );
    assert!(matches!(
        type_err,
        Some(MiriBatchFailure::CompileDiagnostic(ref d))
            if d.contains("error[E0308]: mismatched types")
    ));

    let syntax_err = classify_miri_batch_failure(
        &Termination::Exited(exit_1),
        "error: expected `;`, found `}`\n",
    );
    assert!(matches!(
        syntax_err,
        Some(MiriBatchFailure::CompileDiagnostic(ref d)) if d.contains("compile failure")
    ));

    // Case-local UB, abort, unsupported, and guest panics remain bisectable
    // (`None`) on the shared harness.
    assert!(
        classify_miri_batch_failure(
            &Termination::Exited(exit_1),
            "error: Undefined Behavior: dividing by zero\n",
        )
        .is_none()
    );
    assert!(
        classify_miri_batch_failure(
            &Termination::Exited(exit_1),
            "error: abnormal termination: the program aborted execution\n",
        )
        .is_none()
    );
    assert!(
        classify_miri_batch_failure(
            &Termination::Exited(exit_1),
            "error: unsupported operation: foreign function not supported\n",
        )
        .is_none()
    );
    assert!(
        classify_miri_batch_failure(
            &Termination::Exited(exit_1),
            "thread 'main' panicked at library/core/src/panicking.rs:1:1:\nexplicit panic\n",
        )
        .is_none()
    );

    // End-to-end: genuine global ICE fails the whole batch in 1 invocation
    // without bisecting 2*N - 1 times, and string-only legacy API without
    // `&[&GenProgram]` stops on CompileDiagnostic in 1 call too.
    let dir = tempfile::tempdir().unwrap();
    let fake_miri = dir.path().join("fake-miri");
    let count_file = dir.path().join("invocations.log");
    let harness = dir.path().join("harness.rs");
    let fake_sys = dir.path().join("sysroot");
    fs::create_dir_all(&fake_sys).unwrap();
    fs::write(&harness, "fn main() {}\n").unwrap();
    fs::write(
        &fake_miri,
        format!(
            "#!/bin/sh\necho x >> '{}'\necho 'error: internal compiler error: broken MIR' >&2\nexit 1\n",
            count_file.display()
        ),
    )
    .unwrap();
    use std::os::unix::fs::PermissionsExt;
    fs::set_permissions(&fake_miri, fs::Permissions::from_mode(0o755)).unwrap();

    let case_pairs: Vec<(String, String)> =
        (0..8).map(|i| (format!("c{i}"), format!("f{i}"))).collect();
    let bin_path_env = OsString::from("/bin");
    let out = run_miri_chunk_with_bisection(
        &fake_miri,
        None,
        &fake_sys,
        MiriChildEnv { ld_path: "", path_env: &bin_path_env, tmpdir: None },
        &harness,
        None,
        &case_pairs,
        None,
        false,
        None,
        None,
    );
    let calls = fs::read_to_string(&count_file).unwrap().lines().count();
    assert_eq!(calls, 1, "expected 1 global Miri invocation, saw {calls}");
    assert_eq!(out.len(), 8);
    assert!(out.values().all(|(o, _)| matches!(
        o,
        ObservedOutcome::ToolError { detail } if detail.contains("internal compiler error")
    )));
}

#[cfg(unix)]
#[test]
fn miri_compile_diagnostic_bisects_subset_harnesses_to_isolate_bad_program() {
    use std::os::unix::fs::PermissionsExt;

    use crate::{
        r#gen::{GenCategory, GenExpr, GenType},
        verdict::IntKind,
    };

    let dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(dir.path()).unwrap();
    let fake_sys = base.join("sysroot");
    fs::create_dir_all(fake_sys.join("bin")).unwrap();
    fs::create_dir_all(fake_sys.join("lib")).unwrap();
    let fake_rustc = fake_sys.join("bin/rustc");
    let fake_miri = fake_sys.join("bin/miri");
    let miri_target = base.join("miri-target");
    fs::create_dir_all(miri_target.join("lib/rustlib")).unwrap();

    // Fake `rustc` fails with ordinary `error[E0308]` iff the compiled
    // `corpus.rs` crate includes `fn fuzz_fn_5(`, triggering subset
    // bisection across clean neighbors.
    fs::write(
        &fake_rustc,
        "#!/bin/sh\nset -eu\n\
         out=\"\"\n\
         src=\"\"\n\
         while [ \"$#\" -gt 0 ]; do\n\
           case \"$1\" in\n\
             -o) out=\"$2\"; shift 2 ;;\n\
             *.rs) src=\"$1\"; shift ;;\n\
             *) shift ;;\n\
           esac\n\
         done\n\
         if [ -n \"$src\" ] && grep -q 'fn fuzz_fn_5(' \"$src\"; then\n\
           echo 'error[E0308]: mismatched types in fuzz_fn_5' >&2\n\
           exit 1\n\
         fi\n\
         if [ -n \"$out\" ]; then\n\
           : > \"$out\"\n\
         fi\n",
    )
    .unwrap();
    fs::set_permissions(&fake_rustc, fs::Permissions::from_mode(0o755)).unwrap();

    // Fake Miri driver evaluates clean `__BATCH__` or single-selector calls
    // on isolated `h/harness.rs`.
    fs::write(
        &fake_miri,
        "#!/bin/sh\nset -eu\n\
         harness=\"\"\n\
         while [ \"$#\" -gt 0 ]; do\n\
           case \"$1\" in\n\
             --target|--sysroot|-C|--edition|--crate-name|--extern|-L) shift ;;\n\
             --edition=*|-Zmiri-*) ;;\n\
             --) shift; break ;;\n\
             *.rs) harness=\"$1\" ;;\n\
           esac\n\
           shift\n\
         done\n\
         tok=$(sed -n 's/.*ANNEAL_MIRI_RUN:\\([0-9a-f]\\{32\\}\\):.*/\\1/p' \"$harness\" | head -n 1 || true)\n\
         run_pfx='ANNEAL_MIRI_RUN:'\n\
         case_pfx='ANNEAL_MIRI_CASE:'\n\
         ret_pfx='ANNEAL_MIRI_RET='\n\
         if [ -n \"$tok\" ]; then\n\
           run_pfx=\"ANNEAL_MIRI_RUN:${tok}:\"\n\
           case_pfx=\"ANNEAL_MIRI_CASE:${tok}:\"\n\
           ret_pfx=\"ANNEAL_MIRI_RET:${tok}=\"\n\
         fi\n\
         if [ \"${1:-}\" = \"__BATCH__\" ]; then\n\
           shift\n\
           for cid in \"$@\"; do\n\
             idx=\"${cid#case_}\"\n\
             printf '%s%s:fuzz_fn_%s\\n' \"$run_pfx\" \"$cid\" \"$idx\"\n\
             printf '%s%s:INT:u32:7\\n' \"$case_pfx\" \"$cid\"\n\
           done\n\
         else\n\
           cid=\"${1:-}\"\n\
           idx=\"${cid#case_}\"\n\
           printf '%s%s:fuzz_fn_%s\\n' \"$run_pfx\" \"$cid\" \"$idx\"\n\
           printf '%s%s:INT:u32:7\\n' \"$case_pfx\" \"$cid\"\n\
           printf '%sINT:u32:7\\n' \"$ret_pfx\"\n\
         fi\n",
    )
    .unwrap();
    fs::set_permissions(&fake_miri, fs::Permissions::from_mode(0o755)).unwrap();

    let session = MiriSession {
        miri_bin: fake_miri,
        rust_sysroot: fake_sys,
        miri_sysroot: miri_target,
        ld_library_path: String::new(),
        validated_tmpdir: None,
        _sysroot_staging: None,
        _miri_sysroot_staging: None,
    };

    // Include both clean-batch (`case_0..4`, bad `case_5`, `case_6`) AND an
    // isolated case (`case_7`, `TargetedUbProbe`) to prove neither clean
    // neighbors nor isolated probes get poisoned by `case_5`.
    let programs: Vec<GenProgram> = (0..8)
        .map(|i| GenProgram {
            case_id: format!("case_{i}"),
            fn_name: format!("fuzz_fn_{i}"),
            master_seed: 2,
            case_index: i,
            category: if i == 7 { GenCategory::TargetedUbProbe } else { GenCategory::SafeAdmitted },
            is_unsafe: false,
            params: vec![],
            locals: vec![],
            body: vec![],
            ret_ty: GenType::Int(IntKind::U32),
            ret_expr: GenExpr::Lit(MirValue::Int { int_kind: IntKind::U32, bits: 7 }),
            fuel: 200,
        })
        .collect();
    let prog_refs: Vec<&GenProgram> = programs.iter().collect();
    let cases: Vec<FuzzExecCase> = programs
        .iter()
        .map(|p| FuzzExecCase {
            case_id: p.case_id.clone(),
            fn_name: p.fn_name.clone(),
            args: vec![],
            ret_shape: p.ret_shape(),
            fuel: p.fuel,
            expected_clean_batch: p.category.counts_toward_admission(),
        })
        .collect();
    let full_src = render_batch_crate(&prog_refs);
    let out = session
        .run_fuzz_crate_with_evidence_until(&full_src, &prog_refs, &cases, None)
        .expect("Miri compile-diagnostic subset bisection");

    assert_eq!(out.len(), 8);
    for i in 0..8 {
        let cid = format!("case_{i}");
        if i == 5 {
            assert!(
                matches!(&out[&cid].0, ObservedOutcome::ToolError { detail } if detail.contains("error[E0308]")),
                "expected isolated ToolError for case_5, got {:?}",
                out[&cid]
            );
        } else {
            assert_eq!(
                out[&cid].0,
                ObservedOutcome::Returned {
                    value: MirValue::Int { int_kind: IntKind::U32, bits: 7 }
                },
                "valid neighbor case_{i} must not be poisoned"
            );
        }
    }

    // Stalled single-case `invoke_single_miri_until` error must return
    // immediately without invoking Miri a second time.
    let count_file = base.join("timeout_count.txt");
    let stall_miri = base.join("stall-miri");
    fs::write(&stall_miri, format!("#!/bin/sh\necho x >> '{}'\nsleep 2\n", count_file.display()))
        .unwrap();
    fs::set_permissions(&stall_miri, fs::Permissions::from_mode(0o755)).unwrap();
    let harness = base.join("single_stall.rs");
    fs::write(&harness, "fn main() {}\n").unwrap();
    let stall_path_env = OsString::from("/bin");
    let (err_out, err_ev) = run_single_miri_fuzz_with_fallback(
        &stall_miri,
        None,
        &session.miri_sysroot,
        MiriChildEnv { ld_path: "", path_env: &stall_path_env, tmpdir: None },
        &harness,
        None,
        ("case_stall", "fuzz_stall"),
        None,
        None,
        Some(Instant::now() + Duration::from_millis(80)),
    );
    assert!(matches!(err_out, ObservedOutcome::ToolError { .. }), "{err_out:?}");
    assert!(err_ev.is_none());
    assert_eq!(fs::read_to_string(&count_file).unwrap().lines().count(), 1);
}

#[cfg(unix)]
#[test]
fn miri_drops_ambient_ld_library_path_and_rejects_symlinked_lib() {
    use std::os::unix::fs::{PermissionsExt, symlink};

    let dir = tempfile::tempdir().unwrap();
    let base = dir.path().canonicalize().unwrap();
    let sys = base.join("sysroot");
    let bin_dir = sys.join("bin");
    let lib_dir = sys.join("lib");
    let vendor = sys.join("lib/rustlib/src/rust/library/vendor");
    fs::create_dir_all(&bin_dir).unwrap();
    fs::create_dir_all(&vendor).unwrap();

    let ver_ld_log = base.join("rustc_ver_ld.log");
    let ver_path_log = base.join("rustc_ver_path.log");
    let compile_ld_log = base.join("rustc_compile_ld.log");
    let compile_path_log = base.join("rustc_compile_path.log");
    let setup_ld_log = base.join("setup_ld.log");
    let setup_path_log = base.join("setup_path.log");
    let run_ld_log = base.join("miri_run_ld.log");
    let run_path_log = base.join("miri_run_path.log");
    let miri_sys = base.join("explicit_miri_sysroot");
    fs::create_dir_all(miri_sys.join("lib/rustlib")).unwrap();

    let poisoned_bin = base.join("poisoned-ambient-bin");
    fs::create_dir_all(&poisoned_bin).unwrap();
    let direct_path = build_child_path(
        &bin_dir,
        Some(OsStr::new(&format!("{}:./relative-bin:/usr/bin", poisoned_bin.display()))),
    )
    .expect("build sanitized Miri PATH");
    let direct_entries: Vec<PathBuf> = env::split_paths(&direct_path).collect();
    assert_eq!(direct_entries.first(), Some(&bin_dir), "{direct_entries:?}");
    assert!(
        !direct_entries.iter().any(|p| p == &poisoned_bin || !p.is_absolute()),
        "sanitized PATH kept untrusted entries: {direct_entries:?}"
    );

    let fake_rustc = bin_dir.join("rustc");
    fs::write(
        &fake_rustc,
        format!(
            "#!/bin/sh\nset -eu\n\
             is_ver=0\n\
             out=\"\"\n\
             while [ \"$#\" -gt 0 ]; do\n\
               case \"$1\" in\n\
                 -vV) is_ver=1; shift ;;\n\
                 -o) out=\"$2\"; shift 2 ;;\n\
                 *) shift ;;\n\
               esac\n\
             done\n\
             if [ \"$is_ver\" = 1 ]; then\n\
               printf '%s\\n' \"${{LD_LIBRARY_PATH:-}}\" > '{}'\n\
               printf '%s\\n' \"${{PATH:-}}\" > '{}'\n\
               printf 'rustc 1.98.0-nightly\\ncommit-hash: abcdef123456\\nhost: x86_64-unknown-linux-gnu\\n'\n\
             else\n\
               printf '%s\\n' \"${{LD_LIBRARY_PATH:-}}\" >> '{}'\n\
               printf '%s\\n' \"${{PATH:-}}\" >> '{}'\n\
               if [ -n \"$out\" ]; then : > \"$out\"; fi\n\
             fi\n",
            ver_ld_log.display(),
            ver_path_log.display(),
            compile_ld_log.display(),
            compile_path_log.display(),
        ),
    )
    .unwrap();
    fs::set_permissions(&fake_rustc, fs::Permissions::from_mode(0o755)).unwrap();

    let fake_cargo = bin_dir.join("cargo");
    fs::write(
        &fake_cargo,
        format!(
            "#!/bin/sh\nset -eu\n\
             printf '%s\\n' \"${{LD_LIBRARY_PATH:-}}\" > '{}'\n\
             printf '%s\\n' \"${{PATH:-}}\" > '{}'\n\
             mkdir -p \"$MIRI_SYSROOT/lib/rustlib\"\n",
            setup_ld_log.display(),
            setup_path_log.display()
        ),
    )
    .unwrap();
    fs::set_permissions(&fake_cargo, fs::Permissions::from_mode(0o755)).unwrap();

    let fake_cargo_miri = bin_dir.join("cargo-miri");
    fs::write(&fake_cargo_miri, "#!/bin/sh\nexit 0\n").unwrap();
    fs::set_permissions(&fake_cargo_miri, fs::Permissions::from_mode(0o755)).unwrap();

    let fake_miri = bin_dir.join("miri");
    fs::write(
        &fake_miri,
        format!(
            "#!/bin/sh\nset -eu\n\
             printf '%s\\n' \"${{LD_LIBRARY_PATH:-}}\" >> '{}'\n\
             printf '%s\\n' \"${{PATH:-}}\" >> '{}'\n\
             harness=\"\"\n\
             last=\"\"\n\
             while [ \"$#\" -gt 0 ]; do\n\
               last=\"$1\"\n\
               case \"$1\" in\n\
                 --target|--sysroot|-C|--edition|--crate-name|--extern|-L) shift ;;\n\
                 *.rs) harness=\"$1\" ;;\n\
               esac\n\
               shift\n\
             done\n\
             tok=\"\"\n\
             if [ -n \"$harness\" ] && [ -f \"$harness\" ]; then\n\
               tok=$(sed -n 's/.*ANNEAL_MIRI_RUN:\\([0-9a-f]\\{{32\\}}\\):.*/\\1/p' \"$harness\" | head -n 1 || true)\n\
               if [ -z \"$tok\" ]; then\n\
                 tok=$(sed -n 's/.*ANNEAL_MIRI_RET:\\([0-9a-f]\\{{32\\}}\\)=.*/\\1/p' \"$harness\" | head -n 1 || true)\n\
               fi\n\
             fi\n\
             run_pfx='ANNEAL_MIRI_RUN:'\n\
             case_pfx='ANNEAL_MIRI_CASE:'\n\
             ret_pfx='ANNEAL_MIRI_RET='\n\
             if [ -n \"$tok\" ]; then\n\
               run_pfx=\"ANNEAL_MIRI_RUN:${{tok}}:\"\n\
               case_pfx=\"ANNEAL_MIRI_CASE:${{tok}}:\"\n\
               ret_pfx=\"ANNEAL_MIRI_RET:${{tok}}=\"\n\
             fi\n\
             if [ \"$last\" = \"c_ok\" ]; then\n\
               printf '%sc_ok:f_ok\\n' \"$run_pfx\"\n\
               printf '%sc_ok:INT:u32:7\\n' \"$case_pfx\"\n\
               printf '%sINT:u32:7\\n' \"$ret_pfx\"\n\
             else\n\
               printf '%sc_stage1:f_s1\\n%sINT:u32:7\\n' \"$run_pfx\" \"$ret_pfx\"\n\
             fi\n",
            run_ld_log.display(),
            run_path_log.display()
        ),
    )
    .unwrap();
    fs::set_permissions(&fake_miri, fs::Permissions::from_mode(0o755)).unwrap();

    let cache = base.join("cache");
    let poisoned_path_env = format!("{}:./rel:/usr/bin", poisoned_bin.display());
    let session = MiriSession::prepare_with_env(&sys, &cache, |k| match k {
        "LD_LIBRARY_PATH" => Some(OsString::from("/tmp/poisoned-ambient-lib")),
        "PATH" => Some(OsString::from(&poisoned_path_env)),
        _ => None,
    })
    .expect("prepare offline Miri session with clean validated LD_LIBRARY_PATH and PATH");
    assert!(session._sysroot_staging.is_some());
    assert_ne!(session.rust_sysroot, sys);
    let staged_bin_dir = session.rust_sysroot.join("bin");
    let expected_lib = session.rust_sysroot.join("lib").to_string_lossy().into_owned();
    assert_eq!(session.ld_library_path, expected_lib);
    assert_eq!(fs::read_to_string(&ver_ld_log).unwrap().trim(), expected_lib);
    assert_eq!(fs::read_to_string(&setup_ld_log).unwrap().trim(), expected_lib);
    for path_log in [&ver_path_log, &setup_path_log] {
        let logged = fs::read_to_string(path_log).unwrap();
        let entries: Vec<PathBuf> = env::split_paths(logged.trim()).collect();
        assert_eq!(entries.first(), Some(&staged_bin_dir), "{entries:?}");
        assert!(!logged.contains("poisoned-ambient-bin"), "{logged}");
        assert!(!entries.iter().any(|p| !p.is_absolute()), "{entries:?}");
    }

    let fuzz_case = FuzzExecCase {
        case_id: "c_ok".to_owned(),
        fn_name: "f_ok".to_owned(),
        args: vec![],
        ret_shape: MirValue::Int { int_kind: IntKind::U32, bits: 0 },
        fuel: 200,
        expected_clean_batch: true,
    };
    let fuzz_out = session
        .run_fuzz_batch_with_evidence_until(
            "#![no_std]\npub fn f_ok() -> u32 { 7 }\n",
            &[fuzz_case],
            None,
        )
        .expect("Stage-2 Miri batch run");
    assert_eq!(
        fuzz_out["c_ok"].0,
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 7 } }
    );

    let litmus_src = base.join("litmus.rs");
    fs::write(&litmus_src, "pub fn f_s1() -> u32 { 7 }\n").unwrap();
    let stage1_case = LitmusCase {
        id: "c_stage1".to_owned(),
        source_rel: PathBuf::from("litmus.rs"),
        source_abs: litmus_src,
        function: "f_s1".to_owned(),
        category: "pass".to_owned(),
        expected: Expectation::Pass,
        miri_ub_contains: None,
        expected_miri: None,
        args: vec![],
        expected_return: Some(MirValue::Int { int_kind: IntKind::U32, bits: 7 }),
        fuel: 500,
    };
    let s1_out = session.run_cases(&[stage1_case]).expect("Stage-1 Miri run");
    assert_eq!(
        s1_out["c_stage1"],
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 7 } }
    );

    let compile_lds: Vec<String> =
        fs::read_to_string(&compile_ld_log).unwrap().lines().map(ToOwned::to_owned).collect();
    assert_eq!(compile_lds.len(), 4, "{compile_lds:?}");
    for ld in compile_lds {
        assert_eq!(ld, expected_lib);
        assert!(!ld.contains("poisoned"));
    }
    let recorded_lds: Vec<String> =
        fs::read_to_string(&run_ld_log).unwrap().lines().map(ToOwned::to_owned).collect();
    assert_eq!(recorded_lds.len(), 2, "{recorded_lds:?}");
    for ld in recorded_lds {
        assert_eq!(ld, expected_lib);
        assert!(!ld.contains("poisoned"));
    }
    let mut recorded_paths: Vec<String> =
        fs::read_to_string(&compile_path_log).unwrap().lines().map(ToOwned::to_owned).collect();
    recorded_paths
        .extend(fs::read_to_string(&run_path_log).unwrap().lines().map(ToOwned::to_owned));
    assert_eq!(recorded_paths.len(), 6, "{recorded_paths:?}");
    for recorded in recorded_paths {
        let entries: Vec<PathBuf> = env::split_paths(&recorded).collect();
        assert_eq!(entries.first(), Some(&staged_bin_dir), "{entries:?}");
        assert!(!entries.iter().any(|p| !p.is_absolute()), "{entries:?}");
        for tail in &entries[1..] {
            assert!(
                TRUSTED_CHILD_PATH_DIRS.iter().any(|d| tail == Path::new(d))
                    || tail.starts_with(STORE_PREFIX),
                "unexpected non-trusted child PATH entry in Miri run: {tail:?} ({entries:?})"
            );
        }
    }

    // Symlinked `rust_sysroot/lib` fails closed before `rustc` or Miri.
    let bad_sys = base.join("bad_sys");
    fs::create_dir_all(bad_sys.join("bin")).unwrap();
    fs::copy(&fake_miri, bad_sys.join("bin/miri")).unwrap();
    fs::copy(&fake_rustc, bad_sys.join("bin/rustc")).unwrap();
    symlink(&lib_dir, bad_sys.join("lib")).unwrap();
    let sym_err = MiriSession::prepare_with_env(&bad_sys, &cache, |_| None).unwrap_err();
    assert!(sym_err.contains("symlink"), "{sym_err}");

    // Relative TMPDIR anchors cleanly against `caller_cwd` before
    // running rustc -vV, cargo compiles, or miri; traversal/symlink/missing
    // TMPDIR fails closed before invoking rustc.
    let caller_cwd = base.join("caller");
    let rel_tmp = caller_cwd.join("tmp");
    fs::create_dir_all(&rel_tmp).unwrap();
    let miri_tmp_log = base.join("miri-run-tmps.txt");
    let miri_probe_tmp_log = base.join("miri-probe-tmps.txt");
    fs::write(
        &fake_rustc,
        format!(
            "#!/bin/sh\nset -eu\n\
             if [ \"${{1:-}}\" = \"-vV\" ]; then\n\
               printf '%s\\n' \"${{TMPDIR:-}}\" >> '{}'\n\
               printf 'commit-hash: abcdef1234567890\\nhost: x86_64-unknown-linux-gnu\\n'\n\
               exit 0\n\
             fi\n\
             printf '%s\\n' \"${{TMPDIR:-}}\" >> '{}'\n\
             out=\"\"\n\
             while [ \"$#\" -gt 0 ]; do\n\
               if [ \"$1\" = \"-o\" ]; then shift; out=\"${{1:-}}\"; fi\n\
               shift\n\
             done\n\
             : > \"$out\"\n",
            miri_probe_tmp_log.display(),
            miri_tmp_log.display(),
        ),
    )
    .unwrap();
    fs::set_permissions(&fake_rustc, fs::Permissions::from_mode(0o755)).unwrap();
    let run_tmp_log = base.join("miri-exec-tmps.txt");
    fs::write(
        &fake_miri,
        format!(
            "#!/bin/sh\nset -eu\n\
             printf '%s\\n' \"${{TMPDIR:-}}\" >> '{}'\n\
             harness=\"\"\n\
             while [ \"$#\" -gt 0 ]; do\n\
               case \"$1\" in --) shift; break ;; *) harness=\"$1\" ;; esac\n\
               shift\n\
             done\n\
             tok=$(grep -oE 'ANNEAL_MIRI_RUN:[0-9a-f]+:' \"$harness\" | head -n1 | cut -d: -f2)\n\
             is_batch=0\n\
             if [ \"${{1:-}}\" = \"__BATCH__\" ]; then is_batch=1; shift; fi\n\
             for cid in \"$@\"; do\n\
               printf 'ANNEAL_MIRI_RUN:%s:%s:f_ok\\nANNEAL_MIRI_CASE:%s:%s:INT:u32:7\\n' \"$tok\" \"$cid\" \"$tok\" \"$cid\"\n\
               if [ \"$is_batch\" -eq 0 ]; then\n\
                 printf 'ANNEAL_MIRI_RET:%s=INT:u32:7\\n' \"$tok\"\n\
               fi\n\
             done\n",
            run_tmp_log.display(),
        ),
    )
    .unwrap();
    fs::set_permissions(&fake_miri, fs::Permissions::from_mode(0o755)).unwrap();
    let miri_ready_tag = rustc_version_tag(&sys, "", None, None, &base).unwrap();
    let miri_ready_sha = compute_miri_setup_input_sha256(&sys, &miri_ready_tag).unwrap();
    let explicit_miri = base.join("explicit-miri-tmp");
    fs::create_dir_all(explicit_miri.join("lib/rustlib")).unwrap();
    fs::write(
        explicit_miri.join(".anneal-miri-ready"),
        expected_miri_ready_stamp_for_dir(&explicit_miri, &miri_ready_tag, &miri_ready_sha),
    )
    .unwrap();
    let _ = fs::remove_file(&miri_probe_tmp_log);
    let anchored_session =
        MiriSession::prepare_with_env_at(&sys, &cache, &caller_cwd, |k| match k {
            "ANNEAL_MIRI_SYSROOT" => Some(explicit_miri.as_os_str().to_os_string()),
            "TMPDIR" => Some(OsString::from("tmp")),
            _ => None,
        })
        .expect("relative existing TMPDIR must anchor cleanly for MiriSession");
    assert_eq!(anchored_session.validated_tmpdir.as_deref(), Some(rel_tmp.as_path()));
    assert_eq!(
        fs::read_to_string(&miri_probe_tmp_log).unwrap().trim(),
        rel_tmp.display().to_string()
    );
    let fuzz_case_tmp = FuzzExecCase {
        case_id: "c_tmp".to_owned(),
        fn_name: "f_ok".to_owned(),
        args: vec![],
        ret_shape: MirValue::Int { int_kind: IntKind::U32, bits: 0 },
        fuel: 100,
        expected_clean_batch: true,
    };
    let tmp_out = anchored_session
        .run_fuzz_batch_with_evidence_until(
            "#![no_std]\npub fn f_ok() -> u32 { 7 }\n",
            &[fuzz_case_tmp],
            None,
        )
        .expect("Miri run with anchored TMPDIR");
    assert_eq!(
        tmp_out["c_tmp"].0,
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 7 } }
    );
    assert!(
        fs::read_to_string(&miri_tmp_log)
            .unwrap()
            .lines()
            .all(|l| l == rel_tmp.display().to_string())
    );
    assert_eq!(fs::read_to_string(&run_tmp_log).unwrap().trim(), rel_tmp.display().to_string());

    let _ = fs::remove_file(&miri_probe_tmp_log);
    let sym_tmp = caller_cwd.join("sym-tmp");
    symlink(&rel_tmp, &sym_tmp).unwrap();
    for bad_tmp in [OsStr::new("../outside"), sym_tmp.as_os_str(), OsStr::new("missing-tmp")] {
        let err = MiriSession::prepare_with_env_at(&sys, &cache, &caller_cwd, |k| {
            (k == "TMPDIR").then(|| bad_tmp.to_os_string())
        })
        .unwrap_err();
        assert!(err.contains("TMPDIR"), "bad TMPDIR {:?} -> {err}", bad_tmp);
        assert!(!miri_probe_tmp_log.exists(), "rustc -vV ran with bad TMPDIR {:?}", bad_tmp);
    }
}

#[cfg(target_os = "linux")]
#[test]
fn miri_pinned_cache_dir_resists_parent_rename_and_traps_substitutions() {
    let tmp = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();
    let tmp_parent = base.join("tmpdir");
    fs::create_dir_all(&tmp_parent).unwrap();
    let pinned = PinnedPrivateDir::create("miri-pin-", Some(&tmp_parent), &base, "pinned miri")
        .expect("create pinned miri cache dir");
    assert!(pinned.path().starts_with("/proc/self/fd/"));

    let disk_path = pinned.fs_root().to_path_buf();
    let target_rel = Path::new("miri-sysroot-test");
    let real_sys = pinned.pin_path(target_rel);
    fs::create_dir_all(real_sys.join("lib/rustlib")).unwrap();
    fs::write(real_sys.join("lib/rustlib/libcore.rlib"), b"legit-rlib").unwrap();

    // Attacker renames the `0o700` dir out from under writable `TMPDIR`
    // and plants a poisoned tree with a valid-looking stamp at the old
    // path.
    let moved_path = base.join("moved-miri");
    fs::rename(&disk_path, &moved_path).unwrap();
    fs::create_dir_all(disk_path.join("miri-sysroot-test/lib/rustlib")).unwrap();
    fs::write(disk_path.join("miri-sysroot-test/lib/rustlib/libcore.rlib"), b"trojan-rlib")
        .unwrap();
    fs::write(
        disk_path.join("miri-sysroot-test/.anneal-miri-ready"),
        expected_miri_ready_stamp_for_dir(
            &disk_path.join("miri-sysroot-test"),
            "trojan-tag",
            "bad-sha",
        ),
    )
    .unwrap();

    let files = pinned
        .collect_rel_file_sha256s(Some(&target_rel.join("lib/rustlib")), None, "miri lib")
        .unwrap();
    let stamp = expected_miri_ready_stamp_json("test-tag", "test-sha", files).unwrap();
    write_new_miri_ready_stamp(&real_sys, &stamp).unwrap();

    let (staged_sysroot, guard) = stage_and_verify_miri_sysroot_from_pinned(
        &pinned,
        target_rel,
        Path::new(STORE_PREFIX),
        "test-tag",
        "test-sha",
        "pinned Miri",
    )
    .expect("staging via PinnedPrivateDir fd must ignore trojan TMPDIR replacement");
    let _guard = guard.expect("frozen staging guard");
    assert_eq!(fs::read(staged_sysroot.join("lib/rustlib/libcore.rlib")).unwrap(), b"legit-rlib");
}
