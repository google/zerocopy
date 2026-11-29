// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests for shadow provenance, caller-frame laws, and Miri UB framing.

use super::*;

pub(super) fn shadow_provenance_table_resolves_and_unregisters_via_raii_guard() {
    let mut table = ShadowProvenanceTable::new();
    let buf: [u32; 4] = [10, 20, 30, 40];
    let base = core::ptr::from_ref(&buf).addr();

    let alloc_id = {
        let guard = table.register_scoped_ref("stack_buf", &buf, false);
        let id = guard.alloc_id();
        let elem2 = guard.table().resolve_addr(base + 8, false).expect("interior offset");
        assert_eq!(elem2.alloc_id, id);
        assert_eq!(elem2.offset, 8);
        assert_eq!(elem2.tag, "stack_buf");

        assert!(guard.table().resolve_addr(base + 16, false).is_none());
        let end = guard.table().resolve_addr(base + 16, true).expect("one-past-end");
        assert_eq!(end.offset, 16);

        let ptr: *const u32 = core::ptr::from_ref(&buf[1]);
        let ptr_bytes = capture_value_bytes(&ptr);
        let decoded =
            guard.table().decode_pointer_bytes(&ptr_bytes, false).expect("decode pointer");
        assert_eq!(decoded.alloc_id, id);
        assert_eq!(decoded.offset, 4);
        id
    };

    // Dropping `ScopedAllocationGuard` unregisters `alloc_id` so popped stack
    // frames never leave stale provenance.
    assert!(table.resolve_addr(base + 8, false).is_none());
    assert!(!table.unregister_allocation(alloc_id));
}

pub(super) fn caller_frame_law_detects_local_alloc_and_padding_violations() {
    let before = CallerFrameSnapshot {
        locals: BTreeMap::from([
            ("_1".to_string(), vec![Some(1), None, None, None, Some(2)]),
            ("_dst".to_string(), vec![Some(0)]),
        ]),
        allocs: BTreeMap::from([(1u64, vec![Some(0xAA), None, Some(0xBB)])]),
    };

    let mut ok_after = before.clone();
    ok_after.locals.insert("_dst".to_string(), vec![Some(99)]);
    let law_ok = CallerFrameLaw::verify(&before, &ok_after, &["_dst"], &[]);
    assert!(law_ok.is_satisfied(), "{law_ok:?}");

    let mut bad_local = ok_after.clone();
    bad_local.locals.insert("_1".to_string(), vec![Some(9), None, None, None, Some(2)]);
    let law_local = CallerFrameLaw::verify(&before, &bad_local, &["_dst"], &[]);
    assert!(!law_local.caller_locals_preserved);
    assert!(!law_local.is_satisfied());

    let mut bad_pad = ok_after.clone();
    bad_pad.locals.insert("_1".to_string(), vec![Some(1), Some(0xEE), None, None, Some(2)]);
    let law_pad = CallerFrameLaw::verify(&before, &bad_pad, &["_dst"], &[]);
    assert!(!law_pad.padding_mask_respected);
    assert!(!law_pad.is_satisfied());

    let mut bad_alloc = ok_after;
    bad_alloc.allocs.insert(1u64, vec![Some(0xFF), None, Some(0xBB)]);
    let law_alloc = CallerFrameLaw::verify(&before, &bad_alloc, &["_dst"], &[]);
    assert!(!law_alloc.untouched_alloc_bytes_preserved);
    assert!(!law_alloc.is_satisfied());
}

pub(super) fn miri_ub_anchoring_exit_mapping_and_unique_json_framing() {
    // User panic text or guest plain-text `error: Undefined Behavior:` stderr
    // followed by `exit(1)` must NEVER trigger `FaultUb`.
    let user_panic_stderr = "thread 'main' panicked at harness.rs:12:\nuser message: undefined behavior in prose\nnote: run with `RUST_BACKTRACE=1`";
    assert_eq!(detect_miri_ub_line(user_panic_stderr), None);
    let spoofed_plain_ub = "error: Undefined Behavior: guest eprintln spoof\n";
    assert_eq!(detect_miri_ub_line(spoofed_plain_ub), None);
    let spoof_res = parse_miri_run_output("miri", Some(1), None, "", spoofed_plain_ub, 5);
    assert!(spoof_res.tool_error.is_some(), "plain-text UB spoof must fail closed");
    assert!(!matches!(spoof_res.outcome, TerminalOutcome::FaultUb { .. }));

    let auth_tok = "__anneal_miri_auth_aabbccddeeff001122334455__";
    let real_miri_ub_stderr = format!(
        concat!(
            r#"{{"$message_type":"diagnostic","message":"Undefined Behavior: overflowing shift by 32 in `unchecked_shl`","level":"error","spans":[{{"file_name":"{tok}/harness.rs"}}],"children":[{{"level":"help","message":"this indicates a bug in the program: it performed an invalid operation, and caused Undefined Behavior","spans":[]}}]}}"#,
            "\n",
            r#"{{"$message_type":"diagnostic","message":"aborting due to 1 previous error","level":"error","spans":[],"children":[]}}"#,
            "\n"
        ),
        tok = auth_tok
    );
    assert!(detect_authenticated_miri_ub_line(&real_miri_ub_stderr, Some(auth_tok)).is_some());
    assert!(
        detect_authenticated_miri_ub_line(
            &real_miri_ub_stderr,
            Some("__anneal_miri_auth_wrong_token__")
        )
        .is_none()
    );
    let miri_ub_res = parse_miri_run_output_authenticated(
        "miri",
        Some(1),
        None,
        "",
        &real_miri_ub_stderr,
        5,
        None,
        Some(auth_tok),
    );
    assert!(matches!(miri_ub_res.outcome, TerminalOutcome::FaultUb { .. }));
    assert!(miri_ub_res.tool_error.is_none());

    let wrong_tok_res = parse_miri_run_output_authenticated(
        "miri",
        Some(1),
        None,
        "",
        &real_miri_ub_stderr,
        5,
        None,
        Some("__anneal_miri_auth_wrong_token__"),
    );
    assert!(wrong_tok_res.tool_error.is_some());
    assert!(!matches!(wrong_tok_res.outcome, TerminalOutcome::FaultUb { .. }));

    // exit(101), SIGKILL(9), SIGSEGV(11), SIGBUS(7), and unmarked SIGABRT(6)
    // must map to ToolError, never Aborted or FaultUb.
    for (code, sig) in
        [(Some(101), None), (None, Some(9)), (None, Some(11)), (None, Some(7)), (None, Some(6))]
    {
        let r_host = parse_rustc_run_output("rustc-O0", code, sig, "", "crash", 1);
        assert!(r_host.tool_error.is_some(), "expected ToolError for ({code:?}, {sig:?})");
        let r_miri = parse_miri_run_output("miri", code, sig, "", user_panic_stderr, 1);
        assert!(r_miri.tool_error.is_some(), "expected Miri ToolError for ({code:?}, {sig:?})");
    }

    // SIGABRT(6) + unique ANNEAL_ITREE_PRE_ABORT: line maps to Aborted.
    let pre_abort_stdout = "ANNEAL_ITREE_PRE_ABORT:{\"outcome_kind\":\"aborted\",\"ret\":null,\"detail\":\"abort:halt\",\"boundary_slots\":[[48]],\"caller_locals_preserved\":true,\"untouched_alloc_bytes_preserved\":true,\"padding_mask_respected\":true,\"violations\":[],\"events\":[]}\n";
    let r_abort = parse_rustc_run_output("rustc-O0", None, Some(6), pre_abort_stdout, "", 2);
    assert!(r_abort.tool_error.is_none());
    assert!(matches!(r_abort.outcome, TerminalOutcome::Aborted { .. }));

    // 0 or >= 2 prefixed JSON lines must fail closed as framing errors.
    assert!(parse_trace_json_stdout("rustc-O0", "plain stdout\n", "", 1).is_err());
    let dup_trace = "ANNEAL_ITREE_TRACE_JSON:{\"outcome_kind\":\"unwound\",\"ret\":null}\nANNEAL_ITREE_TRACE_JSON:{\"outcome_kind\":\"unwound\",\"ret\":null}\n";
    assert!(parse_trace_json_stdout("rustc-O0", dup_trace, "", 1).is_err());

    let dup_lean = "ANNEAL_LEAN_ITREE_JSON:{\"outcome_kind\":\"unwound\"}\nANNEAL_LEAN_ITREE_JSON:{\"outcome_kind\":\"unwound\"}\n";
    assert!(parse_lean_trace_output("lean", dup_lean, "", 1).tool_error.is_some());

    // Symlinked or incomplete ANNEAL_ITREE_MIRI_SYSROOT rejected.
    let tmp = tempfile::tempdir().unwrap();
    let bad_sr = tmp.path().join("empty_sr");
    fs::create_dir_all(&bad_sr).unwrap();
    assert!(validate_explicit_miri_sysroot(&bad_sr).is_err());
    #[cfg(unix)]
    {
        let link_sr = tmp.path().join("symlink_sr");
        std::os::unix::fs::symlink(&bad_sr, &link_sr).unwrap();
        assert!(validate_explicit_miri_sysroot(&link_sr).is_err());
    }
}
