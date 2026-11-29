// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Receipt assertions, JSON/scalar fixture writers, and parallel runners.

use std::{
    fs,
    path::{Path, PathBuf},
    sync::Mutex,
    thread,
};

use anneal_testkit::{
    ExecutedRun, VerifyFailureReceipt, VerifyReceipt, VerifySuccessReceipt,
    assertions::{assert_outcome_exit, assert_rejected},
};
use serde_json::{Value, json};

use super::workspace_and_verify::{SCALAR_PROOF, SCALAR_SOURCE, SCALAR_SPEC};

/// Asserts a verified receipt exit code, schema version, and `audit.replay`.
pub fn expect_verified<'a>(
    run: &'a ExecutedRun<VerifyReceipt>,
    expected_status: &str,
    expected_replay: bool,
) -> &'a VerifySuccessReceipt {
    assert_outcome_exit(&run.process, 0).unwrap();
    let VerifyReceipt::Verified(receipt) = &run.output else {
        panic!("expected verified receipt, got {:?}", run.output);
    };
    assert_eq!(receipt.schema_version, 3, "unexpected schema_version: {receipt:?}");
    assert_eq!(receipt.status, expected_status, "unexpected status: {receipt:?}");
    assert_eq!(
        receipt.audit.get("replay").and_then(Value::as_bool),
        Some(expected_replay),
        "unexpected audit.replay in {:?}",
        receipt.audit
    );
    receipt
}

/// Asserts a failed verification receipt exit code, status, phase, and detail.
pub fn expect_failed<'a>(
    run: &'a ExecutedRun<VerifyReceipt>,
    expected_code: i32,
    expected_status: &str,
    expected_phase: Option<&str>,
    detail_substr: &str,
) -> &'a VerifyFailureReceipt {
    assert_outcome_exit(&run.process, expected_code).unwrap();
    assert_rejected(&run.output, expected_status, expected_phase, detail_substr).unwrap()
}

/// Builds a Schema 1 `verify --request` payload with separate rust/proof roots.
pub fn subcrate_request_json(
    rust_root: &Path,
    crate_root_rel: &str,
    crate_name: &str,
    proof_root: &Path,
) -> Value {
    json!({
        "schema_version": 1,
        "compilation": {
            "source_root": rust_root,
            "crate_root": crate_root_rel,
            "crate_name": crate_name,
            "edition": "2024",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": [],
            "source_files": [crate_root_rel]
        },
        "scope": { "kind": "crate" },
        "proof": {
            "source_root": proof_root,
            "sources": [
                { "module": "Spec", "path": "Spec.lean", "role": "specification" },
                { "module": "Proof", "path": "Proof.lean", "role": "proof" }
            ]
        }
    })
}

/// Writes `value` as pretty JSON to `path` and returns `path`.
pub fn write_json_file(path: &Path, value: &Value) -> PathBuf {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create parent dir");
    }
    fs::write(path, serde_json::to_vec_pretty(value).expect("serialize JSON"))
        .expect("write JSON file");
    path.to_path_buf()
}

/// Materializes `rust/` and `lean/` baseline files and returns the request.
pub fn write_scalar_baseline(work_dir: &Path) -> Value {
    let rust = work_dir.join("rust");
    let lean = work_dir.join("lean");
    fs::create_dir_all(&rust).expect("create rust dir");
    fs::create_dir_all(&lean).expect("create lean dir");
    fs::write(rust.join("lib.rs"), SCALAR_SOURCE).expect("write scalar lib.rs");
    fs::write(lean.join("Spec.lean"), SCALAR_SPEC).expect("write scalar Spec.lean");
    fs::write(lean.join("Proof.lean"), SCALAR_PROOF).expect("write scalar Proof.lean");
    fs::write(lean.join("Proof.olean"), b"not a Lean object file").expect("write spoof olean");
    subcrate_request_json(&rust, "lib.rs", "scalar", &lean)
}

/// Returns a sorted list of immediate child paths in `dir`.
pub fn sorted_dir_entries(dir: &Path) -> Vec<PathBuf> {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("read_dir {}: {e}", dir.display()))
        .map(|res| res.expect("dir entry").path())
        .collect();
    entries.sort();
    entries
}

/// Executes `items` concurrently using `max_workers` threads and returns
/// results in the original order.
pub fn run_parallel<T, R, F>(items: Vec<T>, max_workers: usize, f: F) -> Vec<R>
where
    T: Send,
    R: Send,
    F: Fn(T) -> R + Sync,
{
    let total = items.len();
    if total == 0 {
        return Vec::new();
    }
    let workers = max_workers.max(1).min(total);
    let queue: Mutex<Vec<Option<T>>> = Mutex::new(items.into_iter().map(Some).collect());
    let next_idx = Mutex::new(0usize);
    let results: Mutex<Vec<Option<R>>> = Mutex::new((0..total).map(|_| None).collect());

    thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let (idx, item) = {
                    let mut idx_guard = next_idx.lock().unwrap();
                    let cur = *idx_guard;
                    if cur >= total {
                        return;
                    }
                    *idx_guard += 1;
                    drop(idx_guard);
                    let mut q = queue.lock().unwrap();
                    let item = q[cur].take().expect("item taken once");
                    (cur, item)
                };
                let out = f(item);
                let mut res_guard = results.lock().unwrap();
                res_guard[idx] = Some(out);
            });
        }
    });

    results
        .into_inner()
        .unwrap()
        .into_iter()
        .map(|slot| slot.expect("every work item produced a result"))
        .collect()
}

#[test]
fn fixtures_and_sorted_entries_round_trip() {
    let tmp = tempfile::tempdir().unwrap();
    let req = subcrate_request_json(Path::new("/r"), "lib.rs", "demo", Path::new("/p"));
    assert_eq!(req["schema_version"], 1);
    assert_eq!(req["compilation"]["crate_name"], "demo");
    assert_eq!(req["scope"]["kind"], "crate");
    assert_eq!(req["proof"]["sources"][1]["role"], "proof");

    let nested = tmp.path().join("a/b/req.json");
    assert_eq!(write_json_file(&nested, &req), nested);
    let raw = fs::read_to_string(&nested).unwrap();
    assert!(raw.contains('\n') && serde_json::from_str::<Value>(&raw).unwrap() == req);

    let base_dir = tmp.path().join("scalar_base");
    let base_req = write_scalar_baseline(&base_dir);
    assert_eq!(base_req["compilation"]["crate_name"], "scalar");
    assert_eq!(fs::read_to_string(base_dir.join("rust/lib.rs")).unwrap(), SCALAR_SOURCE);
    assert_eq!(fs::read_to_string(base_dir.join("lean/Spec.lean")).unwrap(), SCALAR_SPEC);
    assert_eq!(fs::read_to_string(base_dir.join("lean/Proof.lean")).unwrap(), SCALAR_PROOF);
    assert_eq!(fs::read(base_dir.join("lean/Proof.olean")).unwrap(), b"not a Lean object file");

    let dir = tmp.path().join("entries");
    fs::create_dir_all(&dir).unwrap();
    for name in ["z.txt", "a.txt", "m.txt"] {
        fs::write(dir.join(name), name).unwrap();
    }
    assert_eq!(sorted_dir_entries(&dir), ["a.txt", "m.txt", "z.txt"].map(|n| dir.join(n)));
}

#[test]
fn run_parallel_preserves_order_across_workers() {
    assert!(run_parallel(Vec::<usize>::new(), 0, |x| x).is_empty());
    assert_eq!(run_parallel(vec![10, 20, 30], 0, |x| x + 1), [11, 21, 31]);
    let out = run_parallel(vec![(0, 12u64), (1, 1), (2, 8), (3, 0), (4, 4)], 4, |(i, ms)| {
        thread::sleep(std::time::Duration::from_millis(ms));
        i * 2
    });
    assert_eq!(out, [0, 2, 4, 6, 8]);
}

#[cfg(unix)]
#[test]
fn expect_verified_and_expect_failed_enforce_contracts() {
    use std::os::unix::process::ExitStatusExt as _;

    use anneal_testkit::process::{Invocation, ProcessOutcome, Termination};

    let mk_run = |code: i32, output: VerifyReceipt| ExecutedRun {
        output,
        process: ProcessOutcome {
            invocation: Invocation::new("/bin/true", &[]),
            working_directory: PathBuf::from("/"),
            log_dir: PathBuf::from("/tmp"),
            termination: Termination::Exited(std::process::ExitStatus::from_raw(code << 8)),
            stdout: Vec::new(),
            stderr: Vec::new(),
        },
    };
    let ok_json = json!({
        "schema_version": 3, "status": "crate_verified", "taint_reasons": [],
        "elaboration_sandbox": null, "experimental": false, "candidate_features": [],
        "request_sha256": "a", "capture_sha256": "b", "capture_binary_sha256": "c",
        "toolchain_identity": {}, "model_manifest_sha256": "d",
        "specification_manifest_sha256": "e", "correspondence_provenance": {},
        "scope": {}, "selected": {}, "census": {}, "sources": {}, "configuration": {},
        "audit": { "replay": true },
        "timing_ms": { "capture": 1, "proof_and_audit": 2, "total": 3 },
        "assumptions": [], "deferred": []
    });
    let parse =
        |v: &Value| VerifyReceipt::from_json_slice(&serde_json::to_vec(v).unwrap()).unwrap();
    let ok_run = mk_run(0, parse(&ok_json));
    assert_eq!(expect_verified(&ok_run, "crate_verified", true).status, "crate_verified");

    let mut bad_schema = ok_json.clone();
    bad_schema["schema_version"] = json!(2);
    let bad_schema_run = mk_run(0, parse(&bad_schema));
    let bad_code_run = mk_run(1, parse(&ok_json));
    let fail_json = json!({
        "schema_version": 3, "taint_reasons": [], "status": "unsupported",
        "phase": "proof", "detail": "bad proof step"
    });
    let fail_run = mk_run(2, parse(&fail_json));
    assert_eq!(expect_failed(&fail_run, 2, "unsupported", Some("proof"), "bad").phase, "proof");
    let panics = |f: &dyn Fn()| std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).is_err();
    for (run, st, rep) in [
        (&bad_code_run, "crate_verified", true),
        (&ok_run, "other", true),
        (&ok_run, "crate_verified", false),
        (&bad_schema_run, "crate_verified", true),
        (&fail_run, "crate_verified", true),
    ] {
        assert!(panics(&|| {
            let _ = expect_verified(run, st, rep);
        }));
    }
    for (c, st, ph, sub) in [
        (3, "unsupported", Some("proof"), "bad"),
        (2, "proof_failed", Some("proof"), "bad"),
        (2, "unsupported", Some("capture"), "bad"),
        (2, "unsupported", Some("proof"), "nope"),
    ] {
        assert!(panics(&|| {
            let _ = expect_failed(&fail_run, c, st, ph, sub);
        }));
    }
}
