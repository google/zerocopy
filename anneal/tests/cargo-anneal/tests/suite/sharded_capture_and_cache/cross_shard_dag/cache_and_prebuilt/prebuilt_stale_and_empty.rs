// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Step 7 (part 1) and standalone fail-closed `--prebuilt-dir` validation
//! checks.

use std::sync::atomic::{AtomicUsize, Ordering};

use super::*;
use crate::helpers::{subcrate_request_json, write_json_file};

/// Verifies that a mismatched `--prebuilt-dir` inspector fails closed and
/// an empty `--prebuilt-dir` manifest defers to the shared cache.
pub(super) fn check_stale_and_empty_prebuilt(
    staged: &anneal_testkit::StagedWorkspace,
    proof_dir: &Path,
    manifest_path: &Path,
    plan_path: &Path,
    populated_cache: &Path,
    cache_dir: &Path,
) {
    // 7. An explicit `--prebuilt-dir` must match the run. A bundle whose
    //    `TrustedBoundary` inspector entry was built from other inputs fails
    //    verification instead of recompiling the inspector, while a bundle
    //    that lists nothing defers to the shared cache, which stays unchanged.
    let bundle = staged.root_dir().join("prebuilt");
    fs::create_dir_all(&bundle).unwrap();
    let zeros = "0".repeat(64);
    let stale_manifest = json!({
        "schema_version": 2,
        "entries": [{
            "kind": "inspector",
            "module": "TrustedBoundary",
            "lean_sha256": zeros,
            "sysroot_manifest_sha256": zeros,
            "source_sha256": zeros,
            "is_module": false,
            "flags": [],
            "imports": [],
            "parts": [{ "suffix": "olean", "path": "TrustedBoundary.olean", "sha256": zeros }]
        }]
    });
    let prebuilt_inv = || {
        with_host_cargo_env(
            staged,
            verify_invocation(&[
                OsStr::new("--manifest-path"),
                manifest_path.as_os_str(),
                OsStr::new("--proof-dir"),
                proof_dir.as_os_str(),
                OsStr::new("--shard-min-bodies"),
                OsStr::new("2"),
                OsStr::new("--shard-max-bodies"),
                OsStr::new("2"),
                OsStr::new("--verify-shard-plan"),
                plan_path.as_os_str(),
                OsStr::new("--olean-cache-dir"),
                populated_cache.as_os_str(),
                OsStr::new("--prebuilt-dir"),
                bundle.as_os_str(),
            ]),
        )
    };
    fs::write(bundle.join("manifest.json"), serde_json::to_vec(&stale_manifest).unwrap()).unwrap();
    let stale_run = run_verify_inv(staged, &prebuilt_inv());
    expect_failed(&stale_run, 2, "tool_failed", Some("audit"), "built from different inputs");
    fs::write(bundle.join("manifest.json"), br#"{"schema_version":2,"entries":[]}"#).unwrap();
    let empty_bundle_run = run_verify_inv(staged, &prebuilt_inv());
    expect_verified(&empty_bundle_run, "crate_verified", true);
    // On runners whose Lean toolchain ships `share/anneal/prebuilt`, steps 1-6
    // read bundled modules from that toolchain bundle rather than populating
    // `cache_dir`; `empty_bundle_run` above replaces it and warms `cache_dir`,
    // so a repeat run with the empty bundle must leave `cache_dir` untouched.
    let mut cache_after_empty = BTreeMap::new();
    collect_oleans(cache_dir, &mut cache_after_empty);
    assert!(!cache_after_empty.is_empty(), "empty bundle run must populate the shared cache");
    let empty_bundle_rerun = run_verify_inv(staged, &prebuilt_inv());
    expect_verified(&empty_bundle_rerun, "crate_verified", true);
    let mut cache_prebuilt = BTreeMap::new();
    collect_oleans(cache_dir, &mut cache_prebuilt);
    assert_eq!(
        cache_prebuilt, cache_after_empty,
        "an empty bundle must defer to the shared cache on repeat runs"
    );
}

const EMPTY_PB: &[u8] = br#"{"schema_version":2,"entries":[]}"#;
const PROBE_SENTINEL: &str = "AnnealPrebuiltProbeSentinel";

/// Builds a minimal crate and Schema 1 request whose `Proof.lean` imports an
/// unsupported sentinel module so `headers` preflight compiles/validates the
/// inspector `.olean` through `--prebuilt-dir` and then stops at
/// `target-import` without cold-compiling `Trusted.*` or `Anneal.MirWp`.
fn mini_pkg(w: &Path) -> (PathBuf, PathBuf, PathBuf) {
    let (cr, pd) = (w.join("crate"), w.join("proof"));
    fs::create_dir_all(cr.join("src")).and_then(|()| fs::create_dir_all(&pd)).unwrap();
    fs::write(
        cr.join("Cargo.toml"),
        "[package]\nname = \"p\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(cr.join("src/lib.rs"), "pub fn f() -> u64 { 0 }\n").unwrap();
    let sp = "@[expose] public section\nnamespace Spec\nopen Trusted.MirAst Trusted.MirSemantics\ndef specs : Specs where\n  safety := fun _ _ => True\n  property := fun _ => True\nend Spec\nend";
    let pr = "namespace Proof\npublic theorem verify : Expected.claim := by trivial\nend Proof";
    fs::write(pd.join("Spec.lean"), lean_module_source("public import Trusted.MirSemantics", sp))
        .unwrap();
    fs::write(
        pd.join("Proof.lean"),
        lean_module_source(&format!("public import Expected\nimport {PROBE_SENTINEL}"), pr),
    )
    .unwrap();
    let req = write_json_file(
        &w.join("request.json"),
        &subcrate_request_json(&cr, "src/lib.rs", "p", &pd),
    );
    (cr.join("Cargo.toml"), pd, req)
}

fn pbi(
    s: &anneal_testkit::StagedWorkspace,
    m: &Path,
    pd: &Path,
    c: &Path,
    pb: &Path,
) -> Invocation {
    let a = [
        OsStr::new("--manifest-path"),
        m.as_os_str(),
        OsStr::new("--proof-dir"),
        pd.as_os_str(),
        OsStr::new("--olean-cache-dir"),
        c.as_os_str(),
        OsStr::new("--prebuilt-dir"),
        pb.as_os_str(),
    ];
    with_host_cargo_env(s, verify_invocation(&a))
}

fn pbi_req(req: &Path, c: &Path, pb: &Path) -> Invocation {
    verify_invocation(&[
        OsStr::new("--request"),
        req.as_os_str(),
        OsStr::new("--olean-cache-dir"),
        c.as_os_str(),
        OsStr::new("--prebuilt-dir"),
        pb.as_os_str(),
    ])
}

fn run_bounded<T: Sync>(items: &[T], f: impl Fn(usize, &T) + Sync) {
    let workers =
        std::thread::available_parallelism().map_or(2, |n| n.get().clamp(2, 8)).min(items.len());
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let idx = next.fetch_add(1, Ordering::Relaxed);
                    let Some(item) = items.get(idx) else {
                        break;
                    };
                    f(idx, item);
                }
            });
        }
    });
}

#[test]
fn rejects_invalid_prebuilt_dir_roots_and_manifest_headers() {
    let st = new_workspace("anneal-pb-root-").stage().unwrap();
    let (m, pd, req) = mini_pkg(st.work_dir());
    let (r, c) = (st.root_dir(), st.root_dir().join("cache"));
    let run_pb = |pb: &Path, ph: &str, msg: &str| {
        let out = run_verify_inv(&st, &pbi(&st, &m, &pd, &c, pb));
        expect_failed(&out, 2, "tool_failed", Some(ph), msg).detail.clone()
    };
    let mk = |d: PathBuf, body: Option<&[u8]>| -> PathBuf {
        fs::create_dir_all(&d).unwrap();
        if let Some(b) = body {
            fs::write(d.join("manifest.json"), b).unwrap();
        }
        d
    };
    let missing_dir = run_pb(&r.join("missing"), "olean-cache", "prebuilt .olean directory");
    assert!(missing_dir.contains("does not exist"), "{missing_dir}");
    fs::write(r.join("f"), b"x").unwrap();
    run_pb(&r.join("f"), "olean-cache", "not a directory");
    let real = mk(r.join("real"), Some(EMPTY_PB));
    std::os::unix::fs::symlink(&real, r.join("sym")).unwrap();
    run_pb(&r.join("sym"), "olean-cache", "must not be a symlink");
    run_pb(
        &mk(st.work_dir().join("crate/pb"), Some(EMPTY_PB)),
        "olean-cache",
        "outside any checkout",
    );
    let missing_manifest =
        run_pb(&mk(r.join("empty"), None), "olean-cache", "prebuilt .olean manifest");
    assert!(missing_manifest.contains("does not exist"), "{missing_manifest}");
    let sm = mk(r.join("sm"), None);
    std::os::unix::fs::symlink(real.join("manifest.json"), sm.join("manifest.json")).unwrap();
    run_pb(&sm, "olean-cache", "not a regular file");
    let bad_cases: [(&[u8], &str); 3] = [
        (&b"{bad"[..], "invalid prebuilt olean manifest"),
        (br#"{"schema_version":1,"entries":[]}"#, "schema_version 1"),
        (br#"{"schema_version":2,"entries":[123]}"#, "invalid prebuilt olean manifest"),
    ];
    let bad_dirs: Vec<(PathBuf, &str)> = bad_cases
        .iter()
        .enumerate()
        .map(|(idx, (body, msg))| (mk(r.join(format!("bad-{idx}")), Some(body)), *msg))
        .collect();
    run_bounded(&bad_dirs, |_, (dir, msg)| {
        let out = run_verify_inv(&st, &pbi_req(&req, &c, dir));
        expect_failed(&out, 2, "tool_failed", Some("audit"), msg);
    });
}

struct PbCtx {
    st: anneal_testkit::StagedWorkspace,
    req: PathBuf,
    warm: PathBuf,
    src_pb: PathBuf,
}

impl PbCtx {
    /// Returns a staged context, an unmodified inspector manifest entry, and
    /// whether the positive control (`--no-rebuild-bundled` against an empty
    /// disk cache) has already passed for that entry.
    ///
    /// When the active Lean toolchain ships
    /// `share/anneal/prebuilt/manifest.json` with a matching inspector entry,
    /// reuses that prebuilt entry directly (avoiding any cold Lean
    /// compilation); otherwise warms `warm/v2` once via `PROBE_SENTINEL` so
    /// only the inspector compiles (`Trusted.*` and `Anneal.MirWp` are never
    /// compiled).
    fn warm(prefix: &str) -> (Self, Value, bool) {
        let st = new_workspace(prefix).stage().unwrap();
        let (_, _, req) = mini_pkg(st.work_dir());
        let [warm, src_pb, ep] = ["warm", "pb-src", "ep"].map(|s| st.root_dir().join(s));
        fs::create_dir_all(&src_pb).and_then(|()| fs::create_dir_all(&ep)).unwrap();
        let ctx = Self { st, req, warm, src_pb };

        if let Some(entry) = ctx.try_load_toolchain_prebuilt_inspector() {
            return (ctx, entry, true);
        }

        fs::write(ep.join("manifest.json"), EMPTY_PB).unwrap();
        let out = run_verify_inv(&ctx.st, &pbi_req(&ctx.req, &ctx.warm, &ep));
        expect_failed(
            &out,
            1,
            "proof_failed",
            Some("audit"),
            &format!("unsupported import {PROBE_SENTINEL}"),
        );
        let entry = fs::read_dir(ctx.warm.join("v2"))
            .unwrap()
            .flatten()
            .find_map(|d| {
                let meta: Value =
                    serde_json::from_slice(&fs::read(d.path().join("metadata.json")).ok()?).ok()?;
                (meta["input"]["kind"] == "inspector").then(|| {
                    for pt in meta["parts"].as_array().unwrap() {
                        let rel = pt["path"].as_str().unwrap();
                        let dst = ctx.src_pb.join(rel);
                        if let Some(parent) = dst.parent() {
                            fs::create_dir_all(parent).unwrap();
                        }
                        fs::copy(d.path().join(rel), dst).unwrap();
                    }
                    let mut e = meta["input"].as_object().unwrap().clone();
                    e.insert("parts".into(), meta["parts"].clone());
                    Value::Object(e)
                })
            })
            .unwrap();
        (ctx, entry, false)
    }

    fn try_load_toolchain_prebuilt_inspector(&self) -> Option<Value> {
        let pb_root =
            workspace_tools().lean.parent()?.parent()?.parent()?.join("share/anneal/prebuilt");
        let manifest: Value =
            serde_json::from_slice(&fs::read(pb_root.join("manifest.json")).ok()?).ok()?;
        if manifest["schema_version"].as_u64() != Some(2) {
            return None;
        }
        let entries = manifest["entries"].as_array()?;
        let sentinel_msg = format!("unsupported import {PROBE_SENTINEL}");
        for (idx, stem) in ["SpecPreflight", "TrustedBoundary"].into_iter().enumerate() {
            let Some(entry) =
                entries.iter().find(|e| e["kind"] == "inspector" && e["module"] == stem)
            else {
                continue;
            };
            let Some(parts) = entry["parts"].as_array() else {
                continue;
            };
            if parts.is_empty() {
                continue;
            }
            let mut copied = true;
            for pt in parts {
                let Some(rel) = pt["path"].as_str() else {
                    copied = false;
                    break;
                };
                let src = pb_root.join(rel);
                let dst = self.src_pb.join(rel);
                if let Some(parent) = dst.parent()
                    && fs::create_dir_all(parent).is_err()
                {
                    copied = false;
                    break;
                }
                if fs::copy(&src, &dst).is_err() {
                    copied = false;
                    break;
                }
            }
            if !copied {
                continue;
            }
            let rels: Vec<&str> = parts.iter().filter_map(|pt| pt["path"].as_str()).collect();
            let probe_pb = self.stage_case_dir(&format!("pb-tc-probe-{idx}"), entry, &rels);
            let probe_cache = self.st.root_dir().join(format!("tc-probe-cache-{idx}"));
            let inv = pbi_req(&self.req, &probe_cache, &probe_pb).arg("--no-rebuild-bundled");
            let out = run_verify_inv(&self.st, &inv);
            let accepted = assert_outcome_exit(&out.process, 1).is_ok()
                && anneal_testkit::assert_rejected(
                    &out.output,
                    "proof_failed",
                    Some("audit"),
                    &sentinel_msg,
                )
                .is_ok()
                && !probe_cache.join("v2").exists();
            if accepted {
                return Some(entry.clone());
            }
        }
        None
    }

    fn stage_case_dir(&self, name: &str, entry: &Value, link_parts: &[&str]) -> PathBuf {
        let dir = self.st.root_dir().join(name);
        fs::create_dir_all(&dir).unwrap();
        for rel in link_parts {
            let src = self.src_pb.join(rel);
            let dst = dir.join(rel);
            if let Some(parent) = dst.parent() {
                fs::create_dir_all(parent).unwrap();
            }
            if fs::hard_link(&src, &dst).is_err() {
                fs::copy(&src, &dst).unwrap();
            }
        }
        let body = serde_json::to_vec(&json!({"schema_version": 2, "entries": [entry]})).unwrap();
        fs::write(dir.join("manifest.json"), body).unwrap();
        dir
    }
}

#[test]
fn rejects_tampered_prebuilt_entry_inputs_and_part_artifacts() {
    let (ctx, orig, control_verified) = PbCtx::warm("anneal-pb-tamper-");
    let parts = orig["parts"].as_array().unwrap();
    let all_rels: Vec<&str> = parts.iter().map(|pt| pt["path"].as_str().unwrap()).collect();
    let p0 = &parts[0];
    let rel = all_rels[0];
    let zeros = "0".repeat(64);
    let flipped = !orig["is_module"].as_bool().unwrap();
    let extra_imp = json!({"module":"X","is_exported":true,"import_all":false,"is_meta":false,"part_sha256s":[],"transitive_sha256":zeros});
    let bad_p = json!({"suffix": "olean.bad", "path": p0["path"], "sha256": p0["sha256"]});
    let bad_sha = anneal_testkit::sha256_hex(b"tampered-bytes");

    enum CaseKind {
        PositiveControl { cache_dir: PathBuf },
        ExpectReject(&'static str),
    }
    struct Case {
        pb_dir: PathBuf,
        kind: CaseKind,
    }

    let mut cases = Vec::with_capacity(15);

    // Positive control: the unmodified copied prebuilt inspector entry must be
    // accepted with an empty disk cache and `--no-rebuild-bundled`, advancing
    // past prebuilt validation and header inspection to the sentinel import
    // rejection without populating the disk cache.
    if !control_verified {
        let ctrl_cache = ctx.st.root_dir().join("ctrl-cache");
        cases.push(Case {
            pb_dir: ctx.stage_case_dir("pb-ctrl", &orig, &all_rels),
            kind: CaseKind::PositiveControl { cache_dir: ctrl_cache },
        });
    }

    let mut push_mut = |name: &str, f: &dyn Fn(&mut Value), link: &[&str], msg: &'static str| {
        let mut e = orig.clone();
        f(&mut e);
        cases.push(Case {
            pb_dir: ctx.stage_case_dir(name, &e, link),
            kind: CaseKind::ExpectReject(msg),
        });
    };

    // Entry-input tamper checks (`OleanCacheKeyInput::matches_entry`).
    for (idx, field) in
        ["lean_sha256", "sysroot_manifest_sha256", "source_sha256"].into_iter().enumerate()
    {
        push_mut(
            &format!("pb-in-sha-{idx}"),
            &|e| e[field] = json!(zeros),
            &all_rels,
            "different inputs",
        );
    }
    push_mut("pb-in-mod", &|e| e["is_module"] = json!(flipped), &all_rels, "different inputs");
    push_mut(
        "pb-in-flags",
        &|e| e["flags"].as_array_mut().unwrap().push(json!("--extra")),
        &all_rels,
        "different inputs",
    );
    push_mut(
        "pb-in-imports",
        &|e| e["imports"].as_array_mut().unwrap().push(extra_imp.clone()),
        &all_rels,
        "different inputs",
    );

    // Part-artifact tamper checks (`load_validated_parts`).
    push_mut("pb-part-empty", &|e| e["parts"] = json!([]), &[], "missing primary olean part");
    push_mut(
        "pb-part-suffix",
        &|e| e["parts"].as_array_mut().unwrap().push(bad_p.clone()),
        &all_rels,
        "unsupported cached olean suffix",
    );
    for (idx, (k, v, msg)) in [
        ("sha256", "badhex", "invalid cached SHA-256"),
        ("path", "../escape.olean", "invalid relative cache part path"),
        ("path", "/abs/x.olean", "invalid relative cache part path"),
    ]
    .into_iter()
    .enumerate()
    {
        push_mut(&format!("pb-part-field-{idx}"), &|e| e["parts"][0][k] = json!(v), &all_rels, msg);
    }

    let mut sym_entry = orig.clone();
    sym_entry["parts"][0]["path"] = json!("s.olean");
    let sym_dir = ctx.stage_case_dir("pb-part-sym", &sym_entry, &[]);
    std::os::unix::fs::symlink(ctx.src_pb.join(rel), sym_dir.join("s.olean")).unwrap();
    cases.push(Case { pb_dir: sym_dir, kind: CaseKind::ExpectReject("refusing symlink") });

    let write_tampered = |dir: &Path| {
        let dst = dir.join(rel);
        if let Some(parent) = dst.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(dst, b"tampered-bytes").unwrap();
    };
    let sha_dir = ctx.stage_case_dir("pb-part-sha", &orig, &[]);
    write_tampered(&sha_dir);
    cases.push(Case { pb_dir: sha_dir, kind: CaseKind::ExpectReject("SHA-256 mismatch") });

    let mut magic_entry = orig.clone();
    magic_entry["parts"][0]["sha256"] = json!(bad_sha);
    let magic_dir = ctx.stage_case_dir("pb-part-magic", &magic_entry, &[]);
    write_tampered(&magic_dir);
    cases.push(Case { pb_dir: magic_dir, kind: CaseKind::ExpectReject("expected v2 magic") });

    let sentinel_msg = format!("unsupported import {PROBE_SENTINEL}");
    run_bounded(&cases, |_, case| match &case.kind {
        CaseKind::PositiveControl { cache_dir } => {
            let inv = pbi_req(&ctx.req, cache_dir, &case.pb_dir).arg("--no-rebuild-bundled");
            let out = run_verify_inv(&ctx.st, &inv);
            expect_failed(&out, 1, "proof_failed", Some("audit"), &sentinel_msg);
            assert!(
                !cache_dir.join("v2").exists(),
                "positive control must hit --prebuilt-dir without writing to empty disk cache"
            );
        }
        CaseKind::ExpectReject(msg) => {
            let out = run_verify_inv(&ctx.st, &pbi_req(&ctx.req, &ctx.warm, &case.pb_dir));
            expect_failed(&out, 2, "tool_failed", Some("audit"), msg);
        }
    });
}
