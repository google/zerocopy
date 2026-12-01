// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Steps 3 and 4 of the cyclic sharded crate test: the first cold sharded
//! verification, `inspect --verify-artifacts` checks, and shadow rejection.

use super::*;

/// The inputs from steps 1 and 2 that steps 3 and 4 read.
pub(super) struct Steps<'a> {
    pub(super) staged: &'a anneal_testkit::StagedWorkspace,
    pub(super) cli: &'a Path,
    pub(super) work: &'a Path,
    pub(super) proof_dir: &'a Path,
    pub(super) cache_dir: &'a Path,
    pub(super) plan_path: &'a Path,
    pub(super) manifest_path: &'a Path,
}

pub(super) fn run_first_sharded_verify_and_inspect_checks(
    Steps { staged, cli, work, proof_dir, cache_dir, plan_path, manifest_path }: Steps<'_>,
) -> (PathBuf, BTreeMap<PathBuf, std::time::SystemTime>) {
    // 3. First full sharded verification (`XDG_CACHE_HOME` cold) with retained
    //    artifacts, then verify the live sharded receipt and retained tree
    //    via `cargo anneal inspect --verify-artifacts --unknown-fields=deny`.
    let artifacts_dir = work.join("retained-artifacts");
    let first_verify = with_host_cargo_env(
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
            OsStr::new("--artifacts"),
            artifacts_dir.as_os_str(),
        ]),
    )
    .env("XDG_CACHE_HOME", cache_dir);
    let verify_run = run_verify_inv(staged, &first_verify);
    let ok = expect_verified(&verify_run, "crate_verified", true);
    let shards_val = ok.shards.as_ref().expect("shards metadata in receipt");
    assert_eq!(shards_val["total_bodies"], json!(24), "{shards_val}");
    assert_eq!(shards_val["is_lean_module"], json!(true), "{shards_val}");
    assert!(ok.capture_shards_sha256.is_some());

    let first_receipt_path = work.join("first_receipt.json");
    fs::write(&first_receipt_path, &verify_run.process.stdout).unwrap();
    for fmt in ["human", "ledger", "markdown", "json"] {
        let inspect_out = Command::new(cli)
            .args([
                "inspect",
                first_receipt_path.to_str().unwrap(),
                "--verify-artifacts",
                artifacts_dir.to_str().unwrap(),
                "--require-exact-artifacts",
                "--unknown-fields",
                "deny",
                "--format",
                fmt,
                "--color",
                "never",
            ])
            .output()
            .expect("run cargo anneal inspect on sharded receipt");
        assert!(
            inspect_out.status.success(),
            "sharded inspect ({fmt}) failed: code={:?}\nstdout={}\nstderr={}",
            inspect_out.status.code(),
            String::from_utf8_lossy(&inspect_out.stdout),
            String::from_utf8_lossy(&inspect_out.stderr)
        );
    }
    // Tampering retained `generated/Proof/IdTree.lean` or
    // `capture/capture_shards.json` must fail `inspect --verify-artifacts`.
    let id_tree_path = artifacts_dir.join("generated/Proof/IdTree.lean");
    let orig_id_tree = fs::read(&id_tree_path).unwrap();
    fs::write(&id_tree_path, b"-- tampered\n").unwrap();
    let bad_id_tree = Command::new(cli)
        .args([
            "inspect",
            first_receipt_path.to_str().unwrap(),
            "--verify-artifacts",
            artifacts_dir.to_str().unwrap(),
            "--unknown-fields",
            "deny",
        ])
        .output()
        .expect("run inspect with tampered Proof.IdTree");
    assert_eq!(bad_id_tree.status.code(), Some(1));
    fs::write(&id_tree_path, &orig_id_tree).unwrap();

    let shards_json_path = artifacts_dir.join("capture/capture_shards.json");
    let orig_shards_json = fs::read(&shards_json_path).unwrap();
    fs::write(&shards_json_path, b"{\"tampered\":true}").unwrap();
    let bad_shards_json = Command::new(cli)
        .args([
            "inspect",
            first_receipt_path.to_str().unwrap(),
            "--verify-artifacts",
            artifacts_dir.to_str().unwrap(),
            "--unknown-fields",
            "deny",
        ])
        .output()
        .expect("run inspect with tampered capture_shards.json");
    assert_eq!(bad_shards_json.status.code(), Some(1));
    fs::write(&shards_json_path, &orig_shards_json).unwrap();

    let mut cache_before = BTreeMap::new();
    collect_oleans(cache_dir, &mut cache_before);
    assert!(!cache_before.is_empty(), "expected target shards in OleanCache");

    // 4. Reject authored `Proof.IdTree` shadow when sharding is active.
    let authored_id_tree = proof_dir.join("Proof/IdTree.lean");
    fs::write(&authored_id_tree, "-- shadow\n").unwrap();
    let shadow_inv = with_host_cargo_env(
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
        ]),
    )
    .env("XDG_CACHE_HOME", cache_dir);
    let shadow_run = run_verify_inv(staged, &shadow_inv);
    expect_failed(&shadow_run, 1, "unsupported", Some("proof"), "reserved proof module");
    fs::remove_file(&authored_id_tree).unwrap();

    (first_receipt_path, cache_before)
}

#[test]
fn sharded_inspect_verify_artifacts_and_containment_gates() {
    use std::os::unix::fs::symlink;
    let (t, hx) = (crate::helpers::workspace_tools(), crate::helpers::sha256_hex);
    let bin = t.cli.as_deref().unwrap();
    let cli = |args: &[&str], rc: i32, pat: &str| {
        let o = std::process::Command::new(bin).args(args).output().unwrap();
        let s =
            format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
        assert_eq!((o.status.code(), s.contains(pat)), (Some(rc), true), "{args:?}: {s}");
    };
    let tmp = tempfile::tempdir().unwrap();
    let (d, art) = (tmp.path(), tmp.path().join("art"));
    let wf = |p: &Path, b: &[u8]| {
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(p, b).unwrap();
        hx(b)
    };
    let leans: Vec<_> = "anneal/trusted/lean/Trusted/MirSemantics.lean,authored/Spec.lean,authored/Proof.lean,capture/Captured.lean,generated/Expected.lean,capture/Captured/Shard_000.lean,authored/Proof/Shard_000.lean,capture/Captured/Shard_001.lean,authored/Proof/Shard_001.lean,generated/Proof/IdTree.lean".split(',').collect();
    let lh: Vec<_> =
        leans.iter().map(|r| wf(&art.join(r), format!("-- {r}\n").as_bytes())).collect();
    let mf_s = format!(
        r#"{{"schema_version":1,"scope":"crate","total_bodies":2,"total_sccs":2,"cyclic_sccs":0,"total_shards":2,"is_lean_module":true,"id_tree_sha256":"{}","shards":[{{"shard_idx":0,"capture_module":"Captured.Shard_000","proof_module":"Proof.Shard_000","capture_sha256":"{}","num_bodies":1,"ast_nodes":4,"has_cycle":false,"oversized_scc":false,"scc_ids":[0],"callee_shards":[],"global_def_id_range":[0,0],"identities":["demo::a"]}},{{"shard_idx":1,"capture_module":"Captured.Shard_001","proof_module":"Proof.Shard_001","capture_sha256":"{}","num_bodies":1,"ast_nodes":4,"has_cycle":false,"oversized_scc":false,"scc_ids":[1],"callee_shards":[0],"global_def_id_range":[1,1],"identities":["demo::b"]}}]}}"#,
        lh[9], lh[5], lh[7]
    );
    let msh = wf(&art.join("capture/capture_shards.json"), mf_s.as_bytes());
    let mut receipt: Value = serde_json::from_str(&format!(
        r#"{{"schema_version":3,"status":"crate_verified","taint_reasons":[],"elaboration_sandbox":"linux_bwrap","experimental":false,"candidate_features":[],"request_sha256":"{r0}","capture_sha256":"{r2}","capture_binary_sha256":"{e}","model_manifest_sha256":"{c}","specification_manifest_sha256":"{sm}","toolchain_identity":{{"sha256_locked":["Trusted.MirAst"],"sha256_recorded":[],"unhashed":[]}},"correspondence_provenance":{{"schema_version":1,"upstream_repository":"https://example.invalid/m","upstream_commit":"a","upstream_lean_toolchain":"v4","build_lean_toolchain":"v4","upstream_pin_sha256":"{f}","sysroot_foundation_manifest_sha256":"{f}","minirust_upstream":{{"upstream_repository":"https://example.invalid/r","upstream_commit":"b","upstream_pin_sha256":"{f}","tarball_sha256":"{f}","manifest_sha256":"{f}","file_count":1,"files":{{"R":"{f}"}}}}}},"scope":{{"kind":"crate"}},"selected":[{{"def_id":1,"path":"demo::a","body_index":0}},{{"def_id":2,"path":"demo::b","body_index":1}}],"census":[{{"def_id":1,"path":"demo::a","kind":"fn","has_body":true,"selected":true,"required":true}},{{"def_id":2,"path":"demo::b","kind":"fn","has_body":true,"selected":true,"required":true}}],"sources":[{{"relative_path":"src/lib.rs","sha256":"{r1}"}}],"configuration":{{"crate_name":"demo","crate_type":"rlib","panic":"unwind","edition":"2024","target":"x86_64-unknown-linux-gnu"}},"timing_ms":{{"capture":1,"proof_and_audit":2,"total":3}},"assumptions":[],"deferred":[],"spec_warnings":[],"capture_shards_sha256":"{msh}","shards":{mf_s},"audit":{{"theorem":"Spec.ok","canonicalRoot":"Trusted.MirSemantics.CrateTheorem","subject":"Captured.a","specification":"Spec.ok","expected":"Trusted.MirSemantics.CrateTheorem","graph":{{"nodes":[]}},"axioms":["propext"],"sorryDeclarations":[],"replay":true,"exactType":true,"replayedDeclarations":2,"checkedAlternateProofs":0,"auditMode":"strict","kernelsPassed":["lean4"],"kernelsSkipped":[],"paranoidQuorum":false,"subjectClosure":[{{"name":"Captured.a","module":"Captured"}}],"modelClosure":[{{"name":"Trusted.MirSemantics.CrateTheorem","module":"Trusted.MirSemantics"}}],"specificationClosure":[{{"name":"Spec.ok","module":"Spec"}}],"sources":[{{"module":"Trusted.MirSemantics","role":"model","sourceSha256":"{l0}"}},{{"module":"Captured","role":"capture","sourceSha256":"{l3}"}},{{"module":"Spec","role":"specification","sourceSha256":"{l1}"}},{{"module":"Proof","role":"proof","sourceSha256":"{l2}"}},{{"module":"Expected","role":"expected","sourceSha256":"{l4}"}},{{"module":"Captured.Shard_000","role":"capture","sourceSha256":"{l5}"}},{{"module":"Captured.Shard_001","role":"capture","sourceSha256":"{l7}"}},{{"module":"Proof.IdTree","role":"proof","sourceSha256":"{l9}"}},{{"module":"Proof.Shard_000","role":"proof","sourceSha256":"{l6}"}},{{"module":"Proof.Shard_001","role":"proof","sourceSha256":"{l8}"}}],"bindings":{{"requestSha256":"{r0}","captureSha256":"{r2}","modelManifestSha256":"{c}","specificationManifestSha256":"{sm}"}}}}}}"#,
        r0 = wf(&art.join("request.json"), br#"{"schema_version":1}"#),
        r1 = wf(&art.join("rust/src/lib.rs"), b"pub fn a() {}\n"),
        r2 = wf(&art.join("capture/capture.json"), br#"{"schema_version":1,"crate_name":"demo"}"#),
        l0 = lh[0], l1 = lh[1], l2 = lh[2], l3 = lh[3], l4 = lh[4], l5 = lh[5], l6 = lh[6],
        l7 = lh[7], l8 = lh[8], l9 = lh[9], f = "f".repeat(64), e = "e".repeat(64),
        c = "c".repeat(64), sm = hx(&serde_json::to_vec_pretty(&[("Spec", lh[1].as_str())]).unwrap()),
    )).unwrap();
    fs::write(art.join("result.json"), serde_json::to_vec(&receipt).unwrap()).unwrap();
    receipt["artifacts"] = json!(art.to_str().unwrap());
    let (rp, sym_root) = (d.join("r.json"), d.join("sym_art"));
    let (rs, ad) = (rp.to_str().unwrap(), art.to_str().unwrap());
    let (fv, re, uf) = ("--verify-artifacts", "--require-exact-artifacts", "--unknown-fields");
    let wp = |v: &Value| fs::write(&rp, serde_json::to_vec(v).unwrap()).unwrap();
    let va = |rc, pat: &str| cli(&["inspect", rs, fv, ad, re, uf, "deny"], rc, pat);
    wp(&receipt);
    cli(&["inspect", rs, fv, ad, re, uf, "deny", "--format", "json"], 0, "\"checked_files\": 15");
    let idl = format!("shards.id_tree_sha256={}\n", lh[9]);
    cli(&["inspect", rs, fv, ad, re, uf, "deny", "--format", "ledger"], 0, &idl);
    let mut unk = receipt.clone();
    unk["shards"]["shards"][0]["extra_flag"] = json!(true);
    wp(&unk);
    cli(&["inspect", rs, uf, "deny"], 2, "/shards/shards/0/extra_flag");
    cli(&["inspect", rs], 1, "unverified extensions");
    cli(&["inspect", rs, "--passive"], 0, "crate_verified");
    let chk_m = |m: fn(&mut Value), pat: &str| {
        let mut r = receipt.clone();
        m(&mut r);
        wp(&r);
        va(1, pat);
    };
    chk_m(|r| drop(r.as_object_mut().unwrap().remove("capture_shards_sha256")), "capture_shards");
    chk_m(|r| r["shards"]["is_lean_module"] = json!(false), "is_lean_module");
    chk_m(|r| r["shards"]["scope"] = json!("unit"), "shards.scope");
    chk_m(|r| r["shards"]["shards"][0]["callee_shards"] = json!([0]), "non-earlier shard");
    chk_m(|r| r["shards"]["id_tree_sha256"] = json!("0".repeat(64)), "shards.id_tree_sha256");
    chk_m(|r| r["audit"]["sources"].as_array_mut().unwrap().truncate(6), "missing `Proof.IdTree`");
    wp(&receipt);
    symlink(&art, &sym_root).unwrap();
    cli(&["inspect", rs, fv, sym_root.to_str().unwrap()], 2, "non-symlink");
    let tamper = |rel: &str, bad: &[u8], pat: &str| {
        let p = art.join(rel);
        let orig = fs::read(&p).unwrap();
        fs::write(&p, bad).unwrap();
        va(1, pat);
        fs::write(&p, orig).unwrap();
    };
    tamper("result.json", br#"{"schema_version":3,"timing_ms":{"total":99}}"#, "result.json");
    tamper("request.json", b"{}", "request.json");
    tamper("capture/capture.json", b"{}", "capture/capture.json");
    tamper("capture/Captured/Shard_001.lean", b"-- x", "Shard_001.lean");
    tamper("authored/Proof/Shard_000.lean", b"-- x", "Shard_000.lean");
    tamper("authored/Spec.lean", b"-- x", "specification manifest SHA-256");
    tamper("anneal/trusted/lean/Trusted/MirSemantics.lean", b"-- x", "MirSemantics.lean");
    tamper("generated/Expected.lean", b"-- x", "Expected.lean");
    let idt = art.join(leans[9]);
    fs::rename(&idt, d.join("IdTree.lean")).unwrap();
    symlink(d.join("IdTree.lean"), &idt).unwrap();
    va(1, "IdTree.lean");
    fs::remove_file(&idt).unwrap();
    fs::rename(d.join("IdTree.lean"), &idt).unwrap();
    let alt = mf_s.replace("\"ast_nodes\":4", "\"ast_nodes\":999");
    wf(&art.join("capture/capture_shards.json"), alt.as_bytes());
    receipt["capture_shards_sha256"] = json!(hx(alt.as_bytes()));
    wp(&receipt);
    va(1, "differ from");
    let cap_dir = art.join("capture/Captured");
    fs::rename(&cap_dir, d.join("cap")).unwrap();
    symlink(d.join("cap"), &cap_dir).unwrap();
    va(1, "intermediate dir");
    let staged = new_workspace("sharded-containment-gates").stage().unwrap();
    let cache_dir = staged.root_dir().join("cache");
    let olean_cache_dir = staged.root_dir().join("olean-cache");
    fs::create_dir_all(&cache_dir).unwrap();
    fs::create_dir_all(&olean_cache_dir).unwrap();
    let (mp, plan) = (d.join("c/Cargo.toml"), art.join("plan.json"));
    wf(&mp, b"[package]\nname=\"c\"\nversion=\"0.1.0\"\nedition=\"2024\"\n");
    wf(&d.join("c/src/lib.rs"), b"pub fn f() -> u32 { 0 }\n");
    wf(&plan, b"{}");
    let (ms, ds) = (mp.to_str().unwrap(), d.to_str().unwrap());
    let (ps, ss) = (plan.to_str().unwrap(), sym_root.to_str().unwrap());
    let (sp, ow) = ("--verify-shard-plan", "--overwrite-artifacts");
    let c = t.capture.as_deref().unwrap_or(bin).to_str().unwrap();
    let (l, s) = (t.lean.to_str().unwrap(), t.sysroot.to_str().unwrap());
    let ver = |extra: &[&str], pat: &str| {
        let mut a = vec!["verify", "--manifest-path", ms, "--proof-dir", ds];
        a.extend_from_slice(&["--capture", c, "--lean", l, "--sysroot", s]);
        a.extend_from_slice(extra);
        let inv = with_host_cargo_env(&staged, Invocation::new(bin, &a))
            .env("XDG_CACHE_HOME", &cache_dir)
            .env("ANNEAL_OLEAN_CACHE_DIR", &olean_cache_dir);
        let run = staged.exec(&inv).expect("execute cargo-anneal verify");
        assert_outcome_exit(&run.process, 2).unwrap();
        let out = format!(
            "{}{}",
            String::from_utf8_lossy(&run.process.stdout),
            String::from_utf8_lossy(&run.process.stderr)
        );
        assert!(out.contains(pat), "{extra:?}: {out}");
    };
    ver(&["--artifacts", ss], "already exists");
    ver(&["--artifacts", ad], "--overwrite");
    ver(&["--artifacts", ss, ow], "cannot be overwritten: it is a symlink");
    assert!(fs::symlink_metadata(&sym_root).unwrap().is_symlink());
    ver(&["--artifacts", ad, ow, sp, ps], "verification input");
    ver(&["--receipt-out", ps, sp, ps], "aliases verification input");
}
