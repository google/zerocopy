// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Step 7 (part 2): populated `--prebuilt-dir` bundle hits without
//! writing to a fresh `--olean-cache-dir`.

use super::*;

/// Builds a real populated `--prebuilt-dir` bundle from `populated_cache`
/// and verifies zero bundled modules compile into a fresh cache.
pub(super) fn check_populated_prebuilt_bundle(
    staged: &anneal_testkit::StagedWorkspace,
    proof_dir: &Path,
    manifest_path: &Path,
    plan_path: &Path,
    populated_cache: &Path,
) {
    // Build a real populated `--prebuilt-dir` bundle containing the bundled
    // `Trusted.*`, `Anneal.*`, and inspector entries from `populated_cache`
    // (excluding crate-local `Captured`/`Proof` shards that have pre-edit and
    // post-edit versions), and verify against a fresh empty `--olean-cache-dir`
    // that none of the bundle's modules are recompiled or written to disk.
    let populated_bundle = staged.root_dir().join("prebuilt-populated");
    fs::create_dir_all(&populated_bundle).unwrap();
    let mut bundle_entries = Vec::new();
    let mut bundled_keys = std::collections::BTreeSet::new();
    let v2_root = populated_cache.join("v2");
    let mut entry_dirs: Vec<PathBuf> = fs::read_dir(&v2_root)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.join("metadata.json").is_file())
        .collect();
    entry_dirs.sort();
    for entry_dir in entry_dirs {
        let key_name = entry_dir.file_name().unwrap().to_string_lossy().into_owned();
        let meta: serde_json::Value =
            serde_json::from_slice(&fs::read(entry_dir.join("metadata.json")).unwrap()).unwrap();
        let kind = meta["input"]["kind"].as_str().unwrap();
        let module = meta["input"]["module"].as_str().unwrap();
        let is_bundled = kind == "inspector"
            || module == "Trusted"
            || module.starts_with("Trusted.")
            || module == "Anneal"
            || module.starts_with("Anneal.");
        if !is_bundled {
            continue;
        }
        bundled_keys.insert(key_name.clone());
        let mut entry_obj = meta["input"].as_object().unwrap().clone();
        let mut new_parts = Vec::new();
        for part in meta["parts"].as_array().unwrap() {
            let rel_src = part["path"].as_str().unwrap();
            let rel_dst = format!("{key_name}/{rel_src}");
            let dst = populated_bundle.join(&rel_dst);
            fs::create_dir_all(dst.parent().unwrap()).unwrap();
            fs::copy(entry_dir.join(rel_src), &dst).unwrap();
            new_parts.push(json!({
                "suffix": part["suffix"],
                "path": rel_dst,
                "sha256": part["sha256"],
            }));
        }
        entry_obj.insert("parts".to_owned(), serde_json::Value::Array(new_parts));
        bundle_entries.push(serde_json::Value::Object(entry_obj));
    }
    assert!(
        bundle_entries.iter().any(|e| e["kind"] == "inspector"),
        "expected inspector entry in populated bundle: {bundle_entries:?}"
    );
    fs::write(
        populated_bundle.join("manifest.json"),
        serde_json::to_vec(&json!({
            "schema_version": 2,
            "entries": bundle_entries,
        }))
        .unwrap(),
    )
    .unwrap();
    let fresh_cache = staged.root_dir().join("fresh-olean-cache");
    let populated_inv = with_host_cargo_env(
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
            fresh_cache.as_os_str(),
            OsStr::new("--prebuilt-dir"),
            populated_bundle.as_os_str(),
        ]),
    );
    let populated_run = run_verify_inv(staged, &populated_inv);
    expect_verified(&populated_run, "crate_verified", true);
    let fresh_v2 = fresh_cache.join("v2");
    for key in &bundled_keys {
        assert!(
            !fresh_v2.join(key).exists(),
            "bundled entry {key} must hit --prebuilt-dir rather than compiling into fresh disk cache"
        );
    }
}
struct Pop(anneal_testkit::StagedWorkspace, PathBuf, PathBuf, PathBuf, PathBuf);

impl Pop {
    fn warm(prefix: &str) -> (Self, Vec<Value>) {
        let st = anneal_testkit::WorkspaceBuilder::new(prefix, std::time::Duration::from_secs(600))
            .unwrap()
            .stage()
            .unwrap();
        let (cr, pd, r) = (st.work_dir().join("c"), st.work_dir().join("p"), st.root_dir());
        let (warm, pb, ep, m) = (r.join("warm"), r.join("pb"), r.join("ep"), cr.join("Cargo.toml"));
        for d in [cr.join("src"), pd.clone(), ep.clone(), pb.clone()] {
            fs::create_dir_all(d).unwrap();
        }
        fs::write(ep.join("manifest.json"), br#"{"schema_version":2,"entries":[]}"#).unwrap();
        fs::write(&m, "[package]\nname = \"p\"\nversion = \"0.1.0\"\nedition = \"2024\"\n")
            .unwrap();
        fs::write(cr.join("src/lib.rs"), "pub fn f() -> u64 { 0 }\n").unwrap();
        let sp = "@[expose] public section\nnamespace Spec\nopen Trusted.MirAst Trusted.MirSemantics\ndef specs : Specs where\n  safety := fun _ _ => True\n  property := fun _ => True\nend Spec\nend";
        let pr = "namespace Proof\nopen Trusted.MirAst Trusted.MirSemantics Anneal.MirWp\nprivate theorem wf (h : execProg (entryProgForBody Captured.program 0) 2 { args := [] } (fun _ => True)) : WellFormed (entryProgForBody Captured.program 0) { args := [] } := (wellFormed_and_spec_of_wp _ _ 2 _ (wpProg_of_execProg h)).1.1\npublic theorem verify : Expected.claim := by\n  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, True.intro⟩\n  intro id body found\n  match id with\n  | 0 => have h := Option.some.inj found; subst body; refine ⟨found, rfl, fun a v _ => ?_⟩; cases a with | nil => exact wf trivial | cons _ _ => cases v\n  | _ + 1 => cases found\nend Proof";
        let s = lean_module_source("public import Trusted.MirSemantics", sp);
        let p = lean_module_source("public import Expected\nimport Anneal.MirWp", pr);
        fs::write(pd.join("Spec.lean"), s)
            .and_then(|()| fs::write(pd.join("Proof.lean"), p))
            .unwrap();
        let ctx = Self(st, m, pd, warm.clone(), pb.clone());
        ctx.ok(Some(&warm), Some(&ep), false);
        let mut entries = Vec::new();
        for d in fs::read_dir(warm.join("v2")).unwrap().flatten() {
            let Ok(raw) = fs::read(d.path().join("metadata.json")) else { continue };
            let meta: Value = serde_json::from_slice(&raw).unwrap();
            let md = meta["input"]["module"].as_str().unwrap();
            if meta["input"]["kind"] != "inspector"
                && !md.starts_with("Trusted")
                && !md.starts_with("Anneal")
            {
                continue;
            }
            let key = d.file_name().to_string_lossy().into_owned();
            fs::create_dir_all(pb.join(&key)).unwrap();
            let mut parts = Vec::new();
            for pt in meta["parts"].as_array().unwrap() {
                let s = pt["path"].as_str().unwrap();
                let dst = format!("{key}/{s}");
                fs::copy(d.path().join(s), pb.join(&dst)).unwrap();
                parts.push(json!({"suffix": pt["suffix"], "path": dst, "sha256": pt["sha256"]}));
            }
            let mut e = meta["input"].as_object().unwrap().clone();
            e.insert("parts".into(), Value::Array(parts));
            entries.push(Value::Object(e));
        }
        ctx.write(&entries);
        (ctx, entries)
    }

    fn write(&self, entries: &[Value]) {
        let b = serde_json::to_vec(&json!({"schema_version": 2, "entries": entries})).unwrap();
        fs::write(self.4.join("manifest.json"), b).unwrap();
    }

    fn inv(&self, cache: Option<&Path>, pb: Option<&Path>, nr: bool) -> Invocation {
        let mut inv = verify_invocation(&[])
            .arg("--manifest-path")
            .arg(&self.1)
            .arg("--proof-dir")
            .arg(&self.2)
            .arg("--prebuilt-dir")
            .arg(pb.unwrap_or(&self.4));
        if nr {
            inv = inv.arg("--no-rebuild-bundled");
        }
        if let Some(c) = cache {
            inv = inv.arg("--olean-cache-dir").arg(c);
        }
        inv = with_host_cargo_env(&self.0, inv);
        if cache.is_none() {
            inv = inv.env("HOME", "").env("XDG_CACHE_HOME", "");
        }
        inv
    }

    fn ok(&self, cache: Option<&Path>, pb: Option<&Path>, nr: bool) {
        let r = run_verify_inv(&self.0, &self.inv(cache, pb, nr));
        expect_verified(&r, "crate_verified", true);
    }

    fn fail(&self, cache: &Path, nr: bool, msg: &str) {
        let r = run_verify_inv(&self.0, &self.inv(Some(cache), None, nr));
        expect_failed(&r, 2, "tool_failed", Some("audit"), msg);
    }
}

fn chmod(p: &Path, m: &str) {
    assert!(std::process::Command::new("chmod").args(["-R", m]).arg(p).status().unwrap().success());
}

#[test]
fn populated_prebuilt_supports_readonly_no_cache_and_precedes_disk() {
    let (ctx, entries) = Pop::warm("anneal-pop-ro-");
    chmod(&ctx.4, "a-w");
    ctx.ok(None, None, true);
    chmod(&ctx.4, "u+w");
    let mir = entries.iter().find(|e| e["module"] == "Anneal.MirWp").unwrap()["parts"][0]["path"]
        .as_str()
        .unwrap();
    let p = ctx.3.join("v2").join(mir);
    fs::remove_file(&p).and_then(|()| fs::write(&p, b"poison")).unwrap();
    ctx.ok(Some(&ctx.3), None, true);
    ctx.write(&entries.into_iter().filter(|e| e["module"] != "Anneal.MirWp").collect::<Vec<_>>());
    ctx.fail(&ctx.0.root_dir().join("empty"), true, "--no-rebuild-bundled");
}

#[test]
fn rejects_tampered_or_mismatched_bundled_modules_in_populated_prebuilt() {
    let (ctx, orig) = Pop::warm("anneal-pop-mod-");
    let fresh = ctx.0.root_dir().join("fresh");
    let idx = orig.iter().position(|e| e["module"] == "Trusted.MirSemantics").unwrap();
    let rel = orig[idx]["parts"][0]["path"].as_str().unwrap().to_owned();
    let abs = ctx.4.join(&rel);
    let saved = fs::read(&abs).unwrap();
    fs::remove_file(&abs).unwrap();
    ctx.fail(&fresh, false, "missing cached file");
    fs::write(&abs, b"corrupt-bundled").unwrap();
    ctx.fail(&fresh, false, "SHA-256 mismatch");
    let mut eh = orig.clone();
    eh[idx]["parts"][0]["sha256"] = json!(anneal_testkit::sha256_hex(b"corrupt-bundled"));
    ctx.write(&eh);
    ctx.fail(&fresh, false, "expected v2 magic");
    fs::write(&abs, &saved).unwrap();
    std::os::unix::fs::symlink(abs.parent().unwrap(), ctx.4.join("symdir")).unwrap();
    let mut esym = orig.clone();
    esym[idx]["parts"][0]["path"] = json!(format!("symdir/{}", rel.rsplit('/').next().unwrap()));
    ctx.write(&esym);
    ctx.fail(&fresh, false, "refusing symlink in cache path");
    for tweak in [
        (|e: &mut Value| e["flags"].as_array_mut().unwrap().push(json!("--extra")))
            as fn(&mut Value),
        |e| e["imports"].as_array_mut().unwrap().clear(),
        |e| e["is_module"] = json!(!e["is_module"].as_bool().unwrap()),
    ] {
        let mut es = orig.clone();
        tweak(&mut es[idx]);
        ctx.write(&es);
        ctx.fail(&fresh, false, "different inputs");
    }
    let mut dup = orig.clone();
    let mut bad = orig[idx].clone();
    bad["flags"].as_array_mut().unwrap().push(json!("--dup"));
    dup.push(bad);
    ctx.write(&dup);
    ctx.fail(&fresh, false, "different inputs");
}
