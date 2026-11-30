// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live `TrustedBoundary.lean --run` headers-mode check for
//! `live_lean_compiles_and_blocks_hostile_eval_in_tier1_and_tier2`, plus
//! standalone regression tests for `validate_inspector_result`,
//! `PathMapper::map_str`, read-only mounts, and fail-closed header rejections.

use super::*;

pub(super) fn run_inspector_headers_check(
    label: &str,
    runtime: &SandboxRuntime,
    lean: &Path,
    prefix: &Path,
    base: &Path,
) {
    // 3. Real `TrustedBoundary.lean --run` (`"headers"` mode) succeeds and
    //    passes Door 1 under BOTH Tier 1 and Tier 2.
    let run_insp = base.join(format!("{label}-inspector"));
    let i_in = run_insp.join("in");
    let i_out = run_insp.join("out");
    let i_tmp = run_insp.join("tmp");
    create_dir_mode(&i_in, 0o700).unwrap();
    create_dir_mode(&i_out, 0o700).unwrap();
    create_dir_mode(&i_tmp, 0o700).unwrap();
    let tb_dst = i_in.join("TrustedBoundary.lean");
    fs::copy(
        repo_root().join("trusted/audit/TrustedBoundary.lean"),
        &tb_dst,
    )
    .unwrap();
    set_mode(&tb_dst, 0o444).unwrap();
    let sample_src = i_in.join("Sample.lean");
    fs::write(&sample_src, b"prelude\ndef x : Prop := True\n").unwrap();
    set_mode(&sample_src, 0o444).unwrap();

    let i_ro = vec![MountSpec {
        host: i_in.clone(),
        child: PathBuf::from("/work/in"),
    }];
    let i_rw_out = MountSpec {
        host: i_out.clone(),
        child: PathBuf::from("/work/out"),
    };
    let i_rw_tmp = MountSpec {
        host: i_tmp.clone(),
        child: PathBuf::from("/work/tmp"),
    };
    let i_mapper = PathMapper::new(runtime, &i_ro, &i_rw_out, &i_rw_tmp);
    let req_host = i_in.join("request.json");
    let req_json = serde_json::json!({
        "mode": "headers",
        "sysroot": i_mapper.map_str(prefix).unwrap(),
        "foundation": ["Init.Prelude"],
        "sources": [["Sample", i_mapper.map_str(&sample_src).unwrap()]],
    });
    fs::write(&req_host, serde_json::to_vec(&req_json).unwrap()).unwrap();
    set_mode(&req_host, 0o444).unwrap();
    set_mode(&i_in, 0o500).unwrap();

    let res_host = i_out.join("result.json");
    let i_policy = SandboxPolicy {
        exec_bin: lean.to_path_buf(),
        args: vec![
            "-j1".to_string(),
            "-M2048".to_string(),
            "--run".to_string(),
            i_mapper.map_str(&tb_dst).unwrap(),
            i_mapper.map_str(&req_host).unwrap(),
            i_mapper.map_str(&res_host).unwrap(),
        ],
        ro_mounts: i_ro,
        rw_out: i_rw_out,
        rw_tmp: i_rw_tmp,
        child_cwd: None,
        extra_env: BTreeMap::new(),
        timeout: Duration::from_secs(120),
    };
    let i_out_res = runtime.execute(&i_policy).unwrap();
    assert!(
        i_out_res.status.success(),
        "{label} TrustedBoundary headers failed:\n{}",
        String::from_utf8_lossy(&i_out_res.stderr)
    );
    let bytes = validate_inspector_result(&i_out, "result.json")
        .unwrap()
        .expect("result.json present");
    let parsed: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(parsed["ok"], serde_json::json!(true), "{label}: {parsed}");
}

#[test]
fn inspector_result_validation_and_path_mapper_guards() {
    use std::os::unix::fs::symlink;

    use cargo_anneal::sandbox::DEFAULT_MAX_INSPECTOR_RESULT_BYTES as MAX_CAP;
    let dir = tempfile::tempdir().unwrap();
    let b = fs::canonicalize(dir.path()).unwrap();
    assert!(validate_inspector_result(&b.join("missing_out"), "result.json").is_err());

    let reg = b.join("reg.json");
    fs::write(&reg, b"{\"ok\":true}").unwrap();
    let out = b.join("out");
    fs::create_dir(&out).unwrap();
    assert_eq!(validate_inspector_result(&out, "result.json").unwrap(), None);

    let bad = |t: &str, f: &dyn Fn(&Path)| {
        let d = b.join(format!("v-{t}"));
        fs::create_dir(&d).unwrap();
        f(&d);
        assert!(validate_inspector_result(&d, "result.json").is_err(), "{t}");
    };
    bad("wrong-name", &|d| fs::write(d.join("other.json"), b"{}").unwrap());
    bad("extra", &|d| {
        assert!(
            fs::copy(&reg, d.join("result.json")).is_ok() && fs::write(d.join("z"), b"x").is_ok()
        )
    });
    bad("symlink", &|d| symlink(&reg, d.join("result.json")).unwrap());
    bad("dir", &|d| fs::create_dir(d.join("result.json")).unwrap());
    bad("hardlink", &|d| fs::hard_link(&reg, d.join("result.json")).unwrap());
    bad("oversized", &|d| {
        fs::File::create(d.join("result.json")).unwrap().set_len(MAX_CAP + 1).unwrap()
    });

    fs::copy(&reg, out.join("result.json")).unwrap();
    assert_eq!(validate_inspector_result(&out, "result.json").unwrap().unwrap(), b"{\"ok\":true}");

    let lean = fs::canonicalize(installed_lean()).unwrap();
    let prefix = lean_prefix(&lean).unwrap();
    let outside = b.join("outside");
    let ext_f = outside.join("Secret.lean");
    fs::create_dir(&outside).unwrap();
    fs::write(&ext_f, b"prelude\n").unwrap();
    for (label, rt) in [
        ("tier1", force_tier1_runtime(&lean, &prefix).unwrap()),
        ("tier2", force_tier2_runtime(&lean, &prefix).unwrap()),
    ] {
        let run = b.join(label);
        let (in_d, out_d, tmp_d) = (run.join("in"), run.join("out"), run.join("tmp"));
        [&in_d, &out_d, &tmp_d].iter().for_each(|d| create_dir_mode(d, 0o700).unwrap());
        let ok_src = in_d.join("Sample.lean");
        fs::write(&ok_src, b"prelude\n").unwrap();
        let link_in = outside.join(format!("link_{label}.lean"));
        symlink(&ok_src, &link_in).unwrap();
        let ro = vec![MountSpec { host: in_d.clone(), child: PathBuf::from("/work/in") }];
        let rw_out = MountSpec { host: out_d.clone(), child: PathBuf::from("/work/out") };
        let rw_tmp = MountSpec { host: tmp_d.clone(), child: PathBuf::from("/work/tmp") };
        let map = PathMapper::new(&rt, &ro, &rw_out, &rw_tmp);
        let ms = |p: &Path| map.map_str(p).unwrap();
        assert!(map.map_str(&ext_f).is_err(), "{label} mapped outside");
        assert!(map.map_str(&in_d.join("../missing/Nope.lean")).is_err(), "{label} parent");
        assert_eq!(ms(&link_in), ms(&ok_src));

        let probe = in_d.join("RoWrite.lean");
        let ro_target = ms(&in_d.join("pwn.txt"));
        fs::write(&probe, format!("import Init.System.IO\ndef main : IO Unit := do try IO.FS.writeFile \"{ro_target}\" \"x\"; IO.println \"LEAK\" catch _ => IO.println \"RO_OK\"\n")).unwrap();
        set_mode(&probe, 0o600).unwrap();
        let res = rt
            .execute(&SandboxPolicy {
                exec_bin: lean.clone(),
                args: vec!["--run".into(), ms(&probe)],
                ro_mounts: ro,
                rw_out,
                rw_tmp,
                child_cwd: None,
                extra_env: BTreeMap::new(),
                timeout: Duration::from_secs(60),
            })
            .unwrap();
        let stdout = String::from_utf8_lossy(&res.stdout);
        assert!(
            res.status.success() && stdout.contains("RO_OK") && !in_d.join("pwn.txt").exists(),
            "{label}: {stdout}"
        );
    }
}

/// Restores owner write/execute permissions on a temporary staging tree
/// before `TempDir` drops so `0o500`/`0o444` subtrees are removed cleanly
/// even on panic.
struct RestoreWritable<'a>(&'a Path);

impl Drop for RestoreWritable<'_> {
    fn drop(&mut self) {
        make_tree_writable(self.0);
    }
}

#[test]
fn trusted_boundary_headers_rejects_forbidden_import_and_unmapped_source() {
    let lean = fs::canonicalize(installed_lean()).unwrap();
    let prefix = lean_prefix(&lean).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(dir.path()).unwrap();
    let _writable_guard = RestoreWritable(&base);
    let outside = base.join("outside");
    let outside_src = outside.join("Secret.lean");
    create_dir_mode(&outside, 0o700).unwrap();
    fs::write(&outside_src, b"prelude\ndef secretProp : Prop := True\n").unwrap();
    set_mode(&outside_src, 0o444).unwrap();

    for (label, rt, is_policy) in [
        ("tier1-forbidden", force_tier1_runtime(&lean, &prefix).unwrap(), true),
        ("tier2-unmapped", force_tier2_runtime(&lean, &prefix).unwrap(), false),
    ] {
        let run = base.join(label);
        let (in_d, out_d, tmp_d) = (run.join("in"), run.join("out"), run.join("tmp"));
        [&in_d, &out_d, &tmp_d].iter().for_each(|d| create_dir_mode(d, 0o700).unwrap());
        let tb = in_d.join("TrustedBoundary.lean");
        fs::copy(repo_root().join("trusted/audit/TrustedBoundary.lean"), &tb).unwrap();
        set_mode(&tb, 0o444).unwrap();
        let sample = in_d.join("Sample.lean");
        fs::write(&sample, b"import Init.System.IO\ndef x : Nat := 1\n").unwrap();
        set_mode(&sample, 0o444).unwrap();

        let ro = vec![MountSpec { host: in_d.clone(), child: PathBuf::from("/work/in") }];
        let rw_out = MountSpec { host: out_d.clone(), child: PathBuf::from("/work/out") };
        let rw_tmp = MountSpec { host: tmp_d.clone(), child: PathBuf::from("/work/tmp") };
        let map = PathMapper::new(&rt, &ro, &rw_out, &rw_tmp);
        let ms = |p: &Path| map.map_str(p).unwrap();
        let src_str = if is_policy { ms(&sample) } else { outside_src.display().to_string() };
        let req = in_d.join("request.json");
        let req_j = serde_json::json!({
            "mode": "headers", "sysroot": ms(&prefix), "foundation": ["Init.Prelude"],
            "sources": [["Sample", src_str]],
        });
        fs::write(&req, serde_json::to_vec(&req_j).unwrap()).unwrap();
        set_mode(&req, 0o444).unwrap();
        set_mode(&in_d, 0o500).unwrap();

        let res_host = out_d.join("result.json");
        let args =
            vec!["-j1".into(), "-M2048".into(), "--run".into(), ms(&tb), ms(&req), ms(&res_host)];
        let out = rt
            .execute(&SandboxPolicy {
                exec_bin: lean.clone(),
                args,
                ro_mounts: ro,
                rw_out,
                rw_tmp,
                child_cwd: None,
                extra_env: BTreeMap::new(),
                timeout: Duration::from_secs(120),
            })
            .unwrap();
        assert_eq!(
            out.status.code(),
            Some(if is_policy { 1 } else { 2 }),
            "{label}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let p: serde_json::Value = serde_json::from_slice(
            &validate_inspector_result(&out_d, "result.json").unwrap().unwrap(),
        )
        .unwrap();
        let cat = if is_policy { "policy" } else { "operational" };
        assert_eq!((p["ok"].as_bool(), p["category"].as_str()), (Some(false), Some(cat)), "{p}");
        if is_policy {
            assert!(p["message"].as_str().unwrap().contains("disallowed sysroot import"), "{p}");
        }
    }
}
