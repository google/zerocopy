// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Lean compilation under both sandbox tiers: hostile `#eval`
//! blocking and the tier 2 memory limit.

use super::*;

#[test]
fn live_lean_compiles_and_blocks_hostile_eval_in_tier1_and_tier2() {
    let lean = fs::canonicalize(installed_lean()).unwrap();
    let prefix = lean_prefix(&lean).unwrap();
    let base_dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(base_dir.path()).unwrap();
    let canary = base.join("secret.txt");
    fs::write(&canary, b"do-not-read-me\n").unwrap();

    for (label, runtime) in [
        ("tier1", force_tier1_runtime(&lean, &prefix).unwrap()),
        ("tier2", force_tier2_runtime(&lean, &prefix).unwrap()),
    ] {
        clean_and_hostile::run_clean_module_check(label, &runtime, &lean, &base);
        clean_and_hostile::run_hostile_eval_check(label, &runtime, &lean, &base, &canary);
        inspector_headers::run_inspector_headers_check(label, &runtime, &lean, &prefix, &base);
    }

    // 4. Verify `Checker` defaults to `PreferBwrapOrLandlock` and probes
    //    `LinuxBwrap` on a bwrap-capable Linux host.
    let mut checker = Checker::new(&repo_root(), Some(&lean)).unwrap();
    assert_eq!(checker.sandbox_mode(), SandboxMode::PreferBwrapOrLandlock);
    checker.tool_admission().unwrap();
    let rt = checker.ensure_sandbox_ready().unwrap();
    assert_eq!(rt.backend, ActiveSandbox::LinuxBwrap);
    assert_eq!(checker.active_sandbox(), Some(ActiveSandbox::LinuxBwrap));

    make_tree_writable(&base);
}

#[test]
fn live_lean_tier2_getrusage_enforces_memory_limit() {
    let lean = fs::canonicalize(installed_lean()).unwrap();
    let prefix = lean_prefix(&lean).unwrap();
    let runtime = force_tier2_runtime(&lean, &prefix).unwrap();
    let base_dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(base_dir.path()).unwrap();
    let in_dir = base.join("in");
    let out_dir = base.join("out");
    let tmp_dir = base.join("tmp");
    create_dir_mode(&in_dir, 0o700).unwrap();
    create_dir_mode(&out_dir, 0o700).unwrap();
    create_dir_mode(&tmp_dir, 0o700).unwrap();

    let src = in_dir.join("Mem.lean");
    fs::write(
        &src,
        b"import Init.Data.List.Basic\ndef alloc : Nat -> List Nat\n  | 0 => []\n  | n + 1 => n :: alloc n\n#eval (alloc 500000).length\n",
    )
    .unwrap();
    set_mode(&src, 0o444).unwrap();
    set_mode(&in_dir, 0o500).unwrap();

    let ro_mounts = vec![MountSpec {
        host: in_dir.clone(),
        child: PathBuf::from("/work/in"),
    }];
    let rw_out = MountSpec {
        host: out_dir.clone(),
        child: PathBuf::from("/work/out"),
    };
    let rw_tmp = MountSpec {
        host: tmp_dir.clone(),
        child: PathBuf::from("/work/tmp"),
    };
    let mapper = PathMapper::new(&runtime, &ro_mounts, &rw_out, &rw_tmp);
    let policy = SandboxPolicy {
        exec_bin: lean,
        args: vec![
            "-j1".to_string(),
            "-M1".to_string(),
            "-t0".to_string(),
            "-R".to_string(),
            mapper.map_str(&in_dir).unwrap(),
            "-o".to_string(),
            mapper.map_str(&out_dir.join("Mem.olean")).unwrap(),
            mapper.map_str(&src).unwrap(),
        ],
        ro_mounts,
        rw_out,
        rw_tmp,
        child_cwd: None,
        extra_env: BTreeMap::new(),
        timeout: Duration::from_secs(30),
    };
    let output = runtime.execute(&policy).unwrap();
    assert!(
        !output.status.success(),
        "Lean -M1 must fail when getrusage is permitted in Tier 2"
    );
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        combined.contains("excessive memory consumption"),
        "expected Lean -M1 OOM diagnostic via getrusage, got:\n{combined}"
    );
    make_tree_writable(&base);
}

#[path = "live_lean/clean_and_hostile.rs"]
mod clean_and_hostile;
#[path = "live_lean/inspector_headers.rs"]
mod inspector_headers;

#[test]
fn live_lean_tier1_and_tier2_enforce_mounts_cwd_and_env_boundary() {
    let lean = fs::canonicalize(installed_lean()).unwrap();
    let prefix = lean_prefix(&lean).unwrap();
    let base_dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(base_dir.path()).unwrap();
    let host_home = env::var("HOME").unwrap_or_default();
    assert!(
        env::var_os("CARGO_MANIFEST_DIR").is_some_and(|v| !v.is_empty()),
        "CARGO_MANIFEST_DIR must be set in the host test process to verify env stripping"
    );
    let probe_src = r#"import Init.System.IO
def printEnv (k : String) : IO Unit := do
  IO.println (k ++ "=" ++ ((← IO.getEnv k).getD "<none>"))
def main (args : List String) : IO Unit := do
  match args with
  | [roP, outP, tmpP] =>
    let roWriteOk ← try
      IO.FS.writeFile roP "pwn"
      pure true
    catch _ =>
      pure false
    if roWriteOk then
      throw (IO.userError "ro-write-succeeded")
    IO.println "RO_DENIED"
    IO.FS.writeFile outP "ok_out"
    IO.FS.writeFile tmpP "ok_tmp"
    IO.FS.writeFile "cwd_rel.txt" "cwd_ok"
    for k in ["HOME", "PATH", "TMPDIR", "ANNEAL_CUSTOM_ENV", "CARGO_MANIFEST_DIR"] do
      printEnv k
  | _ => throw (IO.userError "bad-args")
"#;

    for (label, runtime) in [
        ("tier1", force_tier1_runtime(&lean, &prefix).unwrap()),
        ("tier2", force_tier2_runtime(&lean, &prefix).unwrap()),
    ] {
        let run_dir = base.join(label);
        let (in_dir, out_dir, tmp_dir) =
            (run_dir.join("in"), run_dir.join("out"), run_dir.join("tmp"));
        for d in [&in_dir, &out_dir, &tmp_dir] {
            create_dir_mode(d, 0o700).unwrap();
        }
        let src = in_dir.join("Probe.lean");
        let ro_target = in_dir.join("ro_deny.txt");
        let out_target = out_dir.join("ok.txt");
        let tmp_target = tmp_dir.join("scratch.txt");
        fs::write(&src, probe_src).unwrap();
        set_mode(&src, 0o600).unwrap();
        set_mode(&in_dir, 0o700).unwrap();

        let ro_mounts = vec![MountSpec { host: in_dir.clone(), child: PathBuf::from("/work/in") }];
        let rw_out = MountSpec { host: out_dir.clone(), child: PathBuf::from("/work/out") };
        let rw_tmp = MountSpec { host: tmp_dir.clone(), child: PathBuf::from("/work/tmp") };
        let mapper = PathMapper::new(&runtime, &ro_mounts, &rw_out, &rw_tmp);
        let mapped_tmp = mapper.map_str(&tmp_dir).unwrap();
        let mut extra_env = BTreeMap::new();
        extra_env.insert("ANNEAL_CUSTOM_ENV".to_owned(), "custom-val".to_owned());
        let policy = SandboxPolicy {
            exec_bin: lean.clone(),
            args: vec![
                "--run".to_owned(),
                mapper.map_str(&src).unwrap(),
                mapper.map_str(&ro_target).unwrap(),
                mapper.map_str(&out_target).unwrap(),
                mapper.map_str(&tmp_target).unwrap(),
            ],
            ro_mounts,
            rw_out: rw_out.clone(),
            rw_tmp,
            child_cwd: Some(rw_out),
            extra_env,
            timeout: Duration::from_secs(60),
        };
        let out = runtime.execute(&policy).unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{label} failed:\nstdout:\n{stdout}\nstderr:\n{stderr}");
        assert!(!ro_target.exists(), "{label} wrote into read-only mount");
        assert_eq!(fs::read_to_string(&out_target).unwrap(), "ok_out");
        assert_eq!(fs::read_to_string(out_dir.join("cwd_rel.txt")).unwrap(), "cwd_ok");
        assert_ne!(mapped_tmp, host_home);
        let expected_lines = [
            "RO_DENIED".to_owned(),
            format!("HOME={mapped_tmp}"),
            "PATH=/usr/bin:/bin".to_owned(),
            format!("TMPDIR={mapped_tmp}"),
            "ANNEAL_CUSTOM_ENV=custom-val".to_owned(),
            "CARGO_MANIFEST_DIR=<none>".to_owned(),
        ];
        let actual_lines: Vec<&str> = stdout.lines().collect();
        let expected_refs: Vec<&str> = expected_lines.iter().map(String::as_str).collect();
        assert_eq!(actual_lines, expected_refs, "{label} unexpected stdout:\n{stdout}");
    }
    make_tree_writable(&base);
}

#[test]
fn sandbox_runtime_rejects_unmapped_paths_loader_env_and_bad_exec() {
    use std::ffi::OsStr;

    let lean = fs::canonicalize(installed_lean()).unwrap();
    let prefix = lean_prefix(&lean).unwrap();
    let t1 = force_tier1_runtime(&lean, &prefix).unwrap();
    let t2 = force_tier2_runtime(&lean, &prefix).unwrap();
    let base_dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(base_dir.path()).unwrap();
    let (in_dir, out_dir, tmp_dir) = (base.join("in"), base.join("out"), base.join("tmp"));
    for d in [&in_dir, &out_dir, &tmp_dir] {
        create_dir_mode(d, 0o700).unwrap();
    }
    let ro_mounts = vec![MountSpec { host: in_dir.clone(), child: PathBuf::from("/work/in") }];
    let rw_out = MountSpec { host: out_dir.clone(), child: PathBuf::from("/work/out") };
    let rw_tmp = MountSpec { host: tmp_dir.clone(), child: PathBuf::from("/work/tmp") };
    let outside = base.join("outside.txt");
    let non_utf8 = out_dir.join(OsStr::from_bytes(b"bad\xff"));
    let base_policy = |exec_bin: PathBuf| SandboxPolicy {
        exec_bin,
        args: vec!["--version".to_owned()],
        ro_mounts: ro_mounts.clone(),
        rw_out: rw_out.clone(),
        rw_tmp: rw_tmp.clone(),
        child_cwd: None,
        extra_env: BTreeMap::new(),
        timeout: Duration::from_secs(10),
    };

    for (label, rt) in [("tier1", &t1), ("tier2", &t2)] {
        let mapper = PathMapper::new(rt, &ro_mounts, &rw_out, &rw_tmp);
        for err in [mapper.map_path(&outside).unwrap_err(), mapper.map_str(&non_utf8).unwrap_err()]
        {
            assert_eq!((err.code, err.phase.as_str()), (2, "sandbox"), "{label}: {err}");
        }
        for key in ["LD_PRELOAD", "DYLD_INSERT_LIBRARIES"] {
            let mut pol = base_policy(lean.clone());
            pol.extra_env.insert(key.to_owned(), "/tmp/evil.so".to_owned());
            let err = rt.execute(&pol).unwrap_err();
            assert_eq!((err.code, err.phase.as_str()), (2, "sandbox"), "{label}: {err}");
        }
    }

    let t1_unmapped = t1.execute(&base_policy(base.join("unmapped-lean"))).unwrap_err();
    assert_eq!((t1_unmapped.code, t1_unmapped.phase.as_str()), (2, "sandbox"));
    let t2_missing = t2.execute(&base_policy(in_dir.join("missing-lean"))).unwrap_err();
    assert_eq!((t2_missing.code, t2_missing.phase.as_str()), (2, "sandbox"));

    fs::remove_dir_all(&tmp_dir).unwrap();
    let t2_no_tmp = t2.execute(&base_policy(lean.clone())).unwrap_err();
    assert_eq!((t2_no_tmp.code, t2_no_tmp.phase.as_str()), (2, "sandbox"));
    let mut no_parent_pol = base_policy(lean);
    no_parent_pol.rw_out.host = base.join("missing-parent/out");
    let t1_no_parent = t1.execute(&no_parent_pol).unwrap_err();
    assert_eq!((t1_no_parent.code, t1_no_parent.phase.as_str()), (2, "sandbox"));
}
