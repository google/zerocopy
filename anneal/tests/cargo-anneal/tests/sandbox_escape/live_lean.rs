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
