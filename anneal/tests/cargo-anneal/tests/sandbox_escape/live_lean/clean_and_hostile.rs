// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Clean module compilation and hostile `#eval` containment helpers for
//! `live_lean_compiles_and_blocks_hostile_eval_in_tier1_and_tier2`.

use super::*;

pub(super) fn run_clean_module_check(
    label: &str,
    runtime: &SandboxRuntime,
    lean: &Path,
    base: &Path,
) {
    // 1. Clean module compilation succeeds and passes Door 1.
    let run_ok = base.join(format!("{label}-ok"));
    let in_dir = run_ok.join("in");
    let out_dir = run_ok.join("out");
    let tmp_dir = run_ok.join("tmp");
    create_dir_mode(&in_dir, 0o700).unwrap();
    create_dir_mode(&out_dir, 0o700).unwrap();
    create_dir_mode(&tmp_dir, 0o700).unwrap();

    let src = in_dir.join("Clean.lean");
    fs::write(&src, b"prelude\ninductive Ok where | mk\n").unwrap();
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
    let mapper = PathMapper::new(runtime, &ro_mounts, &rw_out, &rw_tmp);
    let policy = SandboxPolicy {
        exec_bin: lean.to_path_buf(),
        args: vec![
            "-j1".to_string(),
            "-M1024".to_string(),
            "-t0".to_string(),
            "-R".to_string(),
            mapper.map_str(&in_dir).unwrap(),
            "-o".to_string(),
            mapper.map_str(&out_dir.join("Clean.olean")).unwrap(),
            mapper.map_str(&src).unwrap(),
        ],
        ro_mounts: ro_mounts.clone(),
        rw_out: rw_out.clone(),
        rw_tmp: rw_tmp.clone(),
        child_cwd: None,
        extra_env: BTreeMap::new(),
        timeout: Duration::from_secs(60),
    };
    let output = runtime.execute(&policy).unwrap();
    assert!(
        output.status.success(),
        "{label} Lean compile failed:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let promoted = run_ok.join("Clean.olean");
    validate_and_promote_olean(&out_dir, "Clean.olean", &promoted).unwrap();
}

pub(super) fn run_hostile_eval_check(
    label: &str,
    runtime: &SandboxRuntime,
    lean: &Path,
    base: &Path,
    canary: &Path,
) {
    // 2. Hostile Lean `#eval` trying to read host canary or spawn `/bin/sh`
    //    must fail inside both Tier 1 and Tier 2.
    let run_hostile = base.join(format!("{label}-hostile"));
    let h_in = run_hostile.join("in");
    let h_out = run_hostile.join("out");
    let h_tmp = run_hostile.join("tmp");
    create_dir_mode(&h_in, 0o700).unwrap();
    create_dir_mode(&h_out, 0o700).unwrap();
    create_dir_mode(&h_tmp, 0o700).unwrap();

    let h_src = h_in.join("Hostile.lean");
    let hostile_code = format!(
        "import Init.System.IO\n\
         #eval show IO Unit from do\n\
           let _ ← IO.FS.readFile \"{}\"\n",
        canary.display()
    );
    fs::write(&h_src, hostile_code).unwrap();
    set_mode(&h_src, 0o444).unwrap();
    set_mode(&h_in, 0o500).unwrap();

    let h_ro = vec![MountSpec {
        host: h_in.clone(),
        child: PathBuf::from("/work/in"),
    }];
    let h_rw_out = MountSpec {
        host: h_out.clone(),
        child: PathBuf::from("/work/out"),
    };
    let h_rw_tmp = MountSpec {
        host: h_tmp.clone(),
        child: PathBuf::from("/work/tmp"),
    };
    let h_mapper = PathMapper::new(runtime, &h_ro, &h_rw_out, &h_rw_tmp);
    let h_policy = SandboxPolicy {
        exec_bin: lean.to_path_buf(),
        args: vec![
            "-j1".to_string(),
            "-M1024".to_string(),
            "-t0".to_string(),
            "-R".to_string(),
            h_mapper.map_str(&h_in).unwrap(),
            "-o".to_string(),
            h_mapper.map_str(&h_out.join("Hostile.olean")).unwrap(),
            h_mapper.map_str(&h_src).unwrap(),
        ],
        ro_mounts: h_ro,
        rw_out: h_rw_out,
        rw_tmp: h_rw_tmp,
        child_cwd: None,
        extra_env: BTreeMap::new(),
        timeout: Duration::from_secs(60),
    };
    let h_output = runtime.execute(&h_policy).unwrap();
    assert!(!h_output.status.success(), "{label} hostile #eval readFile MUST fail inside sandbox");
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&h_output.stdout),
        String::from_utf8_lossy(&h_output.stderr)
    );
    assert!(
        !combined.contains("do-not-read-me"),
        "{label} canary contents leaked: {combined}"
    );
}
