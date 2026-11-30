// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live `TrustedBoundary.lean --run` headers-mode check for
//! `live_lean_compiles_and_blocks_hostile_eval_in_tier1_and_tier2`.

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
