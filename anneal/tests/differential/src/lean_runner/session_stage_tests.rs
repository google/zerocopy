// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests for `LeanSession::prepare` staging against post-prepare tamper.

use super::*;

pub(super) fn lean_session_prepare_stages_non_store_lean_and_capture_against_post_prepare_tamper() {
    use std::os::unix::fs::{MetadataExt as _, PermissionsExt as _};

    let tmp = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();
    let anneal_root = base.join("anneal");
    let tc = base.join("writable-lean-tc");
    let rust_sys = base.join("rust-sys");
    for d in [tc.join("bin"), tc.join("lib/lean"), rust_sys.join("bin"), rust_sys.join("lib")] {
        fs::create_dir_all(d).unwrap();
    }
    for spec in MIR_TOTAL_DAG {
        let rel_mod = spec.module.replace('.', "/");
        let lean_src = anneal_root.join(spec.rel_tree).join(format!("{rel_mod}.lean"));
        fs::create_dir_all(lean_src.parent().unwrap()).unwrap();
        fs::write(&lean_src, "-- stub\n").unwrap();
    }
    fs::write(rust_sys.join("bin/rustc"), "#!/bin/sh\nexit 0\n").unwrap();
    fs::set_permissions(rust_sys.join("bin/rustc"), fs::Permissions::from_mode(0o755)).unwrap();
    fs::write(tc.join("lib/lean/Init.olean"), b"init").unwrap();
    fs::write(tc.join("lib/libleanshared.so"), b"lean-so").unwrap();

    let cap_bin = base.join("writable-capture");
    let cap_script = "#!/bin/sh\nset -eu\n\
         outdir=\"\"\nwhile [ \"$#\" -gt 0 ]; do\n\
           case \"$1\" in --out-dir) outdir=\"$2\"; shift 2 ;; *) shift ;; esac\n\
         done\n\
         mkdir -p \"$outdir\"\n\
         echo '-- stub' > \"$outdir/Captured.lean\"\n\
         echo '{\"program\":{\"bodies\":[{\"identity\":\"rust-path-v1::fuzz_ok\",\"arg_count\":0,\"local_tys\":[\"u32\"],\"blocks\":[{\"statements\":[],\"terminator\":{\"kind\":\"return\"}}]}]}}' > \"$outdir/capture.json\"\n\
         printf '{\"status\":\"captured\",\"capture\":\"%s/capture.json\",\"lean\":\"%s/Captured.lean\"}\\n' \"$outdir\" \"$outdir\"\n";
    fs::write(&cap_bin, cap_script).unwrap();
    fs::set_permissions(&cap_bin, fs::Permissions::from_mode(0o755)).unwrap();

    let lean_bin = tc.join("bin/lean");
    let lean_script = "#!/bin/sh\nset -eu\n\
         if [ \"${1:-}\" = \"--print-prefix\" ]; then\n\
           bin_dir=$(cd \"$(dirname \"$0\")\" && pwd -P)\n\
           dirname \"$bin_dir\"\n\
           exit 0\n\
         fi\n\
         out=\"\"\n\
         while [ \"$#\" -gt 0 ]; do\n\
           case \"$1\" in\n\
             -o) out=\"$2\"; shift 2 ;;\n\
             -R|-D) shift 2 ;;\n\
             *) shift ;;\n\
           esac\n\
         done\n\
         if [ -n \"$out\" ]; then mkdir -p \"$(dirname \"$out\")\"; : > \"$out\"; exit 0; fi\n\
         echo '\"ANNEAL_LEAN_CASE:c0:BODY|0|rust-path-v1::fuzz_ok|MR0:RETURNED:INT:i32:u:7\"'\n";
    fs::write(&lean_bin, lean_script).unwrap();
    fs::set_permissions(&lean_bin, fs::Permissions::from_mode(0o755)).unwrap();

    let tools = ToolchainEnv {
        sysroot: rust_sys,
        lean: lean_bin.clone(),
        lean_bin_dir: tc.join("bin"),
        cli: None,
        capture: Some(cap_bin.clone()),
        auditor: None,
        has_ndjson_quorum_tools: false,
    };
    let session =
        LeanSession::prepare_at(&anneal_root, &tools, &base.join("lean-cache"), &base, None)
            .expect("LeanSession::prepare_at must succeed on clean writable Lean toolchain");

    assert_ne!(session.lean_bin, lean_bin);
    assert_ne!(session.capture_bin, cap_bin);
    assert!(session._lean_dag_staging.is_some());
    assert_ne!(session.olean_paths[0], base.join("lean-cache"));
    assert_eq!(
        fs::symlink_metadata(&session.olean_paths[0]).unwrap().permissions().mode() & 0o777,
        0o555
    );
    for staged in [&session.lean_bin, &session.capture_bin] {
        let meta = fs::symlink_metadata(staged).unwrap();
        assert!(!meta.file_type().is_symlink());
        assert_eq!(meta.nlink(), 1);
        assert_eq!(meta.permissions().mode() & 0o777, 0o555);
        assert_eq!(
            fs::symlink_metadata(staged.parent().unwrap()).unwrap().permissions().mode() & 0o777,
            0o555
        );
    }
    let lean_path_dirs: Vec<PathBuf> = env::split_paths(&session.lean_child_path).collect();
    assert!(lean_path_dirs.contains(&session.lean_bin.parent().unwrap().to_path_buf()));
    assert!(!lean_path_dirs.contains(&tc.join("bin")));
    assert_eq!(
        session.olean_paths.last().map(PathBuf::as_path),
        Some(session.lean_bin.parent().unwrap().parent().unwrap().join("lib/lean").as_path())
    );

    // Overwrite original `lean_bin` and `capture_bin` after prepare:
    // session must keep executing the frozen immutable staged copies.
    fs::write(&lean_bin, "#!/bin/sh\necho TAMPERED_LEAN >&2\nexit 99\n").unwrap();
    fs::write(&cap_bin, "#!/bin/sh\necho TAMPERED_CAP >&2\nexit 99\n").unwrap();
    let prog = crate::r#gen::GenProgram {
        case_id: "c0".to_owned(),
        fn_name: "fuzz_ok".to_owned(),
        master_seed: 1,
        case_index: 0,
        category: crate::r#gen::GenCategory::SafeAdmitted,
        is_unsafe: false,
        params: vec![],
        locals: vec![],
        body: vec![],
        ret_ty: crate::r#gen::GenType::Int(IntKind::U32),
        ret_expr: crate::r#gen::GenExpr::Lit(MirValue::Int { int_kind: IntKind::U32, bits: 7 }),
        fuel: 100,
    };
    let res = session
        .capture_and_evaluate_fuzz_batch(&base.join("group_tmp"), "tmp_mod", &[&prog])
        .expect("staged lean and capture binaries must resist post-prepare source tamper");
    assert_eq!(
        res["c0"].outcome,
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 7 } }
    );
}
