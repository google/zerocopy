// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests for `apply_lean_tool_env_with_tmpdir` PATH and symlink isolation.

use super::*;

pub(super) fn apply_lean_tool_env_strips_ambient_paths_and_rejects_poisoned_lean_dirs() {
    use std::os::unix::fs::{PermissionsExt as _, symlink};

    let tmp = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();
    let prefix = base.join("lean-toolchain");
    let evil_dir = base.join("evil-dir");
    for d in [prefix.join("bin"), prefix.join("lib/lean"), evil_dir.clone()] {
        fs::create_dir_all(d).unwrap();
    }
    let lean_bin = prefix.join("bin/lean");
    fs::write(&lean_bin, "#!/bin/sh\nexit 0\n").unwrap();
    fs::set_permissions(&lean_bin, fs::Permissions::from_mode(0o755)).unwrap();

    let fake_store = base.join("nix-store");
    fs::create_dir_all(&fake_store).unwrap();
    let trusted_child_dirs: Vec<&Path> =
        crate::rustc_runner::TRUSTED_CHILD_PATH_DIRS.iter().map(Path::new).collect();
    let poisoned_path = env::join_paths([&evil_dir, &PathBuf::from("./rel-evil")]).unwrap();

    fs::write(prefix.join("lib/lean/Init.olean"), b"init").unwrap();
    let built = apply_lean_tool_env_with_tmpdir(
        Invocation::new(&lean_bin, &[]),
        &lean_bin,
        &fake_store,
        &trusted_child_dirs,
        Some(poisoned_path.as_os_str()),
        &base,
        None,
    )
    .expect("clean Lean toolchain should build sanitized Invocation");
    assert!(built._staging.is_some());
    let built_ld = built
        .inv
        .environment
        .get(OsStr::new("LD_LIBRARY_PATH"))
        .expect("validated Lean LD_LIBRARY_PATH");
    let built_ld_dirs: Vec<PathBuf> = env::split_paths(built_ld).collect();
    assert_eq!(built_ld_dirs.len(), 2);
    assert_ne!(built_ld_dirs[0], prefix.join("lib/lean"));
    assert_ne!(built_ld_dirs[1], prefix.join("lib"));
    let staged_init = built_ld_dirs[0].join("Init.olean");
    assert_eq!(fs::read(&staged_init).unwrap(), b"init");
    fs::write(prefix.join("lib/lean/Init.olean"), b"tampered-init").unwrap();
    assert_eq!(fs::read(&staged_init).unwrap(), b"init");
    let built_path_dirs: Vec<PathBuf> =
        env::split_paths(built.inv.environment.get(OsStr::new("PATH")).unwrap()).collect();
    assert!(!built_path_dirs.contains(&evil_dir));
    assert!(!built_path_dirs.contains(&PathBuf::from("./rel-evil")));
    assert!(!built_path_dirs.contains(&prefix.join("bin")));
    assert_ne!(built.inv.executable, lean_bin);
    let staged_lean_meta = fs::symlink_metadata(&built.inv.executable).unwrap();
    assert!(!staged_lean_meta.file_type().is_symlink());
    assert_eq!(crate::rustc_runner::hardlink_count(&staged_lean_meta), 1);
    assert!(staged_lean_meta.permissions().readonly());
    let staged_bin_dir = built.inv.executable.parent().unwrap().to_path_buf();
    assert!(built_path_dirs.contains(&staged_bin_dir));
    fs::write(&lean_bin, b"#!/bin/sh\nexit 99\n").unwrap();
    assert_eq!(fs::read(&built.inv.executable).unwrap(), b"#!/bin/sh\nexit 0\n");
    fs::write(&lean_bin, b"#!/bin/sh\nexit 0\n").unwrap();

    // Symlinked `lib/lean` must fail closed before running Lean.
    let bad_prefix = base.join("bad-lean-toolchain");
    fs::create_dir_all(bad_prefix.join("bin")).unwrap();
    fs::create_dir_all(bad_prefix.join("lib")).unwrap();
    let bad_lean = bad_prefix.join("bin/lean");
    fs::write(&bad_lean, "#!/bin/sh\nexit 0\n").unwrap();
    fs::set_permissions(&bad_lean, fs::Permissions::from_mode(0o755)).unwrap();
    symlink(&evil_dir, bad_prefix.join("lib/lean")).unwrap();
    let err_sym = apply_lean_tool_env_with_tmpdir(
        Invocation::new(&bad_lean, &[]),
        &bad_lean,
        &fake_store,
        &trusted_child_dirs,
        None,
        &base,
        None,
    )
    .unwrap_err();
    assert!(err_sym.contains("symlink"), "{err_sym}");

    // Relative `TMPDIR` anchors to `caller_cwd`; bad `TMPDIR` fails closed.
    let caller_cwd = base.join("caller");
    let rel_tmp = caller_cwd.join("rel-tmp");
    fs::create_dir_all(&rel_tmp).unwrap();
    let with_rel_tmp = apply_lean_tool_env_with_tmpdir(
        Invocation::new(&lean_bin, &[]),
        &lean_bin,
        &fake_store,
        &trusted_child_dirs,
        None,
        &caller_cwd,
        Some(OsStr::new("rel-tmp")),
    )
    .expect("relative existing TMPDIR must anchor cleanly");
    assert_eq!(with_rel_tmp.validated_tmpdir.as_deref(), Some(rel_tmp.as_path()));
    assert_eq!(
        with_rel_tmp.inv.environment.get(OsStr::new("TMPDIR")).map(OsString::as_os_str),
        Some(rel_tmp.as_os_str())
    );

    let sym_tmp = caller_cwd.join("sym-tmp");
    symlink(&rel_tmp, &sym_tmp).unwrap();
    for bad_tmp in [OsStr::new("../outside"), sym_tmp.as_os_str(), OsStr::new("missing-tmp")] {
        let err_tmp = apply_lean_tool_env_with_tmpdir(
            Invocation::new(&lean_bin, &[]),
            &lean_bin,
            &fake_store,
            &trusted_child_dirs,
            None,
            &caller_cwd,
            Some(bad_tmp),
        )
        .unwrap_err();
        assert!(err_tmp.contains("TMPDIR"), "bad TMPDIR {:?} -> {err_tmp}", bad_tmp);
    }

    // `LeanSession` forwards anchored canonical `TMPDIR` to both capture
    // and Lean subprocesses even after switching into private group dirs,
    // and `LeanSession::prepare_at` rejects unsafe `TMPDIR` upfront.
    let fake_rust_sys = base.join("rust-sys");
    fs::create_dir_all(fake_rust_sys.join("bin")).unwrap();
    fs::create_dir_all(fake_rust_sys.join("lib")).unwrap();
    fs::write(fake_rust_sys.join("bin/rustc"), "#!/bin/sh\nexit 0\n").unwrap();
    let cap_tmp_log = base.join("cap-tmp.txt");
    let lean_tmp_log = base.join("lean-tmp.txt");
    let fake_cap = base.join("fake-capture.sh");
    fs::write(
        &fake_cap,
        format!(
            "#!/bin/sh\nset -eu\n\
             printf '%s\\n' \"${{TMPDIR:-}}\" >> '{}'\n\
             outdir=\"\"\nwhile [ \"$#\" -gt 0 ]; do\n\
               case \"$1\" in --out-dir) outdir=\"$2\"; shift 2 ;; *) shift ;; esac\n\
             done\n\
             mkdir -p \"$outdir\"\n\
             echo '-- stub' > \"$outdir/Captured.lean\"\n\
             echo '{{\"program\":{{\"bodies\":[{{\"identity\":\"rust-path-v1::fuzz_ok\",\"arg_count\":0,\"local_tys\":[\"u32\"],\"blocks\":[{{\"statements\":[],\"terminator\":{{\"kind\":\"return\"}}}}]}}]}}}}' > \"$outdir/capture.json\"\n\
             printf '{{\"status\":\"captured\",\"capture\":\"%s/capture.json\",\"lean\":\"%s/Captured.lean\"}}\\n' \"$outdir\" \"$outdir\"\n",
            cap_tmp_log.display(),
        ),
    )
    .unwrap();
    fs::set_permissions(&fake_cap, fs::Permissions::from_mode(0o755)).unwrap();

    let fake_lean_run = prefix.join("bin/lean");
    fs::write(
        &fake_lean_run,
        format!(
            "#!/bin/sh\nset -eu\n\
             printf '%s\\n' \"${{TMPDIR:-}}\" >> '{}'\n\
             out=\"\"\nprobe=\"\"\n\
             while [ \"$#\" -gt 0 ]; do\n\
               case \"$1\" in\n\
                 -o) out=\"$2\"; shift 2 ;;\n\
                 -R|-D) shift 2 ;;\n\
                 *) probe=\"$1\"; shift ;;\n\
               esac\n\
             done\n\
             if [ -n \"$out\" ]; then : > \"$out\"; exit 0; fi\n\
             echo '\"ANNEAL_LEAN_CASE:c0:BODY|0|rust-path-v1::fuzz_ok|MR0:RETURNED:INT:i32:u:7\"'\n",
            lean_tmp_log.display(),
        ),
    )
    .unwrap();
    fs::set_permissions(&fake_lean_run, fs::Permissions::from_mode(0o755)).unwrap();

    let bad_tools = ToolchainEnv {
        sysroot: fake_rust_sys.clone(),
        lean: fake_lean_run.clone(),
        lean_bin_dir: prefix.join("bin"),
        cli: None,
        capture: Some(fake_cap.clone()),
        auditor: None,
        has_ndjson_quorum_tools: false,
    };
    let err_prep_tmp = LeanSession::prepare_at(
        &base,
        &bad_tools,
        &base.join("lean-cache"),
        &caller_cwd,
        Some(OsStr::new("../outside")),
    )
    .unwrap_err();
    assert!(err_prep_tmp.contains("TMPDIR"), "{err_prep_tmp}");
    assert!(!lean_tmp_log.exists(), "lean must not run with bad TMPDIR");

    let child_path = crate::rustc_runner::build_child_path_with_bins(
        &[&prefix.join("bin")],
        None,
        &fake_store,
        &trusted_child_dirs,
        None,
        &caller_cwd,
    )
    .unwrap();
    let session = LeanSession {
        anneal_root: base.clone(),
        capture_bin: fake_cap,
        rust_sysroot: fake_rust_sys,
        lean_bin: fake_lean_run,
        olean_paths: vec![base.clone()],
        prebuilt_overlay: "none".to_owned(),
        ld_library_path: String::new(),
        child_path: child_path.clone(),
        lean_ld_library_path: prefix.join("lib/lean").to_string_lossy().into_owned(),
        lean_child_path: child_path,
        validated_tmpdir: Some(rel_tmp.clone()),
        _rust_sysroot_staging: None,
        _capture_staging: None,
        _lean_lib_staging: None,
        _lean_stdlib_staging: None,
        _lean_dag_staging: None,
    };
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
        .expect("capture and lean eval must succeed with anchored TMPDIR");
    assert_eq!(
        res["c0"].outcome,
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 7 } }
    );
    assert_eq!(fs::read_to_string(&cap_tmp_log).unwrap().trim(), rel_tmp.display().to_string());
    let lean_tmps = fs::read_to_string(&lean_tmp_log).unwrap();
    assert_eq!(lean_tmps.lines().count(), 2, "{lean_tmps}");
    assert!(lean_tmps.lines().all(|l| l == rel_tmp.display().to_string()), "{lean_tmps}");
}
