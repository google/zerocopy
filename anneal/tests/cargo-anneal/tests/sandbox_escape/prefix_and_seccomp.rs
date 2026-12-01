// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Rejection of broad sandbox prefixes, hiding of prefix-sibling files,
//! and the tier 1 seccomp filter and nested user namespaces.

use super::*;

#[path = "prefix_and_seccomp/seccomp_and_userns.rs"]
mod seccomp_and_userns;
#[path = "prefix_and_seccomp/sibling_hiding.rs"]
mod sibling_hiding;

#[test]
fn sandbox_rejects_broad_prefixes_and_hides_prefix_sibling_files() {
    use std::os::unix::fs::symlink;

    let lean = fs::canonicalize(installed_lean()).unwrap();
    let real_prefix = lean_prefix(&lean).unwrap();
    let stage_dir = tempfile::tempdir().unwrap();
    let stage = fs::canonicalize(stage_dir.path()).unwrap();

    // 1. Broad host prefixes (`/`, `/tmp`, `/usr`, `$HOME`, `cwd`, `stage`)
    //    must fail closed before any child executes.
    let mut bad_prefixes = vec![
        PathBuf::from("/"),
        PathBuf::from("/tmp"),
        PathBuf::from("/usr"),
        stage.clone(),
        env::current_dir().unwrap(),
    ];
    if let Some(home) = env::var_os("HOME").filter(|h| !h.is_empty()) {
        bad_prefixes.push(PathBuf::from(home));
    }
    for bad in &bad_prefixes {
        if !bad.exists() {
            continue;
        }
        let err = SandboxRuntime::probe(SandboxMode::PreferBwrapOrLandlock, &lean, bad, &stage)
            .unwrap_err();
        assert_eq!(err.code, 2, "expected operational failure for {}: {err}", bad.display());
        assert_eq!(err.phase, "sandbox", "expected sandbox phase for {}: {err}", bad.display());
    }

    // 2. External `lib` or `lib/lean` symlinks pointing to broad or
    //    non-dedicated directories (`/`, `/var/lib`, `/home/shared`-style
    //    trees with unrelated sibling directories/files, or a `lib/lean` tree
    //    containing non-Lean files or escaping symlinks) must fail closed
    //    structurally rather than relying on a fixed path denylist.
    let sym_dir = tempfile::tempdir().unwrap();
    let sym_base = fs::canonicalize(sym_dir.path()).unwrap();
    let bad_sym_prefix = sym_base.join("bad-sym-prefix");
    fs::create_dir_all(bad_sym_prefix.join("lib")).unwrap();
    symlink(Path::new("/"), bad_sym_prefix.join("lib/lean")).unwrap();
    let sym_err = SandboxRuntime::probe(
        SandboxMode::PreferBwrapOrLandlock,
        &lean,
        &bad_sym_prefix,
        &stage,
    )
    .unwrap_err();
    assert_eq!(sym_err.code, 2, "{sym_err}");
    assert_eq!(sym_err.phase, "sandbox", "{sym_err}");

    if Path::new("/var/lib").is_dir() {
        let var_lib_prefix = sym_base.join("var-lib-prefix");
        fs::create_dir_all(&var_lib_prefix).unwrap();
        symlink(Path::new("/var/lib"), var_lib_prefix.join("lib")).unwrap();
        let err = SandboxRuntime::probe(
            SandboxMode::PreferBwrapOrLandlock,
            &lean,
            &var_lib_prefix,
            &stage,
        )
        .unwrap_err();
        assert_eq!(err.code, 2, "{err}");
        assert_eq!(err.phase, "sandbox", "{err}");
    }

    let shared_lib_target = sym_base.join("shared-host-tree");
    fs::create_dir_all(shared_lib_target.join("other-user-data")).unwrap();
    fs::write(
        shared_lib_target.join("other-user-data/secret.txt"),
        b"unrelated",
    )
    .unwrap();
    symlink(real_prefix.join("lib/lean"), shared_lib_target.join("lean")).unwrap();
    let shared_lib_prefix = sym_base.join("shared-lib-prefix");
    fs::create_dir_all(&shared_lib_prefix).unwrap();
    symlink(&shared_lib_target, shared_lib_prefix.join("lib")).unwrap();
    let shared_err = SandboxRuntime::probe(
        SandboxMode::PreferBwrapOrLandlock,
        &lean,
        &shared_lib_prefix,
        &stage,
    )
    .unwrap_err();
    assert_eq!(shared_err.code, 2, "{shared_err}");
    assert_eq!(shared_err.phase, "sandbox", "{shared_err}");

    let polluted_stdlib = sym_base.join("polluted-stdlib");
    fs::create_dir_all(polluted_stdlib.join("Init")).unwrap();
    fs::write(polluted_stdlib.join("Init.olean"), b"olean").unwrap();
    fs::write(polluted_stdlib.join("unrelated_secret.txt"), b"secret").unwrap();
    let polluted_prefix = sym_base.join("polluted-stdlib-prefix");
    fs::create_dir_all(polluted_prefix.join("lib")).unwrap();
    symlink(&polluted_stdlib, polluted_prefix.join("lib/lean")).unwrap();
    let polluted_err = SandboxRuntime::probe(
        SandboxMode::PreferBwrapOrLandlock,
        &lean,
        &polluted_prefix,
        &stage,
    )
    .unwrap_err();
    assert_eq!(polluted_err.code, 2, "{polluted_err}");
    assert_eq!(polluted_err.phase, "sandbox", "{polluted_err}");

    sibling_hiding::assert_prefix_siblings_hidden(&lean, &real_prefix, &stage, &sym_base);
    make_tree_writable(&sym_base);
}

#[test]
fn probe_rejects_bad_prefixes_overlapping_stage_and_supports_unsandboxed() {
    use cargo_anneal::sandbox::validate_toolchain_mount_dir;

    const CHILD_STAGE_ENV: &str = "ANNEAL_TEST_MOUNT_CHECK_STAGE";
    let chk_mount = |dir: &Path, stg: &Path, want: &str| {
        let err = validate_toolchain_mount_dir(dir, Some(stg), "toolchain prefix").unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (2, "sandbox"), "{err}");
        assert!(err.message.contains(want), "expected `{want}` in {err}");
    };
    if let Some(stg) = env::var_os(CHILD_STAGE_ENV) {
        let stg = PathBuf::from(stg);
        let home = fs::canonicalize(env::var_os("HOME").unwrap()).unwrap();
        let cwd = fs::canonicalize(env::current_dir().unwrap()).unwrap();
        chk_mount(&home, &stg, "encompassing HOME directory");
        chk_mount(home.parent().unwrap(), &stg, "encompassing HOME directory");
        chk_mount(&cwd, &stg, "encompassing working directory");
        chk_mount(cwd.parent().unwrap(), &stg, "encompassing working directory");
        validate_toolchain_mount_dir(&home.join("elan/tc"), Some(&stg), "toolchain prefix")
            .unwrap();
        return;
    }

    let lean = fs::canonicalize(installed_lean()).unwrap();
    let real_prefix = lean_prefix(&lean).unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();
    let outer = base.join("outer");
    let stage = outer.join("stage");
    let nested = stage.join("nested/prefix");
    fs::create_dir_all(&nested).unwrap();

    // `SandboxMode::Unsandboxed` succeeds with no confinement backend once
    // paths canonicalize, while missing Lean or prefix paths fail closed.
    let unsand =
        SandboxRuntime::probe(SandboxMode::Unsandboxed, &lean, &real_prefix, &stage).unwrap();
    assert_eq!(unsand.backend, ActiveSandbox::None);
    assert!(unsand.bwrap_path.is_none());
    assert!(!unsand.bwrap_seccomp_active && !unsand.bwrap_disable_userns);
    assert_eq!(unsand.landlock_abi, 0);
    assert_eq!(unsand.child_exec_path(), lean);
    assert!(unsand.toolchain_ro_mounts.is_empty());

    for (bin, pfx, want) in [
        (base.join("no-lean"), real_prefix.clone(), "cannot canonicalize Lean binary"),
        (lean.clone(), base.join("no-prefix"), "cannot canonicalize toolchain prefix"),
        (lean.clone(), nested.clone(), "overlapping staging directory"),
        (lean.clone(), outer.clone(), "overlapping staging directory"),
    ] {
        let err = SandboxRuntime::probe(SandboxMode::PreferBwrapOrLandlock, &bin, &pfx, &stage)
            .unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (2, "sandbox"), "{err}");
        assert!(err.message.contains(want), "expected `{want}` in {err}");
    }

    chk_mount(Path::new("rel/prefix"), &stage, "refusing non-absolute");
    for broad in ["/nope", "/usr/bin", "/usr/local", "/usr/local/bin", "/usr/share", "/var/tmp"] {
        chk_mount(Path::new(broad), &stage, "refusing broad host path");
    }

    // Re-exec with controlled `HOME` and `cwd` under `base` so HOME/cwd
    // ancestor checks run unconditionally across CI, containers, and `/var/tmp`
    // checkouts without mutating process-global state.
    let fake_home = base.join("home_root/user");
    let fake_cwd = fake_home.join("repo/work");
    fs::create_dir_all(&fake_cwd).unwrap();
    let exe = fs::canonicalize(env::current_exe().unwrap()).unwrap();
    let fn_name = "probe_rejects_bad_prefixes_overlapping_stage_and_supports_unsandboxed";
    let test_name = match module_path!().split_once("::") {
        Some((_, sub)) => format!("{sub}::{fn_name}"),
        None => fn_name.to_string(),
    };
    let out = std::process::Command::new(exe)
        .args(["--exact", &test_name, "--nocapture"])
        .env(CHILD_STAGE_ENV, &stage)
        .env("HOME", &fake_home)
        .current_dir(&fake_cwd)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success() && stdout.contains("1 passed; 0 failed"),
        "HOME/cwd mount-dir child probe failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
}

#[test]
fn structural_lib_and_stdlib_validation_enforces_dedicated_trees() {
    use std::os::unix::{fs::symlink, net::UnixListener};

    use cargo_anneal::sandbox::{
        validate_dedicated_lean_stdlib_dir, validate_dedicated_toolchain_lib_dir,
    };

    let lean = fs::canonicalize(installed_lean()).unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();
    let stage = base.join("stage");
    fs::create_dir_all(&stage).unwrap();

    let mk = |name: &str| {
        let pfx = base.join(name);
        let ll = pfx.join("lib/lean");
        fs::create_dir_all(ll.join("Init")).unwrap();
        fs::write(ll.join("Init.olean"), b"o").unwrap();
        pfx
    };

    // Valid dedicated tree with runtime libs, clang/glibc/cmake/pkgconfig,
    // nested `Init/detail`, stdlib artifacts, and an intra-root symlink passes.
    let gl = mk("good").join("lib");
    let gll = gl.join("lean");
    for d in [
        "lean/Init/detail",
        "lean/cmake",
        "lean/pkgconfig",
        "clang/19",
        "glibc",
        "cmake",
        "pkgconfig",
    ] {
        fs::create_dir_all(gl.join(d)).unwrap();
    }
    for r in "lean/Init/detail/Mod.olean.server lean/Init/Mod.ir lean/Init/Mod.trace \
              lean/Init/Mod.hash lean/Init/Mod.dll lean/cmake/a.cmake lean/pkgconfig/a.pc \
              lean/libInit_shared.so.1 libc++.modules.json libcustom.a libfoo.dylib libfoo.la \
              crt1.o clang/19/lib.a glibc/a.so cmake/a.cmake pkgconfig/a.pc"
        .split_whitespace()
    {
        fs::write(gl.join(r), b"ok").unwrap();
    }
    symlink(gll.join("Init/Mod.ir"), gll.join("Init/Link.olean")).unwrap();
    validate_dedicated_toolchain_lib_dir(&gl, Some(&stage)).unwrap();
    validate_dedicated_lean_stdlib_dir(&gll, Some(&stage)).unwrap();

    for (n, w, op, rel) in [
        ("no_id", "missing Init.olean", 'D', "lib/lean/Init"),
        ("bad_sd", "unexpected directory 1", 'M', "lib/lean/Init/1"),
        ("loop", "cannot canonicalize toolchain symlink", 'L', "lib/lean/L.olean"),
        ("sock_ll", "refusing special file", 'U', "lib/lean/sock"),
        ("sock_l", "refusing special file", 'U', "lib/sock"),
        ("sock_c", "refusing special file", 'U', "lib/clang/sock"),
    ] {
        let pfx = mk(n);
        let t = pfx.join(rel);
        match op {
            'D' => fs::remove_dir_all(&t).unwrap(),
            'M' => fs::create_dir_all(&t).unwrap(),
            'L' => symlink(&t, &t).unwrap(),
            _ => {
                fs::create_dir_all(t.parent().unwrap()).unwrap();
                let _sock = UnixListener::bind(&t).unwrap();
            }
        }
        let err = SandboxRuntime::probe(SandboxMode::PreferBwrapOrLandlock, &lean, &pfx, &stage)
            .unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (2, "sandbox"), "{n}: {err}");
        assert!(err.message.contains(w), "{n}: expected `{w}`, got: {err}");
    }
}
