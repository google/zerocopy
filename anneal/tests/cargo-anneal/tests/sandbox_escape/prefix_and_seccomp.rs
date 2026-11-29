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
