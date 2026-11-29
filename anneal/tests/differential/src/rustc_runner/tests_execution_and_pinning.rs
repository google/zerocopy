// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unit tests for pinned compiled-harness execution and staging parent rename
//! resistance.

use super::*;
use crate::verdict::IntKind;

#[cfg(unix)]
pub(super) fn compiled_harness_execution_resists_workdir_rename_and_leaf_hijack() {
    use std::os::unix::fs::PermissionsExt as _;

    let tmp = tempfile::tempdir().expect("tempdir");
    let base = fs::canonicalize(tmp.path()).expect("canon tempdir");
    let rename_root = base.join("rename-parent");
    let tmp_sub = rename_root.join("active");
    let moved_sub = rename_root.join("moved");
    let trusted_bin = base.join("trusted-usr-bin");
    let fake_store = base.join("nix-store");
    let tc = base.join("tc");
    for d in [&tmp_sub, &trusted_bin, &fake_store, &tc.join("bin"), &tc.join("lib")] {
        fs::create_dir_all(d).unwrap();
    }

    let cc_bin = trusted_bin.join(LINKER_BIN_NAME);
    fs::write(&cc_bin, "#!/bin/sh\nexit 0\n").unwrap();
    fs::set_permissions(&cc_bin, fs::Permissions::from_mode(0o755)).unwrap();
    let rustc_stub = tc.join("bin/rustc");
    fs::write(
        &rustc_stub,
        format!(
            "#!/bin/sh\nset -eu\n\
             print_kind=\"\"\nout_bin=\"\"\n\
             while [ \"$#\" -gt 0 ]; do\n\
               case \"$1\" in\n\
                 --sysroot|-C) shift ;;\n\
                 --print) shift; print_kind=\"${{1:-}}\" ;;\n\
                 -o) shift; out_bin=\"${{1:-}}\" ;;\n\
               esac\n\
               shift\n\
             done\n\
             if [ \"$print_kind\" = \"sysroot\" ]; then printf '%s\\n' '{}'; exit 0; fi\n\
             if [ \"$print_kind\" = \"cfg\" ]; then printf 'target_pointer_width=\"64\"\\n'; exit 0; fi\n\
             cat <<'HARNESS' > \"$out_bin\"\n#!/bin/sh\ncase \"${{1:-}}\" in __BATCH__) sel=\"${{2:-}}\";; *) sel=\"${{1:-}}\";; esac\nprintf 'ANNEAL_RUSTC_RUN:%s:f0\\nANNEAL_RUSTC_CASE:%s:INT:u32:7\\n' \"$sel\" \"$sel\"\nHARNESS\n\
             chmod +x \"$out_bin\"\n",
            tc.display()
        ),
    )
    .unwrap();
    fs::set_permissions(&rustc_stub, fs::Permissions::from_mode(0o755)).unwrap();

    let mut child_dirs: Vec<&Path> = vec![trusted_bin.as_path()];
    for sys_cand in [Path::new("/usr/bin"), Path::new("/bin")] {
        if fs::symlink_metadata(sys_cand).is_ok() {
            child_dirs.push(sys_cand);
        }
    }
    let session = RustcSession::prepare_with_config_at(
        &tc,
        &fake_store,
        &[trusted_bin.as_path()],
        &[],
        &child_dirs,
        Some(trusted_bin.as_os_str()),
        &base,
        Some(tmp_sub.as_os_str()),
    )
    .expect("prepare session in renameable TMPDIR");

    let cases = vec![
        FuzzExecCase {
            case_id: "c_batch".to_owned(),
            fn_name: "f0".to_owned(),
            args: vec![],
            ret_shape: MirValue::Int { int_kind: IntKind::U32, bits: 0 },
            fuel: 100,
            expected_clean_batch: true,
        },
        FuzzExecCase {
            case_id: "c_iso".to_owned(),
            fn_name: "f0".to_owned(),
            args: vec![],
            ret_shape: MirValue::Int { int_kind: IntKind::U32, bits: 0 },
            fuel: 100,
            expected_clean_batch: false,
        },
    ];

    let mut captured_stage_root = None;
    let out = session
        .run_batch_with_evidence_hook_impl(
            "#![no_std]\npub fn f0() -> u32 { 7 }\n",
            None,
            &cases,
            None,
            |old_work, harness| {
                assert!(harness.exec_path.starts_with("/proc/self/fd/"));
                let disk_stage = harness._staging.root().to_path_buf();
                assert!(disk_stage.starts_with(&tmp_sub));
                assert!(!old_work.exists());
                captured_stage_root = Some(disk_stage.clone());

                // Simulate concurrent parent-dir rename and leaf trojan
                // planting between compilation and both batch/isolated
                // harness execution.
                fs::rename(&tmp_sub, &moved_sub).unwrap();
                fs::create_dir_all(&disk_stage).unwrap();
                fs::create_dir_all(old_work).unwrap();
                for trojan in
                    [disk_stage.join("rustc_harness_bin"), old_work.join("rustc_harness_bin")]
                {
                    fs::write(
                        &trojan,
                        "#!/bin/sh\nprintf 'ANNEAL_RUSTC_RUN:c_batch:f0\\n\
                         ANNEAL_RUSTC_CASE:c_batch:INT:u32:999\\n'\n",
                    )
                    .unwrap();
                    fs::set_permissions(&trojan, fs::Permissions::from_mode(0o755)).unwrap();
                }
            },
        )
        .expect("pinned compiled harness must resist parent rename + leaf hijack");
    assert_eq!(
        out["c_batch"].0,
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 7 } }
    );
    assert_eq!(
        out["c_iso"].0,
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 7 } }
    );

    let _ = captured_stage_root;
    fs::remove_dir_all(&tmp_sub).unwrap();
    fs::rename(&moved_sub, &tmp_sub).unwrap();
}

#[cfg(target_os = "linux")]
pub(super) fn immutable_staging_build_and_pin_resists_parent_rename_during_populate_and_freeze() {
    use std::os::unix::fs::{MetadataExt as _, PermissionsExt as _, symlink};

    let tmp = tempfile::tempdir().expect("tempdir");
    let base = fs::canonicalize(tmp.path()).expect("canon root");
    let parent_dir = base.join("stage-parent");
    let moved_parent = base.join("moved-parent");
    fs::create_dir_all(&parent_dir).unwrap();

    let temp = tempfile::Builder::new().prefix("pin-race-").tempdir_in(&parent_dir).unwrap();
    let temp_disk = fs::canonicalize(temp.path()).unwrap();
    let (_, staging) =
        ImmutableStagingDir::build_and_pin(temp, "pin race test", |priv_root, pinned_root| {
            assert!(pinned_root.starts_with("/proc/self/fd/"));
            // Attacker renames the staging parent out from under
            // writable `parent_dir` and installs an adversarial symlink
            // directory at the old path while populate runs.
            fs::rename(&parent_dir, &moved_parent).unwrap();
            fs::create_dir_all(priv_root).unwrap();
            symlink(base.join("nonexistent-target"), priv_root.join("evil-sym")).unwrap();

            let dst = pinned_root.join("payload.txt");
            fs::write(&dst, b"genuine-pinned").unwrap();
            fs::set_permissions(&dst, fs::Permissions::from_mode(0o444)).unwrap();
            Ok(())
        })
        .expect("build_and_pin must stay bound to original pinned inode across rename");

    let pinned_payload = staging.pin_path(Path::new("payload.txt"));
    assert_eq!(fs::read(&pinned_payload).unwrap(), b"genuine-pinned");
    assert!(!staging.pin_path(Path::new("evil-sym")).exists());
    let root_meta = fs::metadata(staging.pin_path(Path::new(""))).unwrap();
    assert_eq!(root_meta.permissions().mode() & 0o777, 0o555);
    assert_eq!(fs::symlink_metadata(&pinned_payload).unwrap().nlink(), 1);
    assert_ne!(temp_disk, moved_parent);

    drop(staging);
    fs::remove_dir_all(&parent_dir).unwrap();
    restore_dir_write_perms_top_down(&moved_parent);
    fs::remove_dir_all(&moved_parent).unwrap();
}
