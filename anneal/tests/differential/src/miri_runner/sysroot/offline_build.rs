// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Offline Miri sysroot staging and supervised `cargo miri setup` build.

use super::{super::*, *};

#[allow(clippy::too_many_arguments)]
pub(in crate::miri_runner) fn build_offline_miri_sysroot_in(
    cache: MiriCacheRoot<'_>,
    rust_sysroot: &Path,
    miri_bin: &Path,
    target_dir: &Path,
    ver_tag: &str,
    setup_sha: &str,
    ld_library_path: &str,
    ambient_path: Option<&OsStr>,
    validated_tmpdir: Option<&Path>,
    _work_dir: &Path,
) -> Result<(), String> {
    let rustc = rust_sysroot.join("bin/rustc");
    let cargo_bin = rust_sysroot.join("bin/cargo");
    if !cargo_bin.is_file() {
        return Err(format!("pinned sysroot lacks `bin/cargo`: {}", cargo_bin.display()));
    }

    let vendor_dir = rust_sysroot.join("lib/rustlib/src/rust/library/vendor");
    if !vendor_dir.is_dir() {
        return Err(format!(
            "pinned rust_sysroot lacks vendored `rust-src` crates at {}",
            vendor_dir.display()
        ));
    }

    let pinned_parent = match cache {
        MiriCacheRoot::Pinned(p) => Some(p.path()),
        MiriCacheRoot::Path(_) => None,
    };
    let parent = match &pinned_parent {
        Some(p) => p.as_path(),
        None => target_dir
            .parent()
            .ok_or_else(|| format!("target dir has no parent: {}", target_dir.display()))?,
    };
    let staging = tempfile::Builder::new()
        .prefix("miri-staging-")
        .tempdir_in(parent)
        .map_err(|e| format!("create Miri staging dir: {e}"))?;
    let scratch_cargo_home = if pinned_parent.is_some() {
        tempfile::Builder::new().prefix("miri-cargo-home-").tempdir_in(parent)
    } else {
        tempfile::Builder::new().prefix("miri-cargo-home-").tempdir()
    }
    .map_err(|e| format!("create offline Miri CARGO_HOME: {e}"))?;
    let scratch_home = if pinned_parent.is_some() {
        tempfile::Builder::new().prefix("miri-home-").tempdir_in(parent)
    } else {
        tempfile::Builder::new().prefix("miri-home-").tempdir()
    }
    .map_err(|e| format!("create offline Miri HOME: {e}"))?;
    let cargo_config = render_vendored_cargo_config(&vendor_dir)?;
    fs::write(scratch_cargo_home.path().join("config.toml"), cargo_config)
        .map_err(|e| format!("write offline Miri Cargo config.toml: {e}"))?;

    let joined_path = build_child_path(&rust_sysroot.join("bin"), ambient_path)?;
    let scratch_tmp = scratch_home.path().join("tmp");
    fs::create_dir_all(&scratch_tmp).map_err(|e| format!("create Miri scratch tmp: {e}"))?;

    let inv = Invocation::new(&cargo_bin, &["miri", "setup", "--target", PINNED_MIRI_TARGET])
        .env("PATH", joined_path)
        .env("HOME", scratch_home.path())
        .env("CARGO_HOME", scratch_cargo_home.path())
        .env("TMPDIR", &scratch_tmp)
        .env("RUSTC", &rustc)
        .env("MIRI", miri_bin)
        .env("MIRI_SYSROOT", staging.path())
        .env("CARGO_NET_OFFLINE", "true")
        .env("LD_LIBRARY_PATH", ld_library_path);

    let setup_timeout = effective_timeout_secs(MIRI_SETUP_TIMEOUT_SECS)?;
    let out = run_supervised_in_tmp(
        &inv,
        scratch_home.path(),
        Duration::from_secs(setup_timeout),
        validated_tmpdir,
        "miri setup",
    )?;
    match out.termination {
        Termination::Exited(status) if status.success() => {}
        other => {
            return Err(format!(
                "`cargo miri setup` failed ({}):\nstdout:\n{}\nstderr:\n{}",
                other.describe(),
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            ));
        }
    }

    let built_files = match cache {
        MiriCacheRoot::Pinned(p) => {
            let stage_name = staging.path().file_name().ok_or_else(|| {
                format!("Miri staging dir has no file name: {}", staging.path().display())
            })?;
            p.collect_rel_file_sha256s(
                Some(&Path::new(stage_name).join("lib/rustlib")),
                None,
                "built Miri lib/rustlib",
            )?
        }
        MiriCacheRoot::Path(_) => {
            let built_rustlib = staging.path().join("lib/rustlib");
            collect_rel_file_sha256s_nofollow(&built_rustlib, None, "built Miri lib/rustlib")?
        }
    };
    let expected_stamp = expected_miri_ready_stamp_json(ver_tag, setup_sha, built_files)?;
    write_new_miri_ready_stamp(staging.path(), &expected_stamp)?;

    match fs::symlink_metadata(target_dir) {
        Ok(meta) if meta.is_dir() => {
            fs::remove_dir_all(target_dir)
                .map_err(|e| format!("clean stale {}: {e}", target_dir.display()))?;
        }
        Ok(_) => {
            fs::remove_file(target_dir)
                .map_err(|e| format!("clean stale {}: {e}", target_dir.display()))?;
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => {
            return Err(format!("stat target Miri cache dir {}: {e}", target_dir.display()));
        }
    }
    let staged_path = staging.keep();
    fs::rename(&staged_path, target_dir).map_err(|e| {
        let _ = fs::remove_dir_all(&staged_path);
        format!("promote Miri sysroot {} -> {}: {e}", staged_path.display(), target_dir.display())
    })?;
    Ok(())
}

#[cfg(test)]
mod tests {
    #[cfg(unix)]
    use std::os::unix::{ffi::OsStrExt, fs::PermissionsExt};

    use super::*;

    fn mk_sysroot(root: &Path) -> (PathBuf, PathBuf, PathBuf) {
        let sysroot = root.join("sysroot");
        (sysroot.clone(), sysroot.join("bin"), sysroot.join("lib/rustlib/src/rust/library/vendor"))
    }

    fn run_build(root: &Path, sysroot: &Path, target: &Path) -> Result<(), String> {
        let miri = root.join("miri");
        build_offline_miri_sysroot_in(
            MiriCacheRoot::Path(root),
            sysroot,
            &miri,
            target,
            "vt",
            "sha",
            "",
            None,
            Some(root),
            root,
        )
    }

    #[cfg(unix)]
    fn write_fake_cargo(bin: &Path, body: &str) {
        fs::create_dir_all(bin).unwrap();
        let cargo = bin.join("cargo");
        fs::write(&cargo, format!("#!/bin/sh\nset -eu\n{body}\n")).unwrap();
        fs::set_permissions(&cargo, fs::Permissions::from_mode(0o755)).unwrap();
    }

    #[test]
    fn render_vendored_cargo_config_escapes_and_round_trips() {
        let raw = render_vendored_cargo_config(Path::new("/tmp/v\"e\\nd")).unwrap();
        let parsed: toml::Value = toml::from_str(&raw).unwrap();
        let src = &parsed["source"];
        assert_eq!(src["crates-io"]["replace-with"].as_str(), Some("vendored-sources"));
        assert_eq!(src["vendored-sources"]["directory"].as_str(), Some("/tmp/v\"e\\nd"));
        #[cfg(unix)]
        {
            let p = Path::new(OsStr::from_bytes(b"/tmp/\xff"));
            let v: toml::Value = toml::from_str(&render_vendored_cargo_config(p).unwrap()).unwrap();
            let dir = v["source"]["vendored-sources"]["directory"].as_str().unwrap();
            assert!(dir.contains('\u{fffd}'));
        }
    }

    #[test]
    fn build_child_path_prepends_bin_and_ignores_untrusted_ambient() {
        let bin = Path::new("/tmp/anneal_fake_sysroot_bin");
        for amb in [None, Some(OsStr::new("")), Some(OsStr::new("/untrusted/bin:rel/bin"))] {
            let parts: Vec<_> = env::split_paths(&build_child_path(bin, amb).unwrap()).collect();
            assert_eq!(parts[0], bin);
            assert!(!parts.iter().any(|p| p == Path::new("/untrusted/bin")));
            assert!(!parts.iter().any(|p| p == Path::new("rel/bin")));
            #[cfg(unix)]
            if Path::new("/usr/bin").is_dir() {
                assert!(parts.iter().any(|p| p == Path::new("/usr/bin")));
            }
        }
        #[cfg(unix)]
        if Path::new("/usr/bin").is_dir() {
            let out = build_child_path(Path::new("/usr/bin"), None).unwrap();
            let parts: Vec<_> = env::split_paths(&out).collect();
            assert_eq!(parts.iter().filter(|p| *p == Path::new("/usr/bin")).count(), 1);
        }
    }

    #[test]
    fn build_offline_miri_sysroot_in_validates_inputs_and_reports_cargo_failure() {
        let tmp = tempfile::tempdir().unwrap();
        let root = fs::canonicalize(tmp.path()).unwrap();
        let (sysroot, bin, vendor) = mk_sysroot(&root);
        let target = root.join("target");
        let missing_cargo = "pinned sysroot lacks `bin/cargo`:";
        let missing_vendor = "pinned rust_sysroot lacks vendored `rust-src` crates at";
        assert!(run_build(&root, &sysroot, &target).unwrap_err().contains(missing_cargo));
        fs::create_dir_all(bin.join("cargo")).unwrap();
        assert!(run_build(&root, &sysroot, &target).unwrap_err().contains(missing_cargo));
        fs::remove_dir(bin.join("cargo")).unwrap();
        fs::write(bin.join("cargo"), "").unwrap();
        assert!(run_build(&root, &sysroot, &target).unwrap_err().contains(missing_vendor));
        fs::create_dir_all(vendor.parent().unwrap()).unwrap();
        fs::write(&vendor, "").unwrap();
        assert!(run_build(&root, &sysroot, &target).unwrap_err().contains(missing_vendor));
        #[cfg(unix)]
        {
            fs::remove_file(&vendor).unwrap();
            fs::create_dir_all(&vendor).unwrap();
            write_fake_cargo(&bin, "echo fake_out\necho fake_err >&2\nexit 7");
            let err = run_build(&root, &sysroot, &target).unwrap_err();
            assert!(err.contains("`cargo miri setup` failed"));
            assert!(err.contains("fake_out") && err.contains("fake_err"));
            assert!(!target.exists());
        }
    }

    #[cfg(unix)]
    #[test]
    fn build_offline_miri_sysroot_in_stages_promotes_and_cleans_stale_target() {
        let tmp = tempfile::tempdir().unwrap();
        let root = fs::canonicalize(tmp.path()).unwrap();
        let (sysroot, bin, vendor) = mk_sysroot(&root);
        fs::create_dir_all(&vendor).unwrap();
        write_fake_cargo(
            &bin,
            "[ \"$CARGO_NET_OFFLINE\" = true ]\n[ -n \"$MIRI_SYSROOT\" ]\n\
             grep -q vendored-sources \"$CARGO_HOME/config.toml\"\n\
             mkdir -p \"$MIRI_SYSROOT/lib/rustlib\"\n\
             printf ok > \"$MIRI_SYSROOT/lib/rustlib/dummy.rlib\"",
        );
        let target = root.join("target_sysroot");
        let stale_dir = target.join("stale");
        fs::create_dir_all(&stale_dir).unwrap();
        fs::write(stale_dir.join("old.txt"), "old").unwrap();
        run_build(&root, &sysroot, &target).unwrap();
        assert!(!target.join("stale").exists() && target.join("lib/rustlib/dummy.rlib").is_file());
        let raw = fs::read_to_string(target.join(".anneal-miri-ready")).unwrap();
        let stamp: MiriSysrootStamp = serde_json::from_str(&raw).unwrap();
        assert_eq!(stamp.version, MIRI_SYSROOT_STAMP_VERSION);
        assert_eq!((stamp.ver_tag.as_str(), stamp.setup_sha.as_str()), ("vt", "sha"));
        assert!(stamp.files.contains_key("dummy.rlib"));
        fs::remove_dir_all(&target).unwrap();
        fs::write(&target, "stale_file").unwrap();
        run_build(&root, &sysroot, &target).unwrap();
        assert!(target.is_dir() && target.join("lib/rustlib/dummy.rlib").is_file());
        assert!(target.join(".anneal-miri-ready").is_file());
    }
}
