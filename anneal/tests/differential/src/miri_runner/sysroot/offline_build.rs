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
