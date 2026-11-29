// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Child-process environment forwarding, dynamic-library and `PATH`
//! construction, and supervised `rustc` compile and run invocations.

use super::*;

mod environment;
mod supervised;

pub use environment::{
    PLATFORM_PROFILE_ENV_KEYS, PLATFORM_TEMP_ENV_KEYS, STANDARD_TOOL_ENV_KEYS,
    build_rustc_compile_invocation_with_env, build_rustc_run_invocation_with_env,
    ensure_invocation_temp_env, forward_env_keys_with_env,
    forward_platform_temp_and_profile_env_with_env, forward_standard_tool_env_with_env,
};
pub(super) use supervised::run_supervised;
pub use supervised::{run_supervised_retrying_busy, run_supervised_with_prefix};

/// Platform dynamic-library loader search-path variable matching
/// `anneal_testkit::Workspace::run_capture` (`DYLD_LIBRARY_PATH` on macOS,
/// `LD_LIBRARY_PATH` on other platforms).
#[cfg(target_os = "macos")]
pub const DYLIB_PATH_ENV_VAR: &str = "DYLD_LIBRARY_PATH";
/// Platform dynamic-library loader search-path variable matching
/// `anneal_testkit::Workspace::run_capture` (`DYLD_LIBRARY_PATH` on macOS,
/// `LD_LIBRARY_PATH` on other platforms).
#[cfg(not(target_os = "macos"))]
pub const DYLIB_PATH_ENV_VAR: &str = "LD_LIBRARY_PATH";

/// Prepend `primary` to any existing [`DYLIB_PATH_ENV_VAR`] entries using the
/// host platform's native path-list separator.
pub fn join_dylib_path(primary: &Path) -> OsString {
    join_dylib_path_with_existing(primary, env::var_os(DYLIB_PATH_ENV_VAR).as_deref())
}

/// Pure testable helper for [`join_dylib_path`].
pub fn join_dylib_path_with_existing(
    primary: &Path,
    existing: Option<&std::ffi::OsStr>,
) -> OsString {
    join_path_list_with_existing(primary, existing)
        .unwrap_or_else(|_| primary.as_os_str().to_os_string())
}

/// Prepend `primary_dir` to any existing `PATH` entries using the host
/// platform's native path-list separator so clean-environment subprocesses find
/// selected toolchain binaries and `<sysroot>/bin` `rustc_private` DLLs on
/// Windows ahead of ambient fallback directories.
pub fn build_child_path(primary_dir: &Path) -> Result<OsString, String> {
    join_path_list_with_existing(primary_dir, env::var_os("PATH").as_deref())
}

/// Pure testable helper for prepending `primary_dir` to an optional path-list
/// environment value.
pub fn join_path_list_with_existing(
    primary_dir: &Path,
    existing: Option<&std::ffi::OsStr>,
) -> Result<OsString, String> {
    let mut entries = vec![primary_dir.to_path_buf()];
    if let Some(ex) = existing.filter(|v| !v.is_empty()) {
        entries.extend(env::split_paths(ex));
    }
    env::join_paths(entries).map_err(|e| format!("join PATH: {e}"))
}

/// Write `contents` into `dest` atomically via a temporary file in `dest`'s
/// parent directory so crash/interruption never leaves a truncated stamp.
pub fn atomic_write_file(dest: &Path, contents: &[u8]) -> Result<(), String> {
    let parent = dest
        .parent()
        .ok_or_else(|| format!("destination path has no parent: {}", dest.display()))?;
    let mut tmp_file = tempfile::Builder::new()
        .prefix(".anneal-tmp-")
        .tempfile_in(parent)
        .map_err(|e| format!("create temp file in {}: {e}", parent.display()))?;
    tmp_file
        .write_all(contents)
        .and_then(|_| tmp_file.flush())
        .map_err(|e| format!("write temp file for {}: {e}", dest.display()))?;
    tmp_file.persist(dest).map_err(|e| format!("persist {}: {}", dest.display(), e.error))?;
    Ok(())
}
