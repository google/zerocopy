// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Subprocess probes for Miri sysroot, `rustup` sysroot, and version commands.

use super::*;

/// Query `<miri_bin> --print sysroot` with a bounded timeout and return its
/// canonicalized compiler sysroot directory path so explicit Miri overrides
/// never silently pair with a skewed compiler or capture sysroot.
pub fn query_miri_sysroot(miri_bin: &Path) -> Result<PathBuf, String> {
    query_miri_sysroot_with_timeout(miri_bin, crate::rustc_runner::DISCOVERY_PROBE_TIMEOUT_SECS)
}

/// Timeout-parameterized variant of [`query_miri_sysroot`].
pub fn query_miri_sysroot_with_timeout(
    miri_bin: &Path,
    timeout_secs: u64,
) -> Result<PathBuf, String> {
    if !miri_bin.is_file() {
        return Err(format!("missing `miri` executable at {}", miri_bin.display()));
    }
    let dylib = miri_bin
        .parent()
        .and_then(Path::parent)
        .map(|p| p.join("lib"))
        .filter(|p| p.is_dir())
        .map(|lib_dir| join_dylib_path(&lib_dir));
    let out = run_probe_supervised_with_timeout(
        miri_bin,
        &["--print", "sysroot"],
        dylib.as_deref(),
        true,
        timeout_secs,
    )
    .map_err(|e| format!("invoke `{} --print sysroot`: {e}", miri_bin.display()))?;
    if !out.status.success() {
        return Err(format!(
            "`{} --print sysroot` failed ({}): {}",
            miri_bin.display(),
            out.status,
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let stdout = String::from_utf8(out.stdout)
        .map_err(|e| format!("invalid UTF-8 from `{} --print sysroot`: {e}", miri_bin.display()))?;
    let trimmed = stdout.trim();
    if trimmed.is_empty() {
        return Err(format!("`{} --print sysroot` returned empty stdout", miri_bin.display()));
    }
    fs::canonicalize(trimmed).map_err(|e| {
        format!("canonicalize sysroot `{trimmed}` reported by `{}`: {e}", miri_bin.display())
    })
}

pub(super) fn query_rustup_sysroot(toolchain: &str) -> Result<PathBuf, String> {
    let out = run_probe_supervised(
        Path::new("rustup"),
        &["run", toolchain, "rustc", "--print", "sysroot"],
        None,
        false,
    )
    .map_err(|e| format!("invoke rustup for `{toolchain}`: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "rustup toolchain `{toolchain}` unavailable: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let text = String::from_utf8(out.stdout)
        .map_err(|e| format!("invalid UTF-8 from rustup sysroot: {e}"))?;
    fs::canonicalize(text.trim()).map_err(|e| format!("canonicalize `{toolchain}` sysroot: {e}"))
}

pub(in crate::miri_runner) fn run_version_cmd(
    bin: &Path,
    args: &[&str],
    dylib_search_path: &std::ffi::OsStr,
) -> Result<String, String> {
    if !bin.is_file() {
        return Err(format!("missing executable {}", bin.display()));
    }
    let out = run_probe_supervised(bin, args, Some(dylib_search_path), true)
        .map_err(|e| format!("run `{} {}`: {e}", bin.display(), args.join(" ")))?;
    if !out.status.success() {
        return Err(format!(
            "`{} {}` failed: {}",
            bin.display(),
            args.join(" "),
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}
