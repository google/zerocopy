// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Running one generated harness under Miri and classifying the result.

use super::*;

#[allow(clippy::too_many_arguments)]
fn invoke_single_miri(
    miri_bin: &Path,
    miri_sysroot: &Path,
    ld_path: &str,
    path_env: &OsString,
    harness_path: &Path,
    bridge_rlib: &Path,
    corpus_dir: &Path,
    selector: &str,
    mute_target_io: bool,
) -> Result<(Option<i32>, String, String), ObservedOutcome> {
    let bridge_dir = bridge_rlib.parent().unwrap_or_else(|| Path::new("/"));
    let mut inv = Invocation::new(
        miri_bin,
        &["--edition=2024", "--target", PINNED_MIRI_TARGET, "--error-format=json"],
    )
    .arg("--sysroot")
    .arg(miri_sysroot)
    .arg("-C")
    .arg("opt-level=0")
    .arg("-C")
    .arg("debug-assertions=no")
    .arg("-C")
    .arg("overflow-checks=no")
    .arg("-Zmiri-tree-borrows")
    .arg("-Zmiri-seed=0");
    if mute_target_io {
        inv = inv.arg("-Zmiri-mute-stdout-stderr");
    }
    inv = inv
        .arg("--crate-name")
        .arg("harness")
        .arg("--extern")
        .arg(format!("bridge={}", bridge_rlib.display()))
        .arg("-L")
        .arg(bridge_dir)
        .arg("-L")
        .arg(corpus_dir)
        .arg(harness_path)
        .arg("--")
        .arg(selector)
        .env("LD_LIBRARY_PATH", ld_path)
        .env("PATH", path_env);
    if let Some(tmp) = env::var_os("TMPDIR").filter(|v| !v.is_empty()) {
        inv = inv.env("TMPDIR", tmp);
    }

    let case_timeout = effective_timeout_secs(MIRI_CASE_TIMEOUT_SECS)
        .map_err(|detail| ObservedOutcome::ToolError { detail })?;
    let work_dir = harness_path.parent().unwrap_or_else(|| Path::new("/"));
    let out = run_supervised(&inv, work_dir, case_timeout, selector)
        .map_err(|detail| ObservedOutcome::ToolError { detail })?;
    let exit_code = match out.termination {
        Termination::Exited(status) => status.code(),
        Termination::TimedOut(status) => {
            return Err(ObservedOutcome::ToolError {
                detail: format!("miri timed out after {case_timeout}s for {selector} ({status})"),
            });
        }
        Termination::LaunchFailed(err) => {
            return Err(ObservedOutcome::ToolError {
                detail: format!("spawn miri for {selector}: {err}"),
            });
        }
    };
    Ok((
        exit_code,
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    ))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn run_single_miri(
    miri_bin: &Path,
    miri_sysroot: &Path,
    ld_path: &str,
    path_env: &OsString,
    harness_path: &Path,
    bridge_rlib: &Path,
    corpus_dir: &Path,
    selector: &str,
    expected_token: Option<&str>,
) -> ObservedOutcome {
    let (exit_code, stdout, stderr) = match invoke_single_miri(
        miri_bin,
        miri_sysroot,
        ld_path,
        path_env,
        harness_path,
        bridge_rlib,
        corpus_dir,
        selector,
        false,
    ) {
        Ok(res) => res,
        Err(err) => return err,
    };
    if exit_code == Some(0) {
        return parse_miri_output_with_token(exit_code, &stdout, &stderr, expected_token);
    }
    // Non-zero exits re-run with `-Zmiri-mute-stdout-stderr` so Miri's host
    // diagnostics arrive over a channel fixture code cannot write.
    let (muted_exit, _muted_stdout, muted_stderr) = match invoke_single_miri(
        miri_bin,
        miri_sysroot,
        ld_path,
        path_env,
        harness_path,
        bridge_rlib,
        corpus_dir,
        selector,
        true,
    ) {
        Ok(res) => res,
        Err(err) => return err,
    };
    if muted_exit == Some(0) {
        return ObservedOutcome::ToolError {
            detail: format!(
                "Miri non-zero exit ({exit_code:?}) for {selector} did not reproduce under -Zmiri-mute-stdout-stderr"
            ),
        };
    }
    parse_miri_output_with_token(muted_exit, "", &muted_stderr, expected_token)
}
