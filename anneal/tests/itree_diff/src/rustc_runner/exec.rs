// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Dual `-C opt-level=0` / `-C opt-level=2` compilation and execution for
//! `RustcRunner`.

use super::*;

impl RustcRunner {
    /// Compile and run `case` at both `-C opt-level=0` and `-C opt-level=2`.
    pub fn run_dual(&self, case: &TraceTestCase) -> RustcDualResult {
        let tmp = match tempfile::Builder::new().prefix("anneal-itree-rustc-").tempdir() {
            Ok(d) => d,
            Err(e) => {
                let err = format!("create temp dir for rustc runner: {e}");
                return RustcDualResult {
                    o0: AuthorityRunResult::tool_error("rustc-O0", &err),
                    o2: AuthorityRunResult::tool_error("rustc-O2", &err),
                    parity_ok: false,
                    skipped_for_ub: false,
                    mismatch_detail: Some(err),
                };
            }
        };

        let harness_src = render_standalone_rust_harness(case);
        let src_path = tmp.path().join("harness.rs");
        if let Err(e) = fs::write(&src_path, &harness_src) {
            let err = format!("write harness {}: {e}", src_path.display());
            return RustcDualResult {
                o0: AuthorityRunResult::tool_error("rustc-O0", &err),
                o2: AuthorityRunResult::tool_error("rustc-O2", &err),
                parity_ok: false,
                skipped_for_ub: false,
                mismatch_detail: Some(err),
            };
        }

        let expected_entry_slots = case.rust_arg_exprs.len();
        let o0 = self.compile_and_run_opt(tmp.path(), &src_path, 0, Some(expected_entry_slots));
        let o2 = self.compile_and_run_opt(tmp.path(), &src_path, 2, Some(expected_entry_slots));

        let (parity_ok, mismatch_detail) = if o0.tool_error.is_some() || o2.tool_error.is_some() {
            (false, Some(format!("tool error: O0={:?}, O2={:?}", o0.tool_error, o2.tool_error)))
        } else if !o0.outcome.semantically_eq(&o2.outcome) {
            (
                false,
                Some(format!(
                    "O0 vs O2 outcome mismatch: O0={:?}, O2={:?}",
                    o0.outcome, o2.outcome
                )),
            )
        } else if let Err(msg) =
            compare_spines("rustc-O0", &o0.spine, "rustc-O2", &o2.spine, case.spine_mode)
        {
            (false, Some(msg))
        } else if !o0.caller_frame_law.is_satisfied() || !o2.caller_frame_law.is_satisfied() {
            (
                false,
                Some(format!(
                    "caller frame law failed: O0={:?}, O2={:?}",
                    o0.caller_frame_law.violations, o2.caller_frame_law.violations
                )),
            )
        } else {
            (true, None)
        };

        RustcDualResult { o0, o2, parity_ok, skipped_for_ub: false, mismatch_detail }
    }

    fn compile_and_run_opt(
        &self,
        work_dir: &Path,
        src_path: &Path,
        opt_level: u8,
        expected_entry_slots: Option<usize>,
    ) -> AuthorityRunResult {
        let auth_name = format!("rustc-O{opt_level}");
        let start = Instant::now();
        let bin_path = work_dir.join(exe_name(&format!("harness_o{opt_level}")));

        let sysroot_child_path = match &self.sysroot {
            Some(sr) => match build_child_path(&sr.join("bin")) {
                Ok(p) => Some(p),
                Err(detail) => return AuthorityRunResult::tool_error(&auth_name, detail),
            },
            None => env::var_os("PATH"),
        };

        let scratch_tmp = work_dir.join("tmp");
        if let Err(e) = fs::create_dir_all(&scratch_tmp) {
            return AuthorityRunResult::tool_error(
                &auth_name,
                format!("create rustc scratch temp {}: {e}", scratch_tmp.display()),
            );
        }

        let compile_inv = build_rustc_compile_invocation_with_env(
            &self.rustc_bin,
            &self.host_target,
            opt_level,
            src_path,
            &bin_path,
            self.sysroot.as_deref(),
            sysroot_child_path.as_deref(),
            Some(&scratch_tmp),
            |k| env::var_os(k),
        );

        let compile_out = match run_supervised(&compile_inv, work_dir, RUSTC_COMPILE_TIMEOUT_SECS) {
            Ok(out) => out,
            Err(detail) => return AuthorityRunResult::tool_error(&auth_name, detail),
        };
        match compile_out.termination {
            Termination::Exited(status) if status.success() => {}
            other => {
                return AuthorityRunResult::tool_error(
                    &auth_name,
                    format!(
                        "rustc -O{opt_level} compile failed ({}): {}",
                        other.describe(),
                        String::from_utf8_lossy(&compile_out.stderr)
                    ),
                );
            }
        }

        let run_inv = build_rustc_run_invocation_with_env(
            &bin_path,
            self.sysroot.as_deref(),
            sysroot_child_path.as_deref(),
            Some(&scratch_tmp),
            |k| env::var_os(k),
        );
        let run_out = match run_supervised(&run_inv, work_dir, RUSTC_RUN_TIMEOUT_SECS) {
            Ok(out) => out,
            Err(detail) => return AuthorityRunResult::tool_error(&auth_name, detail),
        };
        let elapsed_ms = start.elapsed().as_millis() as u64;
        let stdout = String::from_utf8_lossy(&run_out.stdout);
        let stderr = String::from_utf8_lossy(&run_out.stderr);

        match run_out.termination {
            Termination::Exited(status) => {
                #[cfg(unix)]
                let signal = {
                    use std::os::unix::process::ExitStatusExt;
                    status.signal()
                };
                #[cfg(not(unix))]
                let signal: Option<i32> = None;

                parse_rustc_run_output_with_expected_args(
                    &auth_name,
                    status.code(),
                    signal,
                    &stdout,
                    &stderr,
                    elapsed_ms,
                    expected_entry_slots,
                )
            }
            Termination::TimedOut(status) => AuthorityRunResult::tool_error(
                &auth_name,
                format!("timed out after {RUSTC_RUN_TIMEOUT_SECS}s ({status})"),
            ),
            Termination::LaunchFailed(err) => {
                AuthorityRunResult::tool_error(&auth_name, format!("launch failed: {err}"))
            }
        }
    }
}
