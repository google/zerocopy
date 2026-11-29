// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Miri test-case execution and authenticated output parsing.

use super::*;

impl MiriRunner {
    /// Execute one [`TraceTestCase`] under Miri with Tree Borrows enabled and
    /// `-C overflow-checks=no` matching Anneal's MIR capture profile.
    pub fn run_case(&self, case: &TraceTestCase) -> AuthorityRunResult {
        let auth_name = format!("miri({})", self.label);
        let start = Instant::now();
        let tmp = match tempfile::Builder::new().prefix("anneal-itree-miri-").tempdir() {
            Ok(d) => d,
            Err(e) => {
                return AuthorityRunResult::tool_error(
                    &auth_name,
                    format!("create Miri tempdir: {e}"),
                );
            }
        };

        let canon_tmp = match fs::canonicalize(tmp.path()) {
            Ok(p) => p,
            Err(e) => {
                return AuthorityRunResult::tool_error(
                    &auth_name,
                    format!("canonicalize Miri tempdir {}: {e}", tmp.path().display()),
                );
            }
        };
        let auth_token = generate_miri_auth_token(&canon_tmp);
        let remap_arg = format!("{}={auth_token}", canon_tmp.display());

        let harness_src = render_standalone_rust_harness(case);
        let harness_path = canon_tmp.join("harness.rs");
        if let Err(e) = fs::write(&harness_path, &harness_src) {
            return AuthorityRunResult::tool_error(
                &auth_name,
                format!("write Miri harness {}: {e}", harness_path.display()),
            );
        }

        let path_env = match build_child_path(&self.rust_sysroot.join("bin")) {
            Ok(p) => p,
            Err(detail) => return AuthorityRunResult::tool_error(&auth_name, detail),
        };
        let scratch_tmp = canon_tmp.join("tmp");
        if let Err(e) = fs::create_dir_all(&scratch_tmp) {
            return AuthorityRunResult::tool_error(
                &auth_name,
                format!("create Miri scratch temp {}: {e}", scratch_tmp.display()),
            );
        }
        let inv = build_miri_run_invocation_with_env(
            &self.miri_bin,
            &self.target,
            &remap_arg,
            &self.miri_sysroot,
            &harness_path,
            &join_dylib_path(&self.rust_sysroot.join("lib")),
            &path_env,
            Some(&scratch_tmp),
            |k| env::var_os(k),
        );

        let out = match run_supervised(&inv, &canon_tmp, MIRI_RUN_TIMEOUT_SECS) {
            Ok(o) => o,
            Err(detail) => return AuthorityRunResult::tool_error(&auth_name, detail),
        };
        let elapsed_ms = start.elapsed().as_millis() as u64;
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);

        match out.termination {
            Termination::Exited(status) => {
                #[cfg(unix)]
                let signal = {
                    use std::os::unix::process::ExitStatusExt;
                    status.signal()
                };
                #[cfg(not(unix))]
                let signal: Option<i32> = None;

                parse_miri_run_output_authenticated(
                    &auth_name,
                    status.code(),
                    signal,
                    &stdout,
                    &stderr,
                    elapsed_ms,
                    Some(case.rust_arg_exprs.len()),
                    Some(&auth_token),
                )
            }
            Termination::TimedOut(status) => AuthorityRunResult::tool_error(
                &auth_name,
                format!("Miri timed out after {MIRI_RUN_TIMEOUT_SECS}s ({status})"),
            ),
            Termination::LaunchFailed(err) => {
                AuthorityRunResult::tool_error(&auth_name, format!("spawn Miri: {err}"))
            }
        }
    }
}
