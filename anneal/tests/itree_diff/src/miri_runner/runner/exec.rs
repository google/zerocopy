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

#[cfg(all(test, unix))]
mod tests {
    use std::os::unix::fs::PermissionsExt;

    use super::*;
    use crate::spec::{CaseCategory, ExpectedCaseClass, LeanProgramSpec, ReturnShape};

    fn dummy_case() -> TraceTestCase {
        TraceTestCase {
            id: "m".into(),
            category: CaseCategory::ScalarBitwise,
            pure_rust_source: "pub fn entry() {}".into(),
            traced_rust_source: None,
            entry_fn: "entry".into(),
            rust_arg_exprs: vec![],
            lean_args: vec![],
            ret_shape: ReturnShape::Unit,
            lean_program_spec: LeanProgramSpec::CapturedRust {
                crate_name: "k".into(),
                select_fn: "entry".into(),
            },
            metamorphic_inlined_twin: None,
            env_schedule: crate::trace_observer::EnvSchedule::default(),
            fuel: 32,
            spine_mode: crate::outcome::SpineCompareMode::OutcomeOnly,
            expected_class: ExpectedCaseClass::Agree,
            expected_ub: None,
            expected_conservative: None,
            disclosed_gap: None,
        }
    }

    #[test]
    fn run_case_checks_auth_token_arg_slots_ub_diag_and_launch_error() {
        let dir = tempfile::tempdir().unwrap();
        let sys = dir.path().join("sysroot");
        fs::create_dir_all(sys.join("bin")).unwrap();
        fs::create_dir_all(sys.join("lib")).unwrap();
        let miri = dir.path().join("mock-miri");
        let runner = MiriRunner {
            label: "lbl".into(),
            target: "x64".into(),
            miri_bin: miri.clone(),
            cargo_bin: None,
            rust_sysroot: sys.clone(),
            miri_sysroot: sys,
        };
        let case = dummy_case();
        let call = |b: &str| {
            let sh = format!(
                "#!/bin/sh\nremap=''\nprev=''\nfor a in \"$@\"; do\n  \
                 [ \"$prev\" = '--remap-path-prefix' ] && remap=\"$a\"\n  prev=\"$a\"\ndone\n\
                 src=\"${{remap%%=*}}\"\ntok=\"${{remap#*=}}\"\n\
                 [ -n \"$src\" ] && [ -n \"$tok\" ] && [ \"$src\" != \"$tok\" ] || exit 9\n\
                 [ -f \"$src/harness.rs\" ] && [ -d \"$src/tmp\" ] || exit 8\n{b}\n"
            );
            fs::write(&miri, sh).unwrap();
            fs::set_permissions(&miri, fs::Permissions::from_mode(0o755)).unwrap();
            runner.run_case(&case)
        };
        let pfx =
            "ANNEAL_ITREE_TRACE_JSON:{\"outcome_kind\":\"returned\",\"ret\":{\"kind\":\"unit\"}";
        let tail = "\"caller_locals_preserved\":true,\"untouched_alloc_bytes_preserved\":true,\"padding_mask_respected\":true,\"violations\":[],\"events\":[]}";
        let r_ok = call(&format!("printf '{pfx},\"boundary_slots\":[[16]],{tail}\\n'"));
        assert_eq!(r_ok.authority, "miri(lbl)");
        assert!(
            r_ok.tool_error.is_none() && matches!(r_ok.outcome, TerminalOutcome::Returned { .. })
        );
        let bad_slots = call(&format!("printf '{pfx},\"boundary_slots\":[[16],[16]],{tail}\\n'"));
        assert!(bad_slots.tool_error.is_some());
        let pre = "printf 'ANNEAL_ITREE_PRE_ENTRY:{\"boundary_slots\":[]}\\n'\n";
        let sum = "{\"$message_type\":\"diagnostic\",\"level\":\"error\",\"message\":\"aborting due to 1 previous error\"}";
        let ub = "{\"$message_type\":\"diagnostic\",\"level\":\"error\",\"message\":\"Undefined Behavior: deref\",\"children\":[{\"level\":\"help\",\"message\":\"performed an invalid operation, and caused Undefined Behavior\"}],\"rendered\":\"in ";
        let unauth = call(&format!(
            "{pre}printf '%s\\n%s\\n' '{ub}/unauth/harness.rs\"}}' '{sum}' >&2; exit 1"
        ));
        assert!(unauth.tool_error.is_some());
        let r_ub = call(&format!(
            "{pre}printf '%s\\n%s\\n' '{ub}'\"$tok\"'/harness.rs\"}}' '{sum}' >&2; exit 1"
        ));
        assert!(
            r_ub.tool_error.is_none() && matches!(r_ub.outcome, TerminalOutcome::FaultUb { .. })
        );
        let mut missing = runner;
        missing.miri_bin = dir.path().join("no-such-miri");
        assert!(missing.run_case(&case).tool_error.unwrap().contains("spawn Miri:"));
    }
}
