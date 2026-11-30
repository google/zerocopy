// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Process-group supervision and log-bundle execution.

use std::{
    collections::BTreeMap,
    fs::{self, File},
    path::Path,
    process::{Command, Stdio},
    time::Duration,
};

use serde_json::json;

use super::{
    Invocation, ProcessOutcome, Termination, ensure_child_subreaper,
    files::{path_utf8, reject_symlink_components, write_json, write_regular_file},
    reproduce::reproduce_script,
    supervise::supervise_child,
};
use crate::TestResult;

/// Supervises isolated process-group invocations with file-backed stdio and
/// deterministic replay bundle generation.
#[derive(Clone, Debug)]
pub struct ProcessSupervisor {
    timeout: Duration,
}

impl ProcessSupervisor {
    /// Create a supervisor enforcing `timeout` on every invocation.
    pub fn new(timeout: Duration) -> TestResult<Self> {
        if timeout.is_zero() {
            return Err("process timeout must be positive".into());
        }
        ensure_child_subreaper()?;
        Ok(Self { timeout })
    }

    /// Execute `invocation` with `current_dir = work_dir` and emit
    /// `invocation.json`, `outcome.json`, `stdout`, `stderr`, and
    /// `reproduce.py`
    /// under `log_dir` (which must not already exist).
    pub fn run(
        &self,
        invocation: &Invocation,
        work_dir: &Path,
        log_dir: &Path,
        run_root: &Path,
    ) -> TestResult<ProcessOutcome> {
        self.run_at_depth(invocation, work_dir, log_dir, run_root, 2)
    }

    pub(crate) fn run_at_depth(
        &self,
        invocation: &Invocation,
        work_dir: &Path,
        log_dir: &Path,
        run_root: &Path,
        parents_depth: usize,
    ) -> TestResult<ProcessOutcome> {
        ensure_child_subreaper()?;
        if !invocation.executable.is_absolute() {
            return Err(format!(
                "tool path must be absolute: {}",
                invocation.executable.display()
            ));
        }
        reject_symlink_components(log_dir)?;
        let parent = log_dir
            .parent()
            .ok_or_else(|| format!("log directory has no parent: {}", log_dir.display()))?;
        fs::create_dir_all(parent)
            .map_err(|error| format!("create command log parent: {error}"))?;
        fs::create_dir(log_dir)
            .map_err(|error| format!("create {}: {error}", log_dir.display()))?;

        let exe_str = path_utf8(&invocation.executable, "executable")?;
        let work_str = path_utf8(work_dir, "working_directory")?;
        let root_str = path_utf8(run_root, "original_run_root")?;
        let args_utf8: Vec<&str> = invocation
            .arguments
            .iter()
            .map(|a| {
                a.to_str().ok_or_else(|| {
                    format!("command argument is not valid UTF-8: {a:?}")
                })
            })
            .collect::<TestResult<Vec<_>>>()?;
        let mut env_utf8 = BTreeMap::new();
        for (k, v) in &invocation.environment {
            let ks = k
                .to_str()
                .ok_or_else(|| format!("env key is not valid UTF-8: {k:?}"))?;
            let vs = v
                .to_str()
                .ok_or_else(|| format!("env value for {ks} is not valid UTF-8: {v:?}"))?;
            env_utf8.insert(ks, vs);
        }

        write_json(
            &log_dir.join("invocation.json"),
            &json!({
                "executable": exe_str,
                "arguments": args_utf8,
                "working_directory": work_str,
                "environment": env_utf8,
                "original_run_root": root_str,
            }),
        )?;
        write_regular_file(
            &log_dir.join("reproduce.py"),
            reproduce_script(parents_depth).as_bytes(),
        )?;

        let stdout_path = log_dir.join("stdout");
        let stderr_path = log_dir.join("stderr");
        let stdout_file = File::create(&stdout_path)
            .map_err(|error| format!("create {}: {error}", stdout_path.display()))?;
        let stderr_file = File::create(&stderr_path)
            .map_err(|error| format!("create {}: {error}", stderr_path.display()))?;

        let mut command = Command::new(&invocation.executable);
        command
            .args(&invocation.arguments)
            .current_dir(work_dir)
            .env_clear()
            .envs(&invocation.environment)
            .stdin(Stdio::null())
            .stdout(stdout_file)
            .stderr(stderr_file);
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            command.process_group(0);
        }

        let termination = match command.spawn() {
            Err(error) => Termination::LaunchFailed(error.to_string()),
            Ok(child) => supervise_child(child, self.timeout, log_dir)?,
        };

        let observed = termination.describe();
        write_json(&log_dir.join("outcome.json"), &termination.metadata()).map_err(
            |error| {
                format!(
                    "{} {:?}: {observed}; retain process outcome: {error}",
                    invocation.executable.display(),
                    invocation.arguments
                )
            },
        )?;
        let stdout = fs::read(&stdout_path).map_err(|error| {
            format!("read {} after {observed}: {error}", stdout_path.display())
        })?;
        let stderr = fs::read(&stderr_path).map_err(|error| {
            format!("read {} after {observed}: {error}", stderr_path.display())
        })?;

        Ok(ProcessOutcome {
            invocation: invocation.clone(),
            working_directory: work_dir.to_path_buf(),
            log_dir: log_dir.to_path_buf(),
            termination,
            stdout,
            stderr,
        })
    }
}

#[cfg(test)]
mod tests {
    #[cfg(unix)]
    use std::{ffi::OsString, os::unix::ffi::OsStringExt, os::unix::fs::symlink};
    use std::{fs, path::PathBuf};

    use serde_json::Value;
    use tempfile::{TempDir, tempdir};

    use super::*;

    fn fixture() -> (TempDir, PathBuf, ProcessSupervisor) {
        let tmp = tempdir().unwrap();
        let root = fs::canonicalize(tmp.path()).unwrap();
        let sup = ProcessSupervisor::new(Duration::from_secs(5)).unwrap();
        (tmp, root, sup)
    }

    fn read_json(path: &Path) -> Value {
        serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap()
    }

    #[test]
    fn new_rejects_zero_timeout_and_accepts_positive() {
        let err = ProcessSupervisor::new(Duration::ZERO).unwrap_err();
        assert_eq!(err, "process timeout must be positive");
        assert!(ProcessSupervisor::new(Duration::from_millis(50)).is_ok());
    }

    #[test]
    fn run_rejects_relative_executable_and_bad_log_dirs() {
        let (_tmp, root, sup) = fixture();
        let r = root.as_path();
        let rel = Invocation::new("relative_bin", &[]);
        let err = sup.run(&rel, r, &r.join("r"), r).unwrap_err();
        assert!(err.contains("tool path must be absolute:"), "got: {err}");
        let abs = Invocation::new("/bin/sh", &["-c", "true"]);
        let existing = r.join("existing");
        fs::create_dir(&existing).unwrap();
        assert!(sup.run(&abs, r, &existing, r).unwrap_err().contains("create "));
        #[cfg(unix)]
        {
            let link = r.join("link_parent");
            symlink(&existing, &link).unwrap();
            let err = sup.run(&abs, r, &link.join("child"), r).unwrap_err();
            assert!(err.contains("symlink"), "got: {err}");
            assert!(!existing.join("child").exists());
        }
    }

    #[cfg(unix)]
    #[test]
    fn run_rejects_non_utf8_inputs() {
        let (_tmp, root, sup) = fixture();
        let r = root.as_path();
        let bad = OsString::from_vec(vec![0xff]);
        let bad_p = PathBuf::from(&bad);
        let ok = Invocation::new("/bin/sh", &[]);
        let arg = Invocation::with_os_args("/bin/sh", [&bad]);
        let chk = |inv: &Invocation, wd: &Path, l: &str, rr: &Path, want: &str| {
            assert!(sup.run(inv, wd, &r.join(l), rr).unwrap_err().contains(want));
        };
        chk(&ok, &bad_p, "l1", r, "working_directory path is not valid UTF-8");
        chk(&ok, r, "l2", &bad_p, "original_run_root path is not valid UTF-8");
        chk(&arg, r, "l3", r, "command argument is not valid UTF-8");
        chk(&ok.clone().env(&bad, "v"), r, "l4", r, "env key is not valid UTF-8");
        chk(&ok.clone().env("KEY", &bad), r, "l5", r, "env value for KEY is not valid UTF-8");
    }

    #[cfg(unix)]
    #[test]
    fn run_emits_bundle_isolates_env_and_records_launch_failure() {
        assert!(std::env::vars_os().any(|(k, _)| k != "ANNEAL_KEEP"));
        let (_tmp, root, sup) = fixture();
        let repro = |d: &Path| fs::read_to_string(d.join("reproduce.py")).unwrap();
        let log_a = root.join("logs/a");
        let env_inv = Invocation::new("/usr/bin/env", &[]).env("ANNEAL_KEEP", "ok");
        let out_a = sup.run(&env_inv, &root, &log_a, &root).unwrap();
        assert!(matches!(out_a.termination, Termination::Exited(s) if s.success()));
        assert_eq!((&out_a.stdout, &out_a.stderr), (&b"ANNEAL_KEEP=ok\n".to_vec(), &Vec::new()));
        assert!(repro(&log_a).contains("here.parents[2]"));
        let inv_json = read_json(&log_a.join("invocation.json"));
        assert_eq!(inv_json["executable"], "/usr/bin/env");
        assert_eq!(inv_json["environment"]["ANNEAL_KEEP"], "ok");
        assert_eq!(inv_json["original_run_root"], root.to_string_lossy().as_ref());
        let out_json = read_json(&log_a.join("outcome.json"));
        assert_eq!((&out_json["kind"], &out_json["code"]), (&json!("exited"), &json!(0)));
        let log_b = root.join("logs/b");
        let stdio_inv = Invocation::new("/bin/sh", &["-c", "printf out; printf err >&2"]);
        let out_b = sup.run_at_depth(&stdio_inv, &root, &log_b, &root, 4).unwrap();
        assert_eq!((out_b.stdout.as_slice(), out_b.stderr.as_slice()), (&b"out"[..], &b"err"[..]));
        assert!(repro(&log_b).contains("here.parents[4]"));
        let log_c = root.join("logs/c");
        let missing = Invocation::new("/nonexistent/anneal_testkit_missing_bin", &[]);
        let out_c = sup.run(&missing, &root, &log_c, &root).unwrap();
        assert!(matches!(out_c.termination, Termination::LaunchFailed(_)));
        let fail_json = read_json(&log_c.join("outcome.json"));
        assert_eq!(fail_json["kind"], "launch_failed");
        assert!(!fail_json["error"].as_str().unwrap_or_default().is_empty());
        assert!(log_c.join("stdout").is_file() && log_c.join("stderr").is_file());
    }
}
