// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Process-group and subreaper subprocess supervision with replay fidelity.
//!
//! Replaces direct-child-only timeouts with process-group isolation
//! (`CommandExt::process_group(0)`), Linux `PR_SET_CHILD_SUBREAPER` grandchild
//! adoption, and synchronous `-pgid` reaping until `ECHILD`. Every executed
//! command writes `invocation.json`, `outcome.json`, `stdout`, `stderr`, and a
//! signal-forwarding `reproduce.py` wrapper into a fresh log slot.

use std::collections::BTreeMap;
use std::ffi::{OsStr, OsString};
use std::fs::{self, File};
use std::path::{Component, Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

use serde_json::{Value, json};

use crate::TestResult;

mod files;
mod reproduce;
mod supervise;
#[cfg(all(test, target_os = "linux"))]
mod tests;

pub(crate) use self::files::validate_single_component;
pub use self::files::{reject_symlink_components, write_json, write_regular_file};
use self::{files::*, reproduce::*, supervise::*};

/// Caller-supplied command description with complete explicit environment.
///
/// The caller chooses the complete environment (`env_clear()` before applying
/// `environment`); the runner never searches `PATH`.
#[derive(Clone, Debug)]
pub struct Invocation {
    pub executable: PathBuf,
    pub arguments: Vec<OsString>,
    pub environment: BTreeMap<OsString, OsString>,
}

impl Invocation {
    /// Construct an invocation for an absolute `executable` path with
    /// explicit `arguments` and an initially empty environment.
    pub fn new(executable: impl Into<PathBuf>, arguments: &[&str]) -> Self {
        Self {
            executable: executable.into(),
            arguments: arguments.iter().map(OsString::from).collect(),
            environment: BTreeMap::new(),
        }
    }

    /// Construct an invocation from arbitrary `OsStr` arguments.
    pub fn with_os_args<I, S>(executable: impl Into<PathBuf>, arguments: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: AsRef<OsStr>,
    {
        Self {
            executable: executable.into(),
            arguments: arguments.into_iter().map(|s| s.as_ref().to_os_string()).collect(),
            environment: BTreeMap::new(),
        }
    }

    /// Insert an environment variable into the cleared child environment.
    pub fn env(mut self, key: impl Into<OsString>, value: impl Into<OsString>) -> Self {
        self.environment.insert(key.into(), value.into());
        self
    }

    /// Append one argument.
    pub fn arg(mut self, arg: impl AsRef<OsStr>) -> Self {
        self.arguments.push(arg.as_ref().to_os_string());
        self
    }
}

/// Terminal disposition of a supervised child process group.
#[derive(Debug)]
pub enum Termination {
    LaunchFailed(String),
    Exited(ExitStatus),
    TimedOut(ExitStatus),
}

impl Termination {
    /// Human-readable summary of the child outcome.
    pub fn describe(&self) -> String {
        match self {
            Self::LaunchFailed(error) => format!("child did not start: {error}"),
            Self::Exited(status) => format!("child exited: {status}"),
            Self::TimedOut(status) => {
                format!("process timed out; reaped process group: {status}")
            }
        }
    }

    /// Structured outcome metadata written to `outcome.json`.
    pub fn metadata(&self) -> Value {
        match self {
            Self::LaunchFailed(error) => {
                json!({"kind": "launch_failed", "error": error})
            }
            Self::Exited(status) => {
                json!({"kind": "exited", "code": status.code(), "status": status.to_string()})
            }
            Self::TimedOut(status) => {
                json!({"kind": "timed_out", "status": status.to_string()})
            }
        }
    }
}

/// Observed output and termination outcome of a supervised invocation.
#[derive(Debug)]
pub struct ProcessOutcome {
    pub invocation: Invocation,
    pub working_directory: PathBuf,
    pub log_dir: PathBuf,
    pub termination: Termination,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

impl ProcessOutcome {
    /// Require normal exit with `code`, returning diagnostic output on
    /// mismatch.
    pub fn expect_code(&self, code: i32) -> TestResult {
        match self.termination {
            Termination::Exited(status) if status.code() == Some(code) => Ok(()),
            _ => Err(format!("expected exit code {code}: {}", self.describe())),
        }
    }

    /// Format invocation coordinates, exit status, and raw output streams.
    pub fn describe(&self) -> String {
        format!(
            "{} {:?} in {}: {}\nstdout: {}\nstderr: {}",
            self.invocation.executable.display(),
            self.invocation.arguments,
            self.working_directory.display(),
            self.termination.describe(),
            String::from_utf8_lossy(&self.stdout),
            String::from_utf8_lossy(&self.stderr)
        )
    }
}

/// Enable Linux `PR_SET_CHILD_SUBREAPER` once per test process so reparented
/// grandchildren (`lean`, `rustc`, `bwrap`, `ld`) stay waitable children of
/// the test runner rather than escaping to PID 1.
pub fn ensure_child_subreaper() -> TestResult {
    static RESULT: OnceLock<Result<(), String>> = OnceLock::new();
    RESULT
        .get_or_init(|| {
            #[cfg(target_os = "linux")]
            {
                // SAFETY: `prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0)` sets a
                // process-wide kernel attribute with no pointer dereferences.
                let rc = unsafe { libc::prctl(libc::PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0) };
                if rc != 0 {
                    return Err(format!(
                        "prctl(PR_SET_CHILD_SUBREAPER) failed: {}",
                        std::io::Error::last_os_error()
                    ));
                }
            }
            Ok(())
        })
        .clone()
}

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
