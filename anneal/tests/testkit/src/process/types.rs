// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Command invocation, termination, and outcome types.

use std::{
    collections::BTreeMap,
    ffi::{OsStr, OsString},
    path::PathBuf,
    process::ExitStatus,
};

use serde_json::{Value, json};

use crate::TestResult;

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
