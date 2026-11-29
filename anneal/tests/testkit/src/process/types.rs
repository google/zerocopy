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

#[cfg(all(test, unix))]
mod tests {
    use std::os::unix::process::ExitStatusExt;

    use super::*;

    fn outcome(termination: Termination) -> ProcessOutcome {
        ProcessOutcome {
            invocation: Invocation::new("/bin/tool", &["--flag"]),
            working_directory: PathBuf::from("/work"),
            log_dir: PathBuf::from("/logs"),
            termination,
            stdout: b"out text".to_vec(),
            stderr: b"err text".to_vec(),
        }
    }

    #[test]
    fn invocation_builders_preserve_args_and_env() {
        let base = Invocation::new("/bin/echo", &["a", "b"]);
        assert_eq!(base.executable, PathBuf::from("/bin/echo"));
        assert!(base.environment.is_empty());
        let built = base.env("K", "V").arg("c");
        assert_eq!(built.arguments, ["a", "b", "c"]);
        assert_eq!(built.environment.get(OsStr::new("K")).unwrap(), "V");

        let os = Invocation::with_os_args("/bin/true", [OsStr::new("x"), OsStr::new("y")]);
        assert_eq!(os.executable, PathBuf::from("/bin/true"));
        assert!(os.environment.is_empty());
        let os_built = os.env("A", "1").arg("z");
        assert_eq!(os_built.arguments, ["x", "y", "z"]);
        assert_eq!(os_built.environment.get(OsStr::new("A")).unwrap(), "1");
    }

    #[test]
    fn termination_and_process_outcome_describe_and_metadata() {
        let lf = Termination::LaunchFailed("no such file".into());
        assert_eq!(lf.describe(), "child did not start: no such file");
        assert_eq!(lf.metadata(), json!({"kind": "launch_failed", "error": "no such file"}));

        let ex_ok = ExitStatus::from_raw(0);
        let ex_err = ExitStatus::from_raw(7 << 8);
        let t_ex = Termination::Exited(ex_err);
        assert_eq!(t_ex.describe(), format!("child exited: {ex_err}"));
        assert_eq!(
            t_ex.metadata(),
            json!({"kind": "exited", "code": 7, "status": ex_err.to_string()})
        );

        let sig = ExitStatus::from_raw(9);
        let t_to = Termination::TimedOut(sig);
        assert_eq!(t_to.describe(), format!("process timed out; reaped process group: {sig}"));
        assert_eq!(t_to.metadata(), json!({"kind": "timed_out", "status": sig.to_string()}));

        assert!(outcome(Termination::Exited(ex_ok)).expect_code(0).is_ok());

        let bad = outcome(t_ex);
        let expected_desc = format!(
            "/bin/tool [\"--flag\"] in /work: child exited: {ex_err}\nstdout: out text\nstderr: err text"
        );
        assert_eq!(bad.describe(), expected_desc);
        assert!(bad.expect_code(7).is_ok());
        assert_eq!(
            bad.expect_code(0).unwrap_err(),
            format!("expected exit code 0: {expected_desc}")
        );

        let lf_err = outcome(lf).expect_code(0).unwrap_err();
        assert!(
            lf_err.starts_with("expected exit code 0: ")
                && lf_err.contains("child did not start: no such file")
        );
        let to_err = outcome(t_to).expect_code(0).unwrap_err();
        assert!(
            to_err.starts_with("expected exit code 0: ")
                && to_err.contains("process timed out; reaped process group:")
        );
    }
}
