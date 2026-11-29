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

use std::fs;
use std::path::{Component, Path};
use std::process::Child;
#[cfg(all(test, target_os = "linux"))]
use std::process::Command;
use std::sync::OnceLock;
use std::time::{Duration, Instant};

use serde_json::Value;
#[cfg(all(test, target_os = "linux"))]
use serde_json::json;

use crate::TestResult;

mod files;
mod reproduce;
mod supervise;
#[path = "process/supervisor.rs"]
mod supervisor;
#[cfg(all(test, target_os = "linux"))]
mod tests;
#[path = "process/types.rs"]
mod types;

pub(crate) use self::files::validate_single_component;
pub use self::{
    files::{reject_symlink_components, write_json, write_regular_file},
    supervisor::ProcessSupervisor,
    types::{Invocation, ProcessOutcome, Termination},
};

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

#[cfg(test)]
mod unit_tests {
    use std::os::unix::fs::{PermissionsExt, symlink};

    use serde_json::json;

    use super::*;

    #[test]
    fn ensure_child_subreaper_is_idempotent_and_sets_linux_subreaper() {
        ensure_child_subreaper().unwrap();
        ensure_child_subreaper().unwrap();

        #[cfg(target_os = "linux")]
        {
            let mut is_subreaper: libc::c_int = 0;
            // SAFETY: `PR_GET_CHILD_SUBREAPER` writes one `c_int` out-param.
            let rc =
                unsafe { libc::prctl(libc::PR_GET_CHILD_SUBREAPER, &mut is_subreaper, 0, 0, 0) };
            assert_eq!(rc, 0, "prctl(PR_GET_CHILD_SUBREAPER) failed");
            assert_ne!(is_subreaper, 0, "expected child subreaper bit to stay enabled");
        }
    }

    #[test]
    fn reexported_path_and_component_validators_reject_invalid_inputs() {
        assert_eq!(validate_single_component("case_01", "case"), Ok(()));
        for bad in ["", ".", "..", "a/b", "/a"] {
            let err = validate_single_component(bad, "case").unwrap_err();
            assert!(err.contains("expected a single normal case:"), "{bad}: {err}");
        }

        let dir = tempfile::tempdir().unwrap();
        let nested = dir.path().join("clean/nested/leaf.txt");
        reject_symlink_components(&nested).unwrap();

        let real_sub = dir.path().join("real");
        fs::create_dir(&real_sub).unwrap();
        let link_dir = dir.path().join("link_dir");
        symlink(&real_sub, &link_dir).unwrap();
        let through_link = link_dir.join("child.txt");
        let anc_err = reject_symlink_components(&through_link).unwrap_err();
        assert!(anc_err.contains("symlink is not an owned fixture destination:"), "{anc_err}");

        let dangling = dir.path().join("dangling.txt");
        symlink(dir.path().join("missing"), &dangling).unwrap();
        let leaf_err = reject_symlink_components(&dangling).unwrap_err();
        assert!(leaf_err.contains("symlink is not an owned fixture destination:"), "{leaf_err}");
    }

    #[test]
    fn reexported_write_helpers_preserve_mode_break_hardlinks_and_reject_empty_parent() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("cfg.json");
        let hardlink = dir.path().join("alias.json");
        fs::write(&file, b"old").unwrap();
        fs::set_permissions(&file, fs::Permissions::from_mode(0o750)).unwrap();
        fs::hard_link(&file, &hardlink).unwrap();

        write_json(&file, &json!({"ok": true})).unwrap();
        let parsed: Value = serde_json::from_slice(&fs::read(&file).unwrap()).unwrap();
        assert_eq!(parsed, json!({"ok": true}));
        assert_eq!(fs::metadata(&file).unwrap().permissions().mode() & 0o777, 0o750);
        assert_eq!(fs::read(&hardlink).unwrap(), b"old");

        let no_parent = write_regular_file(Path::new(""), b"x").unwrap_err();
        assert!(no_parent.contains("destination has no parent directory:"), "{no_parent}");
    }

    #[test]
    fn reexported_supervisor_and_types_enforce_early_contracts() {
        let zero_err = ProcessSupervisor::new(Duration::ZERO).unwrap_err();
        assert_eq!(zero_err, "process timeout must be positive");

        let dir = tempfile::tempdir().unwrap();
        let sup = ProcessSupervisor::new(Duration::from_secs(1)).unwrap();
        let rel = Invocation::with_os_args("rel/tool", ["a"]).arg("b").env("K", "V");
        assert_eq!(rel.arguments.len(), 2);
        assert_eq!(rel.environment.get(std::ffi::OsStr::new("K")).unwrap(), "V");
        let rel_err = sup.run(&rel, dir.path(), &dir.path().join("logs"), dir.path()).unwrap_err();
        assert!(rel_err.contains("tool path must be absolute:"), "{rel_err}");

        let launch_fail = Termination::LaunchFailed("enoent".into());
        assert_eq!(launch_fail.describe(), "child did not start: enoent");
        assert_eq!(launch_fail.metadata(), json!({"kind": "launch_failed", "error": "enoent"}));
    }
}
