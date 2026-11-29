// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Supervised child-process execution with scratch temp directories and
//! `ETXTBUSY` retry handling.

use super::{environment::first_non_empty_temp_env, *};

fn is_executable_file_busy_msg(msg: &str) -> bool {
    msg.contains("Text file busy") || msg.contains("ETXTBSY") || msg.contains("os error 26")
}

/// Execute `sup.run`, retrying transient Linux `ExecutableFileBusy` (`ETXTBSY`)
/// spawn errors caused when another test thread forks while a freshly written
/// mock executable fd is closing.
pub fn run_supervised_retrying_busy(
    sup: &ProcessSupervisor,
    inv: &Invocation,
    work_dir: &Path,
    log_dir: &Path,
    run_root: &Path,
) -> Result<ProcessOutcome, String> {
    for attempt in 0..20 {
        if attempt > 0 {
            let _ = fs::remove_dir_all(log_dir);
        }
        match sup.run(inv, work_dir, log_dir, run_root) {
            Err(e) if is_executable_file_busy_msg(&e) && attempt < 19 => {
                std::thread::sleep(Duration::from_millis(10));
            }
            Ok(out)
                if matches!(
                    &out.termination,
                    Termination::LaunchFailed(msg) if is_executable_file_busy_msg(msg)
                ) && attempt < 19 =>
            {
                std::thread::sleep(Duration::from_millis(10));
            }
            other => return other,
        }
    }
    unreachable!("attempt == 19 always returns in `other => return other`")
}

/// Supervise `inv` with a fresh temporary run/log root, automatically supplying
/// a writable child scratch temporary directory if `inv` has no `TMPDIR`,
/// `TEMP`, or `TMP` variable and retrying transient `ETXTBSY` launch failures.
pub fn run_supervised_with_prefix(
    prefix: &str,
    inv: &Invocation,
    work_dir: Option<&Path>,
    timeout_secs: u64,
) -> Result<ProcessOutcome, String> {
    let tmp = tempfile::Builder::new()
        .prefix(prefix)
        .tempdir()
        .map_err(|e| format!("create supervisor tempdir: {e}"))?;
    let canon_tmp = fs::canonicalize(tmp.path())
        .map_err(|e| format!("canonicalize supervisor tempdir: {e}"))?;
    let canon_work = match work_dir {
        Some(dir) => fs::canonicalize(dir).map_err(|e| format!("canonicalize work dir: {e}"))?,
        None => canon_tmp.clone(),
    };
    let effective_inv = if PLATFORM_TEMP_ENV_KEYS
        .iter()
        .all(|k| inv.environment.get(OsStr::new(*k)).is_some_and(|v| !v.is_empty()))
    {
        inv.clone()
    } else {
        let fallback = if first_non_empty_temp_env(inv).is_some() {
            None
        } else {
            let child_tmp = canon_tmp.join("tmp");
            fs::create_dir_all(&child_tmp)
                .map_err(|e| format!("create child scratch temp {}: {e}", child_tmp.display()))?;
            Some(child_tmp)
        };
        ensure_invocation_temp_env(inv.clone(), fallback.as_deref())
    };
    let sup = ProcessSupervisor::new(Duration::from_secs(timeout_secs))?;
    run_supervised_retrying_busy(
        &sup,
        &effective_inv,
        &canon_work,
        &canon_tmp.join("log"),
        &canon_tmp,
    )
}

pub(in super::super) fn run_supervised(
    inv: &Invocation,
    work_dir: &Path,
    timeout_secs: u64,
) -> Result<ProcessOutcome, String> {
    run_supervised_with_prefix("anneal-itree-sup-", inv, Some(work_dir), timeout_secs)
}
