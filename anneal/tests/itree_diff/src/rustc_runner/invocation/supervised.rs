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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn is_executable_file_busy_msg_matches_all_three_substrings_and_rejects_others() {
        for needle in ["Text file busy", "ETXTBSY", "os error 26", "spawn: ETXTBSY busy"] {
            assert!(is_executable_file_busy_msg(needle), "expected match for `{needle}`");
        }
        for other in ["No such file or directory", "Permission denied", ""] {
            assert!(!is_executable_file_busy_msg(other), "unexpected match for `{other}`");
        }
    }

    #[cfg(unix)]
    #[test]
    fn run_supervised_with_prefix_selects_work_dir_and_configures_temp_env() {
        let work = tempfile::tempdir().unwrap();
        let canon_work = fs::canonicalize(work.path()).unwrap();
        let probe_sh =
            "printf '%s|%s|%s|%s' \"$(pwd -P)\" \"${TMPDIR:-}\" \"${TEMP:-}\" \"${TMP:-}\"";

        // 1. Explicit `work_dir` + no temp vars creates `<canon_tmp>/tmp`.
        let no_tmp_inv = Invocation::new(
            "/bin/sh",
            &["-c", &format!("[ -d \"$TMPDIR\" ] || exit 9; {probe_sh}")],
        );
        let out =
            run_supervised_with_prefix("sup-test-", &no_tmp_inv, Some(work.path()), 5).unwrap();
        out.expect_code(0).unwrap();
        let s = String::from_utf8(out.stdout).unwrap();
        let [pwd, td, te, tp]: [&str; 4] = s.split('|').collect::<Vec<_>>().try_into().unwrap();
        assert_eq!(Path::new(pwd), canon_work);
        assert_eq!(td, te);
        assert_eq!(td, tp);
        assert!(td.ends_with("/tmp") && !td.starts_with(canon_work.to_str().unwrap()));

        // 2. `work_dir: None` uses `<canon_tmp>`; `run_supervised` uses `Some`.
        let none_out = run_supervised_with_prefix("sup-none-", &no_tmp_inv, None, 5).unwrap();
        none_out.expect_code(0).unwrap();
        let none_s = String::from_utf8(none_out.stdout).unwrap();
        let [none_pwd, none_td, _, _]: [&str; 4] =
            none_s.split('|').collect::<Vec<_>>().try_into().unwrap();
        assert_ne!(Path::new(none_pwd), canon_work);
        assert_eq!(Path::new(none_td), Path::new(none_pwd).join("tmp"));

        let sup_out =
            run_supervised(&Invocation::new("/bin/sh", &["-c", "pwd -P"]), work.path(), 5).unwrap();
        sup_out.expect_code(0).unwrap();
        assert_eq!(Path::new(String::from_utf8(sup_out.stdout).unwrap().trim()), canon_work);

        // 3. One temp env var propagates to `TEMP` and `TMP`.
        let one_inv = Invocation::new("/bin/sh", &["-c", probe_sh]).env("TMPDIR", "/custom/tmp");
        let one_out =
            run_supervised_with_prefix("sup-one-", &one_inv, Some(work.path()), 5).unwrap();
        one_out.expect_code(0).unwrap();
        assert_eq!(
            String::from_utf8(one_out.stdout).unwrap(),
            format!("{}|/custom/tmp|/custom/tmp|/custom/tmp", canon_work.display())
        );

        // 4. All three non-empty temp vars remain distinct and unaltered.
        let all_inv = Invocation::new("/bin/sh", &["-c", probe_sh])
            .env("TMPDIR", "/c/t1")
            .env("TEMP", "/c/t2")
            .env("TMP", "/c/t3");
        let all_out =
            run_supervised_with_prefix("sup-all-", &all_inv, Some(work.path()), 5).unwrap();
        all_out.expect_code(0).unwrap();
        assert_eq!(
            String::from_utf8(all_out.stdout).unwrap(),
            format!("{}|/c/t1|/c/t2|/c/t3", canon_work.display())
        );
    }
}
