// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Bless, sandbox-retention, and fixture-concurrency settings, and
//! corpora workspace cleanup.

use super::*;

pub(super) fn bless_enabled() -> bool {
    std::env::var_os("ANNEAL_BLESS").as_deref() == Some(OsStr::new("1"))
}

pub(super) fn keep_sandbox_enabled_from(raw: Option<&OsStr>) -> bool {
    raw.is_some_and(|v| v == "1")
}

pub(super) fn finish_corpora_workspace<T>(
    staged: anneal_testkit::StagedWorkspace,
    result: T,
) -> T {
    let keep = keep_sandbox_enabled_from(std::env::var_os("ANNEAL_KEEP_SANDBOX").as_deref());
    let diag = std::env::var_os("ANNEAL_TEST_DIAGNOSTICS")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from);
    staged
        .finish_with_options(Ok(result), keep, diag.as_deref())
        .expect("finish corpora workspace")
}

pub(super) fn fixture_concurrency_from(
    args: &[String],
    jobs_env: Option<&str>,
    env_threads: Option<&str>,
    available: usize,
) -> Result<usize, String> {
    let mut cli_threads = None;
    let mut iter = args.iter();
    while let Some(arg) = iter.next() {
        if let Some(val) = arg.strip_prefix("--test-threads=") {
            if let Ok(n) = val.parse::<usize>()
                && n >= 1
            {
                cli_threads = Some(n);
            }
        } else if arg == "--test-threads"
            && let Some(val) = iter.next()
            && let Ok(n) = val.parse::<usize>()
            && n >= 1
        {
            cli_threads = Some(n);
        }
    }
    let env_threads = env_threads.and_then(|v| v.parse::<usize>().ok()).filter(|&n| n >= 1);
    let libtest_threads = cli_threads.or(env_threads).map(|n| n.clamp(1, 32));
    let jobs = match jobs_env {
        None => None,
        Some(raw) => {
            let parsed = raw
                .parse::<usize>()
                .ok()
                .filter(|n| (1..=32).contains(n))
                .ok_or_else(|| {
                    format!("ANNEAL_TEST_JOBS must be an integer in 1..=32, got {raw:?}")
                })?;
            Some(parsed)
        }
    };
    Ok(match (libtest_threads, jobs) {
        (Some(limit), Some(jobs)) => limit.min(jobs),
        (Some(limit), None) => limit,
        (None, Some(jobs)) => jobs,
        (None, None) => available.clamp(1, 3),
    })
}

pub(super) fn fixture_concurrency() -> usize {
    let args: Vec<String> = std::env::args().collect();
    let jobs_env = match std::env::var_os("ANNEAL_TEST_JOBS") {
        None => None,
        Some(raw) => match raw.into_string() {
            Ok(s) => Some(s),
            Err(bad) => panic!("ANNEAL_TEST_JOBS must be valid UTF-8, got {bad:?}"),
        },
    };
    let env_threads = std::env::var("RUST_TEST_THREADS").ok();
    let available = thread::available_parallelism().map(std::num::NonZeroUsize::get).unwrap_or(2);
    fixture_concurrency_from(&args, jobs_env.as_deref(), env_threads.as_deref(), available)
        .unwrap_or_else(|err| panic!("{err}"))
}

#[test]
fn keep_sandbox_enabled_from_requires_exact_one() {
    assert!(keep_sandbox_enabled_from(Some(OsStr::new("1"))));
    for raw in [None, Some(""), Some("0"), Some("true"), Some(" 1")] {
        assert!(!keep_sandbox_enabled_from(raw.map(OsStr::new)), "raw={raw:?}");
    }
}

#[test]
fn fixture_concurrency_from_parses_cli_and_env_precedence() {
    let args = |xs: &[&str]| xs.iter().map(|s| (*s).to_owned()).collect::<Vec<_>>();
    assert_eq!(fixture_concurrency_from(&args(&["--test-threads=6"]), None, None, 8), Ok(6));
    assert_eq!(fixture_concurrency_from(&args(&["--test-threads", "5"]), None, None, 8), Ok(5));
    assert_eq!(
        fixture_concurrency_from(
            &args(&["--test-threads=4", "--test-threads", "6"]),
            None,
            Some("2"),
            8,
        ),
        Ok(6)
    );
    assert_eq!(
        fixture_concurrency_from(
            &args(&["--test-threads", "8", "--test-threads=5"]),
            None,
            Some("2"),
            8,
        ),
        Ok(5)
    );
    assert_eq!(
        fixture_concurrency_from(
            &args(&[
                "--test-threads=0",
                "--test-threads=abc",
                "--test-threads",
                "0",
                "--test-threads",
            ]),
            None,
            Some("4"),
            8,
        ),
        Ok(4)
    );
    assert_eq!(fixture_concurrency_from(&args(&["--test-threads=64"]), None, None, 2), Ok(32));
    assert_eq!(fixture_concurrency_from(&[], None, Some("99"), 2), Ok(32));
    assert_eq!(fixture_concurrency_from(&[], None, Some("0"), 2), Ok(2));
    assert_eq!(fixture_concurrency_from(&[], None, Some("bad"), 8), Ok(3));
}

#[test]
fn fixture_concurrency_from_validates_jobs_and_combines_limits() {
    let args = |xs: &[&str]| xs.iter().map(|s| (*s).to_owned()).collect::<Vec<_>>();
    assert_eq!(fixture_concurrency_from(&[], Some("1"), None, 8), Ok(1));
    assert_eq!(fixture_concurrency_from(&[], Some("32"), None, 2), Ok(32));
    for bad in ["0", "33", "-1", "", "abc"] {
        let err = fixture_concurrency_from(&[], Some(bad), None, 2).unwrap_err();
        assert!(err.contains("ANNEAL_TEST_JOBS must be an integer in 1..=32"), "err={err}");
    }
    assert_eq!(fixture_concurrency_from(&args(&["--test-threads=10"]), Some("4"), None, 8), Ok(4));
    assert_eq!(fixture_concurrency_from(&args(&["--test-threads=4"]), Some("10"), None, 8), Ok(4));
    assert_eq!(fixture_concurrency_from(&args(&["--test-threads=7"]), None, None, 2), Ok(7));
    assert_eq!(fixture_concurrency_from(&[], Some("6"), None, 2), Ok(6));
    for (avail, exp) in [(0, 1), (1, 1), (2, 2), (3, 3), (16, 3)] {
        assert_eq!(fixture_concurrency_from(&[], None, None, avail), Ok(exp));
    }
}
