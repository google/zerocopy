// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `v4.35.0` specification preflight bans, system-platform admission and
//! namespace escapes, and the strict skip gate.

use super::*;

#[test]
fn spec_preflight_enforces_4130_bans_and_module_reservation_on_v435() {
    preflight_bans::run();
}

#[test]
fn ndjson_comparator_admits_system_platform_and_blocks_namespace_escapes_on_v435() {
    system_platform_and_escapes::run();
}

#[test]
fn v435_strict_skip_gate_fails_closed_under_ci_strict_and_require_v435() {
    let tmp = TempDir::new().unwrap();
    let empty_home = tmp.path().join("empty_home");
    fs::create_dir_all(&empty_home).unwrap();

    // 1. Non-strict local dev: missing toolchain skips (`Ok(None)`).
    let local_env = |key: &str| match key {
        "HOME" => Some(empty_home.as_os_str().to_os_string()),
        _ => None,
    };
    assert_eq!(
        discover_v435_lean_with_env("sample_v435_test", local_env).unwrap(),
        None
    );

    // 2. `ANNEAL_CI_STRICT=1` fails closed when v4.35.0 comparator tools are
    // missing, even if `ANNEAL_REQUIRE_V435` is unset.
    let ci_strict_env = |key: &str| match key {
        "HOME" => Some(empty_home.as_os_str().to_os_string()),
        "ANNEAL_CI_STRICT" => Some(OsString::from("1")),
        _ => None,
    };
    let err = discover_v435_lean_with_env("sample_v435_test", ci_strict_env).unwrap_err();
    assert!(err.contains("ANNEAL_CI_STRICT=1"), "{err}");
    assert!(err.contains("sample_v435_test"), "{err}");

    // 3. `ANNEAL_REQUIRE_V435=1` fails closed independently.
    let require_env = |key: &str| match key {
        "HOME" => Some(empty_home.as_os_str().to_os_string()),
        "ANNEAL_REQUIRE_V435" => Some(OsString::from("1")),
        _ => None,
    };
    let err = discover_v435_lean_with_env("sample_v435_test", require_env).unwrap_err();
    assert!(err.contains("ANNEAL_REQUIRE_V435=1"), "{err}");

    // 4. Unset `HOME` under `ANNEAL_CI_STRICT=1` must still fail closed rather
    // than returning `None` early.
    let no_home_strict = |key: &str| match key {
        "ANNEAL_CI_STRICT" => Some(OsString::from("1")),
        _ => None,
    };
    let err = discover_v435_lean_with_env("sample_v435_test", no_home_strict).unwrap_err();
    assert!(err.contains("ANNEAL_CI_STRICT=1"), "{err}");

    // 5. Explicit `ANNEAL_LEAN_V435` pointing to a `lean` binary that lacks
    // sibling `leanexport`/`nanoda_bin`/`con-ron` fails closed even in
    // non-strict mode (never silently skips).
    let partial_bin = tmp.path().join("partial/bin");
    fs::create_dir_all(&partial_bin).unwrap();
    let partial_lean = partial_bin.join("lean");
    fs::write(&partial_lean, b"stub").unwrap();
    let partial_non_strict_env = |key: &str| match key {
        "ANNEAL_LEAN_V435" => Some(partial_lean.as_os_str().to_os_string()),
        _ => None,
    };
    let err = discover_v435_lean_with_env("sample_v435_test", partial_non_strict_env).unwrap_err();
    assert!(err.contains("ANNEAL_LEAN_V435=") && err.contains("comparator tools"), "{err}");
    let partial_strict_env = |key: &str| match key {
        "ANNEAL_LEAN_V435" => Some(partial_lean.as_os_str().to_os_string()),
        "ANNEAL_CI_STRICT" => Some(OsString::from("1")),
        _ => None,
    };
    let err = discover_v435_lean_with_env("sample_v435_test", partial_strict_env).unwrap_err();
    assert!(err.contains("ANNEAL_LEAN_V435=") && err.contains("comparator tools"), "{err}");

    // 6. Complete `ANNEAL_LEAN_V435` with sibling `leanexport`, `nanoda_bin`,
    // and `con-ron` succeeds.
    for tool in ["leanexport", "nanoda_bin", "con-ron"] {
        fs::write(partial_bin.join(tool), b"stub").unwrap();
    }
    assert_eq!(
        discover_v435_lean_with_env("sample_v435_test", partial_non_strict_env).unwrap(),
        Some(partial_lean)
    );
}

#[path = "v435_preflight_and_gates/preflight_bans.rs"]
mod preflight_bans;
#[path = "v435_preflight_and_gates/system_platform_and_escapes.rs"]
mod system_platform_and_escapes;
