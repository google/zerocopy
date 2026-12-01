// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Loader environment guards, `rustc -vV` parsing, and toolchain filename
//! predicates.

use super::*;

/// Dynamic-linker environment variables that inject foreign code or alter
/// symbol resolution regardless of `DT_RUNPATH` and must never be present in
/// the capture process environment.
pub(super) const FORBIDDEN_LOADER_ENV_VARS: &[&str] = &[
    "LD_PRELOAD",
    "LD_AUDIT",
    "LD_DYNAMIC_WEAK",
    "LD_USE_LOAD_BIAS",
    "DYLD_INSERT_LIBRARIES",
    "DYLD_FORCE_FLAT_NAMESPACE",
];

/// Reject ambient dynamic-linker injection variables from an environment pair
/// iterator.
///
/// Rejection triggers on key presence regardless of value because loaders treat
/// empty values as active for presence-triggered flags such as glibc
/// `LD_DYNAMIC_WEAK` and macOS `DYLD_FORCE_FLAT_NAMESPACE`.
pub(super) fn reject_loader_env_in<I, K, V>(vars: I) -> Result<(), Failure>
where
    I: IntoIterator<Item = (K, V)>,
    K: AsRef<OsStr>,
    V: AsRef<OsStr>,
{
    for (key, _value) in vars {
        let Some(key_str) = key.as_ref().to_str() else {
            continue;
        };
        if FORBIDDEN_LOADER_ENV_VARS.contains(&key_str) {
            return Err(Failure::tool(format!(
                "forbidden dynamic linker environment variable is set: {key_str}"
            )));
        }
    }
    Ok(())
}

pub(super) fn reject_ambient_loader_env() -> Result<(), Failure> {
    reject_loader_env_in(std::env::vars_os())
}

pub(super) struct RustcVerboseVersion {
    pub(super) version: String,
    pub(super) commit: String,
    pub(super) host: String,
}

pub(super) fn parse_rustc_version_verbose(text: &str) -> Result<RustcVerboseVersion, Failure> {
    let mut version = None;
    let mut commit = None;
    let mut host = None;
    for line in text.lines() {
        if version.is_none()
            && let Some(rest) = line.strip_prefix("rustc ")
            && !rest.is_empty()
        {
            version = Some(rest.to_owned());
        } else if let Some(rest) = line.strip_prefix("commit-hash: ")
            && !rest.is_empty()
        {
            commit = Some(rest.to_owned());
        } else if let Some(rest) = line.strip_prefix("host: ")
            && !rest.is_empty()
        {
            host = Some(rest.to_owned());
        }
    }
    Ok(RustcVerboseVersion {
        version: version.ok_or_else(|| {
            Failure::tool("sysroot rustc --version --verbose omitted version header")
        })?,
        commit: commit.ok_or_else(|| {
            Failure::tool("sysroot rustc --version --verbose omitted commit-hash")
        })?,
        host: host
            .ok_or_else(|| Failure::tool("sysroot rustc --version --verbose omitted host"))?,
    })
}

/// Restrict host triples to single path-safe component characters so `host`
/// cannot traverse outside `<sysroot>/lib/rustlib/`.
pub(super) fn is_valid_host_triple(host: &str) -> bool {
    !host.is_empty()
        && host != "."
        && host != ".."
        && host
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'-'))
}

pub(super) fn is_rustc_driver_filename(name: &str) -> bool {
    name.starts_with("librustc_driver-") && name.ends_with(".so")
}

/// Return `true` for shared-library filenames belonging to the Rust compiler,
/// LLVM, or Rust standard-library toolchain closure (covering both `.so` and
/// versioned SONAMEs such as `libLLVM.so.22.1-rust-1.98.0-nightly`).
#[cfg(any(target_os = "linux", test))]
pub(super) fn is_toolchain_dso_filename(name: &str) -> bool {
    let is_shared_obj = name.ends_with(".so") || name.contains(".so.");
    is_shared_obj
        && (name.starts_with("librustc_driver-")
            || name.starts_with("librustc_")
            || name.starts_with("libLLVM")
            || name.starts_with("libstd-")
            || name.starts_with("libtest-")
            || name.starts_with("libproc_macro-"))
}

/// Extract the UTF-8 basename of a raw `/proc/self/maps` pathname slice.
#[cfg(any(target_os = "linux", test))]
pub(super) fn maps_pathname_basename(pathname: &[u8]) -> Option<&str> {
    let stripped = pathname.strip_suffix(b" (deleted)").unwrap_or(pathname);
    let base = match stripped.iter().rposition(|&b| b == b'/') {
        Some(pos) => &stripped[pos + 1..],
        None => stripped,
    };
    std::str::from_utf8(base).ok()
}
