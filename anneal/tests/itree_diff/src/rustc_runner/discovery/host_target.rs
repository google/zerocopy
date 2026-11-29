// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Host target triple parsing and native-platform validation.

use super::*;

/// Parse `rustc -vV` output for its `host: <triple>` line and verify that the
/// target architecture is a supported 64-bit little-endian target matching
/// `Anneal.MirTotal` (`mirTyBeqAt 64`).
pub fn parse_and_validate_host_target_triple(rustc_vv: &str) -> Result<String, String> {
    let raw_triple = rustc_vv
        .lines()
        .find_map(|l| l.strip_prefix("host:"))
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| "missing `host:` triple in `rustc -vV` output".to_string())?;
    if raw_triple.chars().any(|c| c.is_whitespace() || c == '/' || c == '\\' || c.is_control()) {
        return Err(format!("invalid characters in `rustc -vV` host triple `{raw_triple}`"));
    }
    let arch = raw_triple.split('-').next().unwrap_or("");
    let is_supported_64bit_le = matches!(
        arch,
        "x86_64" | "aarch64" | "riscv64gc" | "riscv64imac" | "loongarch64" | "powerpc64le"
    );
    if !is_supported_64bit_le {
        return Err(format!(
            "unsupported host target `{raw_triple}`: Anneal.MirTotal ITree differential authority requires a 64-bit little-endian target"
        ));
    }
    Ok(raw_triple.to_string())
}

pub(in crate::rustc_runner) fn expected_native_os_for_suffix(exe_suffix: &str) -> &'static str {
    if exe_suffix.eq_ignore_ascii_case(".exe") && !cfg!(windows) {
        "windows"
    } else {
        env::consts::OS
    }
}

/// Extract Rust `std::env::consts::OS`-compatible OS identifier from a target
/// triple (`x86_64-unknown-linux-gnu` -> `"linux"`, `x86_64-pc-windows-msvc`
/// -> `"windows"`, `aarch64-apple-darwin` -> `"macos"`).
pub fn target_os_from_triple(target: &str) -> Option<&'static str> {
    let mut parts = target.split('-');
    let _arch = parts.next()?;
    let rest: Vec<&str> = parts.collect();
    if rest.is_empty() {
        return None;
    }
    if rest.iter().any(|p| *p == "android" || p.starts_with("android")) {
        return Some("android");
    }
    const OS_TOKENS: &[(&str, &str)] = &[
        ("darwin", "macos"),
        ("ios", "ios"),
        ("windows", "windows"),
        ("linux", "linux"),
        ("freebsd", "freebsd"),
        ("netbsd", "netbsd"),
        ("openbsd", "openbsd"),
        ("dragonfly", "dragonfly"),
        ("fuchsia", "fuchsia"),
        ("solaris", "solaris"),
        ("illumos", "illumos"),
        ("redox", "redox"),
        ("haiku", "haiku"),
    ];
    OS_TOKENS.iter().find_map(|&(token, os)| rest.contains(&token).then_some(os))
}

/// Verify that `target` matches both `native_arch` and `native_os` on a
/// 64-bit little-endian platform.
pub fn validate_host_target_matches_platform(
    target: &str,
    native_arch: &str,
    native_os: &str,
) -> Result<(), String> {
    if !cfg!(target_pointer_width = "64") || !cfg!(target_endian = "little") {
        return Err(
            "unsupported host platform: native execution requires a 64-bit little-endian host"
                .to_string(),
        );
    }
    let target_arch_norm = match target.split('-').next().unwrap_or("") {
        "riscv64gc" | "riscv64imac" => "riscv64",
        "powerpc64le" => "powerpc64",
        other => other,
    };
    if target_arch_norm != native_arch {
        return Err(format!(
            "toolchain target architecture mismatch: selected `rustc` host target `{target}` ({target_arch_norm}) cannot execute natively on `{native_arch}` host"
        ));
    }
    let Some(target_os) = target_os_from_triple(target) else {
        return Err(format!(
            "toolchain target OS mismatch: cannot confirm host target `{target}` executes natively on `{native_os}`"
        ));
    };
    if target_os != native_os {
        return Err(format!(
            "toolchain target OS mismatch: selected `rustc` host target `{target}` ({target_os}) cannot execute natively on `{native_os}` host"
        ));
    }
    Ok(())
}

/// Verify that `target` is runnable natively on the current host OS and CPU so
/// `RustcRunner` executes the exact target analyzed by Miri and capture.
pub fn validate_host_target_matches_native_arch(target: &str) -> Result<(), String> {
    validate_host_target_matches_platform(target, env::consts::ARCH, env::consts::OS)
}

/// Query `<rustc_bin> -vV` with a bounded timeout, parse its `host:` target
/// triple, and verify 64-bit little-endian compatibility and native parity.
pub fn query_rustc_host_target(rustc_bin: &Path, sysroot: Option<&Path>) -> Result<String, String> {
    query_rustc_host_target_with_timeout(rustc_bin, sysroot, DISCOVERY_PROBE_TIMEOUT_SECS)
}

pub(in crate::rustc_runner) fn query_rustc_host_target_for_platform(
    rustc_bin: &Path,
    sysroot: Option<&Path>,
    native_arch: &str,
    native_os: &str,
) -> Result<String, String> {
    query_rustc_host_target_for_platform_with_timeout(
        rustc_bin,
        sysroot,
        native_arch,
        native_os,
        DISCOVERY_PROBE_TIMEOUT_SECS,
    )
}

/// Timeout-parameterized variant of [`query_rustc_host_target`].
pub fn query_rustc_host_target_with_timeout(
    rustc_bin: &Path,
    sysroot: Option<&Path>,
    timeout_secs: u64,
) -> Result<String, String> {
    query_rustc_host_target_for_platform_with_timeout(
        rustc_bin,
        sysroot,
        env::consts::ARCH,
        env::consts::OS,
        timeout_secs,
    )
}

fn query_rustc_host_target_for_platform_with_timeout(
    rustc_bin: &Path,
    sysroot: Option<&Path>,
    native_arch: &str,
    native_os: &str,
    timeout_secs: u64,
) -> Result<String, String> {
    let dylib = sysroot
        .map(Path::to_path_buf)
        .or_else(|| infer_sysroot_from_rustc(rustc_bin))
        .map(|sr| sr.join("lib"))
        .filter(|lib_dir| lib_dir.is_dir())
        .map(|lib_dir| join_dylib_path(&lib_dir));
    let out = run_probe_supervised_with_timeout(
        rustc_bin,
        &["-vV"],
        dylib.as_deref(),
        true,
        timeout_secs,
    )
    .map_err(|e| format!("invoke `{} -vV`: {e}", rustc_bin.display()))?;
    if !out.status.success() {
        return Err(format!(
            "`{} -vV` failed ({}): {}",
            rustc_bin.display(),
            out.status,
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let stdout = String::from_utf8(out.stdout)
        .map_err(|e| format!("invalid UTF-8 from `{} -vV`: {e}", rustc_bin.display()))?;
    let triple = parse_and_validate_host_target_triple(&stdout)?;
    validate_host_target_matches_platform(&triple, native_arch, native_os)?;
    Ok(triple)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn host_triple_rejects_invalid_chars_after_valid_arch_prefix() {
        assert_eq!(
            parse_and_validate_host_target_triple("host: x86_64-unknown-linux-gnu\n").unwrap(),
            "x86_64-unknown-linux-gnu"
        );
        for line in [
            "host: x86_64-unknown-linux/gnu",
            "host: x86_64-unknown-linux\\gnu",
            "host: x86_64-unknown-linux gnu",
            "host: x86_64-unknown-linux\tgnu",
            "host: x86_64-unknown-linux\x07gnu",
        ] {
            let err = parse_and_validate_host_target_triple(line).unwrap_err();
            assert!(
                err.contains("invalid characters in `rustc -vV` host triple"),
                "unexpected error for {line:?}: {err}"
            );
        }
    }

    #[test]
    fn expected_native_os_maps_exe_suffix_case_insensitively() {
        assert_eq!(expected_native_os_for_suffix(".exe"), "windows");
        assert_eq!(expected_native_os_for_suffix(".EXE"), "windows");
        assert_eq!(expected_native_os_for_suffix(""), env::consts::OS);
    }
}
