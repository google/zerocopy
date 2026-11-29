// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Subprocess probes for Miri sysroot, `rustup` sysroot, and version commands.

use super::*;

/// Query `<miri_bin> --print sysroot` with a bounded timeout and return its
/// canonicalized compiler sysroot directory path so explicit Miri overrides
/// never silently pair with a skewed compiler or capture sysroot.
pub fn query_miri_sysroot(miri_bin: &Path) -> Result<PathBuf, String> {
    query_miri_sysroot_with_timeout(miri_bin, crate::rustc_runner::DISCOVERY_PROBE_TIMEOUT_SECS)
}

/// Timeout-parameterized variant of [`query_miri_sysroot`].
pub fn query_miri_sysroot_with_timeout(
    miri_bin: &Path,
    timeout_secs: u64,
) -> Result<PathBuf, String> {
    if !miri_bin.is_file() {
        return Err(format!("missing `miri` executable at {}", miri_bin.display()));
    }
    let dylib = miri_bin
        .parent()
        .and_then(Path::parent)
        .map(|p| p.join("lib"))
        .filter(|p| p.is_dir())
        .map(|lib_dir| join_dylib_path(&lib_dir));
    let out = run_probe_supervised_with_timeout(
        miri_bin,
        &["--print", "sysroot"],
        dylib.as_deref(),
        true,
        timeout_secs,
    )
    .map_err(|e| format!("invoke `{} --print sysroot`: {e}", miri_bin.display()))?;
    if !out.status.success() {
        return Err(format!(
            "`{} --print sysroot` failed ({}): {}",
            miri_bin.display(),
            out.status,
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let stdout = String::from_utf8(out.stdout)
        .map_err(|e| format!("invalid UTF-8 from `{} --print sysroot`: {e}", miri_bin.display()))?;
    let trimmed = stdout.trim();
    if trimmed.is_empty() {
        return Err(format!("`{} --print sysroot` returned empty stdout", miri_bin.display()));
    }
    fs::canonicalize(trimmed).map_err(|e| {
        format!("canonicalize sysroot `{trimmed}` reported by `{}`: {e}", miri_bin.display())
    })
}

pub(super) fn query_rustup_sysroot(toolchain: &str) -> Result<PathBuf, String> {
    let out = run_probe_supervised(
        Path::new("rustup"),
        &["run", toolchain, "rustc", "--print", "sysroot"],
        None,
        false,
    )
    .map_err(|e| format!("invoke rustup for `{toolchain}`: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "rustup toolchain `{toolchain}` unavailable: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let text = String::from_utf8(out.stdout)
        .map_err(|e| format!("invalid UTF-8 from rustup sysroot: {e}"))?;
    fs::canonicalize(text.trim()).map_err(|e| format!("canonicalize `{toolchain}` sysroot: {e}"))
}

pub(in crate::miri_runner) fn run_version_cmd(
    bin: &Path,
    args: &[&str],
    dylib_search_path: &std::ffi::OsStr,
) -> Result<String, String> {
    if !bin.is_file() {
        return Err(format!("missing executable {}", bin.display()));
    }
    let out = run_probe_supervised(bin, args, Some(dylib_search_path), true)
        .map_err(|e| format!("run `{} {}`: {e}", bin.display(), args.join(" ")))?;
    if !out.status.success() {
        return Err(format!(
            "`{} {}` failed: {}",
            bin.display(),
            args.join(" "),
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

#[cfg(all(test, unix))]
mod tests {
    use std::os::unix::fs::PermissionsExt;

    use super::*;

    fn write_stub(path: &Path, body: &str) {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(path, format!("#!/bin/sh\n{body}\n")).unwrap();
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }

    fn err_has<T: fmt::Debug>(res: Result<T, String>, needle: &str) {
        let e = res.unwrap_err();
        assert!(e.contains(needle), "missing `{needle}` in `{e}`");
    }

    fn tc_guard() -> &'static str {
        if env::var_os("RUSTUP_TOOLCHAIN").is_some() {
            "[ -n \"${RUSTUP_TOOLCHAIN:-}\" ] || exit 3\n"
        } else {
            ""
        }
    }

    #[test]
    fn query_miri_sysroot_forwards_sibling_lib_and_rejects_bad_inputs_and_outputs() {
        let dir = tempfile::tempdir().unwrap();
        let q = |p: &Path| query_miri_sysroot_with_timeout(p, 5);
        err_has(q(&dir.path().join("missing-miri")), "missing `miri` executable at");
        err_has(q(dir.path()), "missing `miri` executable at");

        let sysroot = dir.path().join("sysroot");
        let lib_dir = sysroot.join("lib");
        fs::create_dir_all(&lib_dir).unwrap();
        let miri = sysroot.join("bin").join("miri");
        write_stub(
            &miri,
            &format!(
                "[ \"$*\" = \"--print sysroot\" ] || exit 2\n{}\
                 case \":${{{DYLIB_PATH_ENV_VAR}:-}}:\" in *\":{lib}:\"*) printf '  %s  \\n' \"{sr}\" ;; *) exit 4 ;; esac",
                tc_guard(),
                lib = lib_dir.display(),
                sr = sysroot.display(),
            ),
        );
        assert_eq!(q(&miri).unwrap(), fs::canonicalize(&sysroot).unwrap());

        write_stub(&miri, "printf '  \\t\\n'");
        err_has(q(&miri), "returned empty stdout");

        write_stub(&miri, "printf '  %s  \\n' '/nonexistent_sysroot_probe_xyz'");
        err_has(q(&miri), "canonicalize sysroot");

        write_stub(&miri, "printf '  probe err \\n' >&2; exit 7");
        let fail = q(&miri).unwrap_err();
        assert!(fail.contains("failed (") && fail.ends_with(": probe err"), "unexpected: {fail}");
    }

    #[test]
    fn run_version_cmd_checks_file_forwards_dylib_and_surfaces_stderr() {
        let dir = tempfile::tempdir().unwrap();
        let sentinel = dir.path().join("sentinel-dylib");
        let s = sentinel.as_os_str();
        err_has(run_version_cmd(&dir.path().join("missing"), &["-V"], s), "missing executable");
        err_has(run_version_cmd(dir.path(), &["-V"], s), "missing executable");

        let bin = dir.path().join("ver-stub");
        write_stub(
            &bin,
            &format!(
                "[ \"$*\" = \"--version -v\" ] || exit 2\n{}\
                 case \":${{{DYLIB_PATH_ENV_VAR}:-}}:\" in *\":{d}:\"*) printf 'miri 0.1-stub\\n' ;; *) exit 4 ;; esac",
                tc_guard(),
                d = sentinel.display(),
            ),
        );
        assert_eq!(run_version_cmd(&bin, &["--version", "-v"], s).unwrap(), "miri 0.1-stub\n");

        write_stub(&bin, "printf '  bad flag  \\n' >&2; exit 5");
        let err = run_version_cmd(&bin, &["--bad"], s).unwrap_err();
        assert!(err.ends_with("failed: bad flag"), "unexpected: {err}");
    }
}
