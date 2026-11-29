// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Differential suite toolchain staging and capture-binary resolution.

use std::path::{Path, PathBuf};

use anneal_testkit::{ToolchainEnv, ToolchainMode};

/// Resolved suite toolchain with an immutable staged copy of
/// `anneal-rustc-capture` whose SHA-256 matches the exact staged executable.
#[derive(Debug)]
pub struct PreparedSuiteToolchain {
    pub tools: ToolchainEnv,
    pub capture_bin_source: String,
    pub capture_bin_sha256: String,
    pub(crate) _capture_staging: Option<std::sync::Arc<crate::rustc_runner::ImmutableStagingDir>>,
}

fn stage_capture_bin_with_store(
    raw_cap: &Path,
    store_prefix: &Path,
    caller_cwd: &Path,
    tmp_parent: Option<&Path>,
) -> Result<
    (PathBuf, PathBuf, String, Option<std::sync::Arc<crate::rustc_runner::ImmutableStagingDir>>),
    String,
> {
    if let Some(res) = crate::rustc_runner::try_validate_store_contained_executable(
        raw_cap,
        store_prefix,
        caller_cwd,
        "capture binary",
    ) {
        let canon = res?;
        let (staged, sha, staging) = crate::mir_eval_runner::stage_verified_single_link_executable(
            &canon,
            "anneal-rustc-capture",
            tmp_parent,
            false,
        )?;
        return Ok((canon, staged, sha, staging));
    }
    let opened = crate::rustc_runner::open_verified_executable_via_dirfd(
        raw_cap,
        caller_cwd,
        true,
        "capture binary",
    )?;
    let canon_orig = opened.canon_path.clone();
    let (staged, sha, staging) =
        crate::mir_eval_runner::stage_opened_single_link_executable_with_hook(
            opened,
            "anneal-rustc-capture",
            tmp_parent,
            false,
            || {},
        )?;
    Ok((canon_orig, staged, sha, staging))
}

/// Resolve toolchain coordinates and capture binary provenance without
/// allowing ambient `ANNEAL_CAPTURE` / `ANNEAL_MVP_CAPTURE` to override an
/// explicit `capture_bin`. Rejects uncontained symlinks and hardlinks
/// (`nlink > 1`) before staging `anneal-rustc-capture` into a private immutable
/// directory and recording the SHA-256 of the copied executable.
pub fn resolve_toolchain_for_suite(
    explicit_capture_bin: Option<&Path>,
    get_env: impl Fn(&str) -> Option<std::ffi::OsString>,
) -> Result<PreparedSuiteToolchain, String> {
    resolve_toolchain_for_suite_with_store(
        explicit_capture_bin,
        Path::new(crate::rustc_runner::STORE_PREFIX),
        get_env,
    )
}

pub(crate) fn resolve_toolchain_for_suite_with_store(
    explicit_capture_bin: Option<&Path>,
    store_prefix: &Path,
    get_env: impl Fn(&str) -> Option<std::ffi::OsString>,
) -> Result<PreparedSuiteToolchain, String> {
    let non_empty_path = |key: &str| -> Option<PathBuf> {
        get_env(key).filter(|v| !v.is_empty()).map(PathBuf::from)
    };
    let caller_cwd =
        std::env::current_dir().map_err(|e| format!("resolve current working directory: {e}"))?;
    let validated_tmpdir = crate::mir_eval_runner::validate_optional_existing_dir_env(
        get_env("TMPDIR").as_deref(),
        &caller_cwd,
        "TMPDIR",
    )?;
    if let Some(raw_lean) =
        non_empty_path("ANNEAL_LEAN").or_else(|| non_empty_path("ANNEAL_MVP_LEAN"))
    {
        let _ = crate::rustc_runner::validated_store_aware_executable(
            &raw_lean,
            store_prefix,
            &caller_cwd,
            "ANNEAL_LEAN",
        )?;
    } else if let Some(inst_root) = non_empty_path("ANNEAL_TEST_INSTALL_ROOT") {
        let inst_lean = inst_root.join("lean/bin/lean");
        if std::fs::symlink_metadata(&inst_lean).is_ok() {
            let _ = crate::rustc_runner::validated_store_aware_executable(
                &inst_lean,
                store_prefix,
                &caller_cwd,
                "ANNEAL_TEST_INSTALL_ROOT lean",
            )?;
        }
    }

    if let Some(explicit) = explicit_capture_bin {
        let (_canon_orig, staged_cap, sha256, capture_staging) = stage_capture_bin_with_store(
            explicit,
            store_prefix,
            &caller_cwd,
            validated_tmpdir.as_deref(),
        )?;
        let mut tools = ToolchainEnv::resolve_with_env(
            ToolchainMode::WorkspaceBuild {
                cli_bin: None,
                capture_bin: Some(staged_cap.clone()),
                auditor_bin: None,
            },
            |key| {
                if matches!(key, "ANNEAL_CAPTURE" | "ANNEAL_MVP_CAPTURE") {
                    None
                } else {
                    get_env(key)
                }
            },
        )?;
        tools.capture = Some(
            capture_staging
                .as_ref()
                .map_or_else(|| staged_cap.clone(), |s| s.pin_path(&staged_cap)),
        );
        return Ok(PreparedSuiteToolchain {
            tools,
            capture_bin_source: "explicit".to_owned(),
            capture_bin_sha256: sha256,
            _capture_staging: capture_staging,
        });
    }

    let env_capture =
        non_empty_path("ANNEAL_CAPTURE").or_else(|| non_empty_path("ANNEAL_MVP_CAPTURE"));
    let mut pre_staged: Option<(
        PathBuf,
        String,
        Option<std::sync::Arc<crate::rustc_runner::ImmutableStagingDir>>,
    )> = None;
    let capture_bin_source = if let Some(raw_cap) = env_capture {
        let (_canon_orig, staged, sha, staging) = stage_capture_bin_with_store(
            &raw_cap,
            store_prefix,
            &caller_cwd,
            validated_tmpdir.as_deref(),
        )?;
        pre_staged = Some((staged, sha, staging));
        "env_anneal_capture"
    } else {
        let sib_cap = if let Some(cli_raw) =
            non_empty_path("ANNEAL_CLI").or_else(|| non_empty_path("ANNEAL_MVP_CLI"))
        {
            let canon_cli = if let Some(res) =
                crate::rustc_runner::try_validate_store_contained_executable(
                    &cli_raw,
                    store_prefix,
                    &caller_cwd,
                    "ANNEAL_CLI",
                ) {
                res?
            } else {
                crate::mir_eval_runner::validate_file_path_no_symlinks(
                    &cli_raw,
                    &caller_cwd,
                    "ANNEAL_CLI",
                )?
            };
            ["anneal-rustc-capture", "anneal-rustc-capture-test-bin"]
                .into_iter()
                .map(|name| canon_cli.with_file_name(name))
                .find(|cand| {
                    std::fs::symlink_metadata(cand)
                        .is_ok_and(|m| m.is_file() || m.file_type().is_symlink())
                })
        } else {
            None
        };
        if let Some(sib_cap) = sib_cap {
            let (_canon_orig, staged, sha, staging) = stage_capture_bin_with_store(
                &sib_cap,
                store_prefix,
                &caller_cwd,
                validated_tmpdir.as_deref(),
            )?;
            pre_staged = Some((staged, sha, staging));
            "sibling_capture_bin"
        } else {
            if let Some(root) = non_empty_path("ANNEAL_TEST_INSTALL_ROOT") {
                let inst_cap = root.join("bin/anneal-rustc-capture");
                if std::fs::symlink_metadata(&inst_cap).is_ok() {
                    let (_canon_orig, staged, sha, staging) = stage_capture_bin_with_store(
                        &inst_cap,
                        store_prefix,
                        &caller_cwd,
                        validated_tmpdir.as_deref(),
                    )?;
                    pre_staged = Some((staged, sha, staging));
                }
            }
            "env_install_root"
        }
    };

    let has_pre_staged = pre_staged.is_some();
    let pre_staged_cap = pre_staged.as_ref().map(|(staged, _, _)| staged.clone());
    let mut tools = ToolchainEnv::resolve_with_env(
        ToolchainMode::WorkspaceBuild {
            cli_bin: None,
            capture_bin: pre_staged_cap,
            auditor_bin: None,
        },
        |key| {
            if has_pre_staged && matches!(key, "ANNEAL_CAPTURE" | "ANNEAL_MVP_CAPTURE") {
                None
            } else {
                get_env(key)
            }
        },
    )?;
    let (staged_cap, sha256, capture_staging) = if let Some((staged, sha, staging)) = pre_staged {
        (staged, sha, staging)
    } else {
        let resolved_capture = tools.capture.as_deref().ok_or_else(|| {
            "missing `anneal-rustc-capture` binary: pass `--capture-bin` or set `ANNEAL_CAPTURE`, `ANNEAL_CLI`, or `ANNEAL_TEST_INSTALL_ROOT`".to_owned()
        })?;
        let (_, staged, sha, staging) = stage_capture_bin_with_store(
            resolved_capture,
            store_prefix,
            &caller_cwd,
            validated_tmpdir.as_deref(),
        )?;
        (staged, sha, staging)
    };
    tools.capture = Some(
        capture_staging.as_ref().map_or_else(|| staged_cap.clone(), |s| s.pin_path(&staged_cap)),
    );
    Ok(PreparedSuiteToolchain {
        tools,
        capture_bin_source: capture_bin_source.to_owned(),
        capture_bin_sha256: sha256,
        _capture_staging: capture_staging,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn fail_closed_staging_and_env() {
        let d = tempfile::tempdir().unwrap();
        let (p, c, m) = (d.path(), d.path().join("c"), d.path().join("m"));
        let sc = |b: &Path, t: Option<&Path>| stage_capture_bin_with_store(b, &p.join("s"), p, t);
        assert!(std::fs::write(&c, b"b").is_ok() && sc(&m, None).is_err() && sc(p, None).is_err());
        assert!(sc(&c, Some(&m)).is_err() && sc(&c, Some(p)).is_ok());
        resolve_toolchain_for_suite_with_store(None, p, |_| Some(m.clone().into())).unwrap_err();
        #[cfg(unix)]
        assert!(std::os::unix::fs::symlink(&c, &m).is_ok() && sc(&m, None).is_err());
        resolve_toolchain_for_suite_with_store(Some(&m), &p.join("s"), |_| None).unwrap_err();
    }
}
