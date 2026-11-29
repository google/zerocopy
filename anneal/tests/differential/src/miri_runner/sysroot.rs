// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Offline Miri sysroot preparation, its readiness stamp, and the
//! supervised child processes that build it.

use super::*;

#[derive(Serialize)]
struct ScratchCargoConfig {
    source: ScratchCargoSources,
}

#[derive(Serialize)]
struct ScratchCargoSources {
    #[serde(rename = "crates-io")]
    crates_io: ScratchCratesIoReplace,
    #[serde(rename = "vendored-sources")]
    vendored_sources: ScratchVendorDir,
}

#[derive(Serialize)]
struct ScratchCratesIoReplace {
    #[serde(rename = "replace-with")]
    replace_with: &'static str,
}

#[derive(Serialize)]
struct ScratchVendorDir {
    directory: String,
}

pub(super) fn render_vendored_cargo_config(vendor_dir: &Path) -> Result<String, String> {
    let cfg = ScratchCargoConfig {
        source: ScratchCargoSources {
            crates_io: ScratchCratesIoReplace { replace_with: "vendored-sources" },
            vendored_sources: ScratchVendorDir {
                directory: vendor_dir.to_string_lossy().into_owned(),
            },
        },
    };
    toml::to_string(&cfg).map_err(|e| format!("serialize offline Miri Cargo config: {e}"))
}

pub(super) fn build_child_path(
    primary_bin: &Path,
    ambient_path: Option<&OsStr>,
) -> Result<OsString, String> {
    let caller_cwd =
        env::current_dir().map_err(|e| format!("resolve current working directory: {e}"))?;
    let store_prefix = Path::new(STORE_PREFIX);
    let trusted_dirs: Vec<&Path> = TRUSTED_CHILD_PATH_DIRS.iter().map(Path::new).collect();
    build_child_path_with_bins(
        &[primary_bin],
        None,
        store_prefix,
        &trusted_dirs,
        ambient_path,
        &caller_cwd,
    )
}

pub(super) fn parse_rustc_version_tag(rustc: &Path, text: &str) -> Result<String, String> {
    let commit = text
        .lines()
        .find_map(|line| line.strip_prefix("commit-hash: "))
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| format!("`{} -vV` output missing `commit-hash:` line", rustc.display()))?;
    let short: String = commit.chars().take(12).collect();
    let host = text
        .lines()
        .find_map(|line| line.strip_prefix("host: "))
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| format!("`{} -vV` output missing `host:` line", rustc.display()))?;
    let rustc_sha = sha256_file_hex(rustc)?;
    Ok(format!("{short}-{host}-{}", &rustc_sha[..12]))
}

pub(super) const MIRI_SYSROOT_STAMP_VERSION: u32 = 3;

#[derive(Debug, Deserialize, Serialize)]
pub(super) struct MiriSysrootStamp {
    pub(super) version: u32,
    pub(super) ver_tag: String,
    pub(super) setup_sha: String,
    pub(super) files: BTreeMap<String, String>,
}

pub(super) fn expected_miri_ready_stamp_json(
    ver_tag: &str,
    setup_sha: &str,
    files: BTreeMap<String, String>,
) -> Result<String, String> {
    let mut payload = serde_json::to_string_pretty(&MiriSysrootStamp {
        version: MIRI_SYSROOT_STAMP_VERSION,
        ver_tag: ver_tag.to_owned(),
        setup_sha: setup_sha.to_owned(),
        files,
    })
    .map_err(|e| format!("serialize Miri ready stamp: {e}"))?;
    payload.push('\n');
    Ok(payload)
}

#[cfg(test)]
pub(super) fn expected_miri_ready_stamp_for_dir(
    miri_sysroot: &Path,
    ver_tag: &str,
    setup_sha: &str,
) -> String {
    let rustlib = miri_sysroot.join("lib/rustlib");
    let files = collect_rel_file_sha256s_nofollow(&rustlib, None, "test Miri lib/rustlib")
        .unwrap_or_default();
    expected_miri_ready_stamp_json(ver_tag, setup_sha, files).unwrap()
}

#[path = "sysroot/hashing_and_stamp.rs"]
mod hashing_and_stamp;
#[path = "sysroot/offline_build.rs"]
mod offline_build;
#[path = "sysroot/staging.rs"]
mod staging;
#[path = "sysroot/verify_stamp.rs"]
mod verify_stamp;

#[cfg(test)]
pub(super) use hashing_and_stamp::compute_miri_setup_input_sha256;
pub(super) use hashing_and_stamp::{
    compute_miri_setup_input_sha256_inner, rustc_version_tag, write_new_miri_ready_stamp,
};
pub(super) use offline_build::build_offline_miri_sysroot_in;
#[cfg(test)]
pub(super) use staging::{
    stage_and_verify_miri_sysroot, stage_and_verify_miri_sysroot_from_pinned,
};
pub(super) use staging::{
    stage_and_verify_miri_sysroot_from_pinned_in, stage_and_verify_miri_sysroot_in,
    stage_miri_sysroot_dir_in,
};
use verify_stamp::collect_store_rel_file_sha256s;
#[cfg(test)]
pub(super) use verify_stamp::verify_explicit_miri_sysroot_stamp;
pub(super) use verify_stamp::verify_miri_sysroot_stamp_with_store;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn render_cargo_config_parse_version_tag_and_stamp_json_work() {
        let cfg = render_vendored_cargo_config(Path::new("/tmp/vendor")).unwrap();
        let parsed: toml::Value = toml::from_str(&cfg).unwrap();
        assert_eq!(
            parsed["source"]["crates-io"]["replace-with"].as_str(),
            Some("vendored-sources")
        );
        assert_eq!(parsed["source"]["vendored-sources"]["directory"].as_str(), Some("/tmp/vendor"));

        let tmp = tempfile::tempdir().unwrap();
        let rustc = tmp.path().join("rustc");
        fs::write(&rustc, b"fake-rustc-bin").unwrap();

        let no_commit =
            parse_rustc_version_tag(&rustc, "host: x86_64-unknown-linux-gnu\n").unwrap_err();
        assert!(no_commit.contains("commit-hash:"), "{no_commit}");

        let no_host =
            parse_rustc_version_tag(&rustc, "commit-hash: abcdef1234567890\n").unwrap_err();
        assert!(no_host.contains("host:"), "{no_host}");

        let tag = parse_rustc_version_tag(
            &rustc,
            "rustc 1.98.0-nightly\ncommit-hash: abcdef1234567890\nhost: x86_64-unknown-linux-gnu\n",
        )
        .unwrap();
        let rustc_sha = sha256_file_hex(&rustc).unwrap();
        assert_eq!(tag, format!("abcdef123456-x86_64-unknown-linux-gnu-{}", &rustc_sha[..12]));

        let mut files = BTreeMap::new();
        files.insert("a.rlib".into(), "deadbeef".into());
        let json_str = expected_miri_ready_stamp_json(&tag, "setup-sha", files).unwrap();
        assert!(json_str.ends_with('\n'));
        let stamp: MiriSysrootStamp = serde_json::from_str(&json_str).unwrap();
        assert_eq!(stamp.version, MIRI_SYSROOT_STAMP_VERSION);
        assert_eq!(stamp.ver_tag, tag);
        assert_eq!(stamp.setup_sha, "setup-sha");
        assert_eq!(stamp.files.get("a.rlib").map(String::as_str), Some("deadbeef"));
    }
}
