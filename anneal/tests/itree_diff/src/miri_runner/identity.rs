// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Content-addressed identity of a cached Miri target sysroot and its
//! built-artifacts manifest.

use super::*;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct MiriBuiltArtifactsManifest {
    schema_version: u32,
    composite_sha256: String,
    target: String,
    file_count: usize,
    tree_sha256: String,
}

/// Structured content-addressed identity for a cached Miri target sysroot,
/// binding `rustc -vV` (and its resolved `host:` target triple), `rustc`
/// binary and host library SHA-256 digests, `miri --version --verbose`, `miri`,
/// `cargo`, and `cargo-miri` binary SHA-256 digests, and a complete recursive
/// SHA-256 digest of all `rust-src` files under `lib/rustlib/src/rust`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MiriSysrootIdentity {
    pub schema_version: u32,
    pub target: String,
    pub rustc_vv: String,
    pub rustc_bin_sha256: String,
    pub rustc_host_libs_sha256: String,
    pub miri_version_verbose: String,
    pub miri_bin_sha256: String,
    pub cargo_bin_sha256: Option<String>,
    pub cargo_miri_bin_sha256: Option<String>,
    pub rust_src_sha256: String,
    pub composite_sha256: String,
}

impl MiriSysrootIdentity {
    /// Compute the composite Miri sysroot cache identity from `rust_sysroot`,
    /// `miri_bin`, and optional `cargo_bin`. Fails closed when `rustc`, `miri`,
    /// `cargo` (when provided), host sysroot libraries, or `rust-src` inputs
    /// are missing or unreadable, or when `rustc -vV` reports an unsupported
    /// target architecture.
    pub fn compute(
        rust_sysroot: &Path,
        miri_bin: &Path,
        cargo_bin: Option<&Path>,
    ) -> Result<Self, String> {
        Self::compute_with_suffix(rust_sysroot, miri_bin, cargo_bin, env::consts::EXE_SUFFIX)
    }

    /// Suffix-parameterized variant of [`Self::compute`] so unit tests can
    /// exercise Windows `.exe` executable discovery on Unix hosts.
    pub fn compute_with_suffix(
        rust_sysroot: &Path,
        miri_bin: &Path,
        cargo_bin: Option<&Path>,
        exe_suffix: &str,
    ) -> Result<Self, String> {
        let dylib_path = join_dylib_path(&rust_sysroot.join("lib"));
        let rustc_exe = exe_name_for_suffix("rustc", exe_suffix);
        let rustc_bin = rust_sysroot.join("bin").join(&rustc_exe);
        let rustc_vv = run_version_cmd(&rustc_bin, &["-vV"], &dylib_path)?;
        let target = parse_and_validate_host_target_triple(&rustc_vv)?;
        let backing_sysroot =
            resolve_verified_backing_sysroot_with_suffix(rust_sysroot, exe_suffix)?;
        let rustc_bin_sha256 = match backing_sysroot
            .as_ref()
            .map(|b| b.join("bin").join(&rustc_exe))
            .filter(|p| p.is_file())
        {
            Some(backing_rustc) => sha256_file_pair(&rustc_bin, &backing_rustc)?,
            None => sha256_file(&rustc_bin)?,
        };
        let rustc_host_libs_sha256 =
            compute_rustc_host_libs_digest(rust_sysroot, backing_sysroot.as_deref())?;
        let miri_version_verbose =
            run_version_cmd(miri_bin, &["--version", "--verbose"], &dylib_path)?;
        let miri_bin_sha256 = sha256_file(miri_bin)?;
        let cargo_bin_sha256 = match cargo_bin {
            Some(cb) => Some(sha256_file(cb)?),
            None => None,
        };
        let cargo_miri_bin_sha256 = match resolve_cargo_miri_binary_with_suffix(
            rust_sysroot,
            miri_bin,
            cargo_bin,
            exe_suffix,
        ) {
            Some(cm) => Some(sha256_file(&cm)?),
            None => None,
        };
        let rust_src_sha256 = compute_rust_src_digest(rust_sysroot, backing_sysroot.as_deref())?;
        let composite_sha256 = compute_composite_miri_sha256(
            MIRI_SYSROOT_IDENTITY_SCHEMA,
            &target,
            &rustc_vv,
            &rustc_bin_sha256,
            &rustc_host_libs_sha256,
            &miri_version_verbose,
            &miri_bin_sha256,
            cargo_bin_sha256.as_deref(),
            cargo_miri_bin_sha256.as_deref(),
            &rust_src_sha256,
        );
        Ok(Self {
            schema_version: MIRI_SYSROOT_IDENTITY_SCHEMA,
            target,
            rustc_vv,
            rustc_bin_sha256,
            rustc_host_libs_sha256,
            miri_version_verbose,
            miri_bin_sha256,
            cargo_bin_sha256,
            cargo_miri_bin_sha256,
            rust_src_sha256,
            composite_sha256,
        })
    }

    /// 32-hex-character (128-bit) prefix used in cache directory and lockfile
    /// names.
    pub fn cache_dir_tag(&self) -> &str {
        &self.composite_sha256[..32]
    }

    /// Persist this structured identity into `ready_stamp` atomically as pretty
    /// JSON.
    pub fn write_ready_stamp(&self, ready_stamp: &Path) -> Result<(), String> {
        let mut json = serde_json::to_string_pretty(self)
            .map_err(|e| format!("serialize Miri ready stamp: {e}"))?;
        json.push('\n');
        atomic_write_file(ready_stamp, json.as_bytes())
    }

    /// Hash every built regular file under `<sysroot_dir>/lib/rustlib` and
    /// atomically persist `.anneal-itree-miri-artifacts.json` bound to `self`.
    pub fn write_built_artifacts_manifest(&self, sysroot_dir: &Path) -> Result<(), String> {
        let (file_count, tree_sha256) =
            compute_built_miri_sysroot_digest(sysroot_dir, &self.target)?;
        let manifest = MiriBuiltArtifactsManifest {
            schema_version: MIRI_BUILT_ARTIFACTS_SCHEMA,
            composite_sha256: self.composite_sha256.clone(),
            target: self.target.clone(),
            file_count,
            tree_sha256,
        };
        let mut json = serde_json::to_string_pretty(&manifest)
            .map_err(|e| format!("serialize Miri artifacts manifest: {e}"))?;
        json.push('\n');
        atomic_write_file(&sysroot_dir.join(MIRI_BUILT_ARTIFACTS_FILE), json.as_bytes())
    }

    /// Verify `.anneal-itree-miri-artifacts.json` matches `self` and every
    /// regular built file under `<sysroot_dir>/lib/rustlib` matches its digest.
    pub fn validate_built_artifacts_manifest(&self, sysroot_dir: &Path) -> bool {
        let stamp_path = sysroot_dir.join(MIRI_BUILT_ARTIFACTS_FILE);
        let Ok(sym) = fs::symlink_metadata(&stamp_path) else {
            return false;
        };
        if !sym.file_type().is_file() {
            return false;
        }
        let Ok(raw) = fs::read_to_string(&stamp_path) else {
            return false;
        };
        let Ok(stored) = serde_json::from_str::<MiriBuiltArtifactsManifest>(&raw) else {
            return false;
        };
        if stored.schema_version != MIRI_BUILT_ARTIFACTS_SCHEMA
            || stored.composite_sha256 != self.composite_sha256
            || stored.target != self.target
            || stored.file_count == 0
        {
            return false;
        }
        let Ok((actual_count, actual_sha)) =
            compute_built_miri_sysroot_digest(sysroot_dir, &self.target)
        else {
            return false;
        };
        actual_count == stored.file_count && actual_sha == stored.tree_sha256
    }

    /// Validate that `ready_stamp` exists, parses as [`MiriSysrootIdentity`],
    /// matches `self` on every field, and carries an internally consistent
    /// `composite_sha256`.
    pub fn validate_ready_stamp(&self, ready_stamp: &Path) -> bool {
        let Ok(raw) = fs::read_to_string(ready_stamp) else {
            return false;
        };
        let Ok(stored) = serde_json::from_str::<Self>(&raw) else {
            return false;
        };
        if stored.schema_version != MIRI_SYSROOT_IDENTITY_SCHEMA || &stored != self {
            return false;
        }
        let recomputed = compute_composite_miri_sha256(
            stored.schema_version,
            &stored.target,
            &stored.rustc_vv,
            &stored.rustc_bin_sha256,
            &stored.rustc_host_libs_sha256,
            &stored.miri_version_verbose,
            &stored.miri_bin_sha256,
            stored.cargo_bin_sha256.as_deref(),
            stored.cargo_miri_bin_sha256.as_deref(),
            &stored.rust_src_sha256,
        );
        recomputed == self.composite_sha256
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_identity(target: &str) -> MiriSysrootIdentity {
        let d = "a".repeat(64);
        let composite = compute_composite_miri_sha256(
            MIRI_SYSROOT_IDENTITY_SCHEMA,
            target,
            "vv",
            &d,
            &d,
            "mv",
            &d,
            Some(&d),
            None,
            &d,
        );
        MiriSysrootIdentity {
            schema_version: MIRI_SYSROOT_IDENTITY_SCHEMA,
            target: target.into(),
            rustc_vv: "vv".into(),
            rustc_bin_sha256: d.clone(),
            rustc_host_libs_sha256: d.clone(),
            miri_version_verbose: "mv".into(),
            miri_bin_sha256: d.clone(),
            cargo_bin_sha256: Some(d.clone()),
            cargo_miri_bin_sha256: None,
            rust_src_sha256: d,
            composite_sha256: composite,
        }
    }

    #[test]
    fn ready_stamp_and_cache_dir_tag_validate_fields_and_forged_digest() {
        let id = sample_identity("x86_64-unknown-linux-gnu");
        assert_eq!(id.cache_dir_tag(), &id.composite_sha256[..32]);
        let dir = tempfile::tempdir().unwrap();
        let stamp = dir.path().join("ready.json");
        assert!(!id.validate_ready_stamp(&stamp));
        fs::write(&stamp, "{bad json").unwrap();
        assert!(!id.validate_ready_stamp(&stamp));
        id.write_ready_stamp(&stamp).unwrap();
        assert!(id.validate_ready_stamp(&stamp));
        let mut other = id.clone();
        other.miri_version_verbose = "mv2".into();
        assert!(!other.validate_ready_stamp(&stamp));
        let mut forged = id.clone();
        forged.composite_sha256 = "0".repeat(64);
        forged.write_ready_stamp(&stamp).unwrap();
        assert!(!forged.validate_ready_stamp(&stamp));
    }

    #[test]
    fn built_artifacts_manifest_detects_tampering_extra_files_and_bad_headers() {
        let id = sample_identity("x86_64-unknown-linux-gnu");
        let sys = tempfile::tempdir().unwrap();
        let lib_dir = sys.path().join("lib/rustlib").join(&id.target).join("lib");
        fs::create_dir_all(&lib_dir).unwrap();
        let rlib = lib_dir.join("libcore.rlib");
        fs::write(&rlib, b"core-v1").unwrap();
        id.write_built_artifacts_manifest(sys.path()).unwrap();
        assert!(id.validate_built_artifacts_manifest(sys.path()));
        let stamp_path = sys.path().join(MIRI_BUILT_ARTIFACTS_FILE);
        let orig_raw = fs::read_to_string(&stamp_path).unwrap();
        let orig: MiriBuiltArtifactsManifest = serde_json::from_str(&orig_raw).unwrap();
        for mutate in [
            (|m| m.file_count = 0) as fn(&mut MiriBuiltArtifactsManifest),
            |m| m.file_count = 2,
            |m| m.schema_version += 1,
            |m| m.target = "aarch64-unknown-linux-gnu".into(),
            |m| m.composite_sha256 = "f".repeat(64),
        ] {
            let mut bad = orig.clone();
            mutate(&mut bad);
            fs::write(&stamp_path, serde_json::to_string_pretty(&bad).unwrap()).unwrap();
            assert!(!id.validate_built_artifacts_manifest(sys.path()));
        }
        fs::write(&stamp_path, &orig_raw).unwrap();
        fs::write(&rlib, b"core-v2").unwrap();
        assert!(!id.validate_built_artifacts_manifest(sys.path()));
        fs::write(&rlib, b"core-v1").unwrap();
        fs::write(lib_dir.join("libextra.rlib"), b"extra").unwrap();
        assert!(!id.validate_built_artifacts_manifest(sys.path()));
    }
}
