// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Streaming SHA-256 digests of toolchain binaries, host libraries, and
//! `rust-src` and built sysroot trees that bind cached Miri sysroots.

use super::*;

mod cargo_miri;
mod host_libs;
mod stream;
mod trees;

pub use self::cargo_miri::{
    miri_setup_search_dirs, resolve_cargo_miri_binary_with_path_and_suffix,
    resolve_cargo_miri_binary_with_suffix,
};
use self::stream::{stream_hash_sorted_entries, update_len_prefixed};
pub(super) use self::{
    host_libs::compute_rustc_host_libs_digest,
    stream::{sha256_file, sha256_file_pair},
    trees::{compute_built_miri_sysroot_digest, compute_rust_src_digest},
};

#[allow(clippy::too_many_arguments)]
pub(super) fn compute_composite_miri_sha256(
    schema_version: u32,
    target: &str,
    rustc_vv: &str,
    rustc_bin_sha256: &str,
    rustc_host_libs_sha256: &str,
    miri_version_verbose: &str,
    miri_bin_sha256: &str,
    cargo_bin_sha256: Option<&str>,
    cargo_miri_bin_sha256: Option<&str>,
    rust_src_sha256: &str,
) -> String {
    let mut hasher = Sha256::new();
    hasher.update(b"anneal-itree-miri-sysroot-v4\0");
    hasher.update(schema_version.to_le_bytes());
    update_len_prefixed(&mut hasher, target.as_bytes());
    update_len_prefixed(&mut hasher, rustc_vv.as_bytes());
    update_len_prefixed(&mut hasher, rustc_bin_sha256.as_bytes());
    update_len_prefixed(&mut hasher, rustc_host_libs_sha256.as_bytes());
    update_len_prefixed(&mut hasher, miri_version_verbose.as_bytes());
    update_len_prefixed(&mut hasher, miri_bin_sha256.as_bytes());
    match cargo_bin_sha256 {
        Some(cb) => {
            hasher.update([1u8]);
            update_len_prefixed(&mut hasher, cb.as_bytes());
        }
        None => {
            hasher.update([0u8]);
        }
    }
    match cargo_miri_bin_sha256 {
        Some(cm) => {
            hasher.update([1u8]);
            update_len_prefixed(&mut hasher, cm.as_bytes());
        }
        None => {
            hasher.update([0u8]);
        }
    }
    update_len_prefixed(&mut hasher, rust_src_sha256.as_bytes());
    sha256_hex(&hasher.finalize())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[allow(clippy::too_many_arguments)]
    fn ref_digest(
        ver: u32,
        target: &str,
        rustc_vv: &str,
        rustc_sha: &str,
        host_libs: &str,
        miri_vv: &str,
        miri_sha: &str,
        cargo_sha: Option<&str>,
        cargo_miri_sha: Option<&str>,
        rust_src: &str,
    ) -> String {
        let mut h = Sha256::new();
        h.update(b"anneal-itree-miri-sysroot-v4\0");
        h.update(ver.to_le_bytes());
        for f in [target, rustc_vv, rustc_sha, host_libs, miri_vv, miri_sha] {
            h.update((f.len() as u64).to_le_bytes());
            h.update(f.as_bytes());
        }
        for opt in [cargo_sha, cargo_miri_sha] {
            match opt {
                Some(s) => {
                    h.update([1u8]);
                    h.update((s.len() as u64).to_le_bytes());
                    h.update(s.as_bytes());
                }
                None => h.update([0u8]),
            }
        }
        h.update((rust_src.len() as u64).to_le_bytes());
        h.update(rust_src.as_bytes());
        sha256_hex(&h.finalize())
    }

    #[test]
    fn matches_reference_sha256_across_optional_combinations() {
        for (cb, cm) in
            [(Some("cb"), Some("cm")), (Some("cb"), None), (None, Some("cm")), (None, None)]
        {
            let got = compute_composite_miri_sha256(
                4, "tgt", "rvv", "rsha", "hlib", "mvv", "msha", cb, cm, "src",
            );
            let want = ref_digest(4, "tgt", "rvv", "rsha", "hlib", "mvv", "msha", cb, cm, "src");
            assert_eq!(got, want);
            assert_eq!(got.len(), 64);
            assert!(got.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')));
        }
    }

    #[test]
    fn sensitive_to_all_ten_inputs_and_field_boundaries() {
        let h = compute_composite_miri_sha256;
        let base = h(4, "tgt", "rvv", "rsha", "hlib", "mvv", "msha", Some("cb"), Some("cm"), "src");
        let variants = [
            h(5, "tgt", "rvv", "rsha", "hlib", "mvv", "msha", Some("cb"), Some("cm"), "src"),
            h(4, "x", "rvv", "rsha", "hlib", "mvv", "msha", Some("cb"), Some("cm"), "src"),
            h(4, "tgt", "x", "rsha", "hlib", "mvv", "msha", Some("cb"), Some("cm"), "src"),
            h(4, "tgt", "rvv", "x", "hlib", "mvv", "msha", Some("cb"), Some("cm"), "src"),
            h(4, "tgt", "rvv", "rsha", "x", "mvv", "msha", Some("cb"), Some("cm"), "src"),
            h(4, "tgt", "rvv", "rsha", "hlib", "x", "msha", Some("cb"), Some("cm"), "src"),
            h(4, "tgt", "rvv", "rsha", "hlib", "mvv", "x", Some("cb"), Some("cm"), "src"),
            h(4, "tgt", "rvv", "rsha", "hlib", "mvv", "msha", Some("x"), Some("cm"), "src"),
            h(4, "tgt", "rvv", "rsha", "hlib", "mvv", "msha", Some("cb"), Some("x"), "src"),
            h(4, "tgt", "rvv", "rsha", "hlib", "mvv", "msha", Some("cb"), Some("cm"), "x"),
        ];
        for (idx, v) in variants.iter().enumerate() {
            assert_ne!(v, &base, "variant {idx} collided with base");
        }

        assert_ne!(
            h(4, "ab", "c", "r", "h", "m", "ms", None, None, "s"),
            h(4, "a", "bc", "r", "h", "m", "ms", None, None, "s"),
        );
        let e_none = h(4, "t", "r", "rs", "h", "m", "ms", None, None, "s");
        let e_cb = h(4, "t", "r", "rs", "h", "m", "ms", Some(""), None, "s");
        let e_cm = h(4, "t", "r", "rs", "h", "m", "ms", None, Some(""), "s");
        assert_ne!(e_none, e_cb);
        assert_ne!(e_none, e_cm);
        assert_ne!(e_cb, e_cm);
    }
}
