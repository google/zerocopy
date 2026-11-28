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
