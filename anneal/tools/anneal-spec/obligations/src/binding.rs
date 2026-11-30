// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! SHA-256 and canonical `request_sha256` / `specification_manifest_sha256`
//! bindings matching `cargo-anneal verify`, plus `scope.instantiations`
//! path validation matching `anneal-rustc-capture`.
//!
//! This module holds the SHA-256 and specification manifest helpers and
//! [`SpecSource`]. Its submodules hold the request digest, the
//! instantiation matcher, and the path and argument parsers.

use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

use anneal_spec_lower::{lower_with, Format, Options, Source};
use serde_json::{json, Map, Value};

/// Standard FIPS 180-4 SHA-256 digest rendered as 64 lowercase hex characters.
pub(crate) fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let compress = |h: &mut [u32; 8], block: &[u8; 64]| {
        let mut w = [0u32; 64];
        for (i, word) in block.as_chunks::<4>().0.iter().enumerate() {
            w[i] = u32::from_be_bytes(*word);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = *h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        for (dst, add) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *dst = dst.wrapping_add(add);
        }
    };

    let (blocks, rem) = data.as_chunks::<64>();
    for block in blocks {
        compress(&mut h, block);
    }
    let bit_len = (data.len() as u64) * 8;
    let mut tail = [0u8; 128];
    tail[..rem.len()].copy_from_slice(rem);
    tail[rem.len()] = 0x80;
    if rem.len() < 56 {
        tail[56..64].copy_from_slice(&bit_len.to_be_bytes());
        let mut b0 = [0u8; 64];
        b0.copy_from_slice(&tail[..64]);
        compress(&mut h, &b0);
    } else {
        tail[120..128].copy_from_slice(&bit_len.to_be_bytes());
        let (mut b0, mut b1) = ([0u8; 64], [0u8; 64]);
        b0.copy_from_slice(&tail[..64]);
        b1.copy_from_slice(&tail[64..128]);
        compress(&mut h, &b0);
        compress(&mut h, &b1);
    }
    let mut out = String::with_capacity(64);
    for word in h {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{word:08x}");
    }
    out
}

/// Parses an optional 64-character hex SHA-256 string field, normalized to
/// lowercase.
pub(crate) fn opt_sha256_field(
    obj: &Map<String, Value>,
    key: &str,
    ptr: &str,
) -> Result<Option<String>, String> {
    let Some(val) = obj.get(key) else {
        return Ok(None);
    };
    let Some(s) = val.as_str() else {
        return Err(format!("{ptr}/{key} must be a 64-character hex SHA-256 string"));
    };
    if s.len() != 64 || !s.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(format!("{ptr}/{key} must be a 64-character hex SHA-256 string"));
    }
    Ok(Some(s.to_ascii_lowercase()))
}

/// Computes `specification_manifest_sha256` matching `cargo-anneal verify`:
/// `sha256(serde_json::to_vec_pretty(&[(module, sha256(lean_bytes)), ...]))`.
pub(crate) fn spec_manifest_sha256(entries: &[(&str, &str)]) -> String {
    let arr: Vec<Value> = entries.iter().map(|(m, h)| json!([m, h])).collect();
    let pretty = serde_json::to_vec_pretty(&arr).expect("JSON array serialization is infallible");
    sha256_hex(&pretty)
}

/// Computes `specification_manifest_sha256` for a single lowered Lean
/// specification module `module_name` with source text `lean_source`.
pub(crate) fn single_module_spec_manifest_sha256(module_name: &str, lean_source: &str) -> String {
    let lean_sha = sha256_hex(lean_source.as_bytes());
    spec_manifest_sha256(&[(module_name, &lean_sha)])
}

/// One target extracted from `anneal::spec` sources, carrying both its
/// `Format::V1` (`Spec`) manifest digests and its `file_idx` + `claim` + shared
/// `sources` so [`SpecSource::digests_for_target`] can also compute the
/// `Format::V2Module` (`Specs.<crate>.<claim>`) manifest digest (with a
/// per-file fallback when another `--spec` file cannot be lowered under
/// profile v1) once `crate_name` is unified.
#[derive(Clone)]
pub struct SpecSource {
    file_idx: usize,
    targets: Vec<String>,
    /// Per-target `(claim, precomputed V1 specification_manifest_sha256 set)`.
    bindings: BTreeMap<String, (String, BTreeSet<String>)>,
    sources: Option<Arc<[Source]>>,
}

impl std::fmt::Debug for SpecSource {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SpecSource")
            .field("targets", &self.targets)
            .field("bindings", &self.bindings)
            .finish()
    }
}

impl PartialEq for SpecSource {
    fn eq(&self, other: &Self) -> bool {
        self.targets == other.targets && self.bindings == other.bindings
    }
}

impl Eq for SpecSource {}

impl SpecSource {
    /// Constructs an unbound target list (for synthetic tests without Rust
    /// source text). Because no lowered specification digest is bound, no
    /// receipt can discharge these targets unless constructed via
    /// [`crate::spec_inputs`].
    pub fn targets<I, S>(targets: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        let targets: Vec<String> = targets.into_iter().map(Into::into).collect();
        SpecSource { file_idx: 0, targets, bindings: BTreeMap::new(), sources: None }
    }

    pub(crate) fn from_lowered(
        file_idx: usize,
        sources: &Arc<[Source]>,
        file_targets: Vec<(String, String)>,
        whole_v1_digest: Option<&str>,
    ) -> Self {
        let single_file = &sources[file_idx..=file_idx];
        let single_file_v1 = lower_with(single_file, &Options::default())
            .ok()
            .map(|l| single_module_spec_manifest_sha256("Spec", &l.spec_lean));
        let mut targets = Vec::with_capacity(file_targets.len());
        let mut bindings = BTreeMap::new();
        for (target, claim) in file_targets {
            let mut digests = BTreeSet::new();
            if let Some(d) = whole_v1_digest {
                digests.insert(d.to_owned());
            }
            if let Some(d) = &single_file_v1 {
                digests.insert(d.clone());
            }
            let claim_opts = Options { claim: Some(claim.clone()), ..Options::default() };
            if let Ok(l) =
                lower_with(sources, &claim_opts).or_else(|_| lower_with(single_file, &claim_opts))
            {
                digests.insert(single_module_spec_manifest_sha256("Spec", &l.spec_lean));
            }
            let target_opts = Options { targets: vec![target.clone()], ..Options::default() };
            if let Ok(l) =
                lower_with(sources, &target_opts).or_else(|_| lower_with(single_file, &target_opts))
            {
                digests.insert(single_module_spec_manifest_sha256("Spec", &l.spec_lean));
            }
            targets.push(target.clone());
            bindings.insert(target, (claim, digests));
        }
        SpecSource { file_idx, targets, bindings, sources: Some(Arc::clone(sources)) }
    }

    /// The `rust-path-v1` paths (without scheme) specified in this file.
    pub fn target_paths(&self) -> &[String] {
        &self.targets
    }

    /// Allowed `specification_manifest_sha256` digests for `target` under
    /// `crate_name` (including `Format::V2Module` `Specs.<crate>.<claim>` when
    /// `crate_name` is known, falling back to single-file lowering if another
    /// `--spec` file fails whole-set analysis).
    pub(crate) fn digests_for_target(
        &self,
        target: &str,
        crate_name: Option<&str>,
        v2_cache: &mut BTreeMap<(usize, usize, String, String), Option<String>>,
    ) -> BTreeSet<String> {
        let Some((claim, base_digests)) = self.bindings.get(target) else {
            return BTreeSet::new();
        };
        let mut out = base_digests.clone();
        if let (Some(sources), Some(slug)) = (&self.sources, crate_name) {
            let cache_key = (
                Arc::as_ptr(sources) as *const Source as usize,
                self.file_idx,
                slug.to_owned(),
                claim.clone(),
            );
            let v2 = v2_cache.entry(cache_key).or_insert_with(|| {
                let opts = Options {
                    targets: Vec::new(),
                    claim: Some(claim.clone()),
                    format: Format::V2Module,
                    crate_slug: Some(slug.to_owned()),
                    ..Options::default()
                };
                lower_with(sources, &opts)
                    .or_else(|_| lower_with(&sources[self.file_idx..=self.file_idx], &opts))
                    .ok()
                    .map(|lowered| {
                        let module = format!("Specs.{slug}.{claim}");
                        single_module_spec_manifest_sha256(&module, &lowered.spec_lean)
                    })
            });
            if let Some(d) = v2 {
                out.insert(d.clone());
            }
        }
        out
    }
}

impl From<Vec<String>> for SpecSource {
    fn from(targets: Vec<String>) -> Self {
        SpecSource::targets(targets)
    }
}

mod arg_parser;
mod args;
mod instantiation;
mod path_parse;
mod request;

#[cfg(test)]
pub(crate) use self::{arg_parser::normalize_uint_word, instantiation::matches_instantiation};
use self::{arg_parser::*, args::*, instantiation::*, path_parse::*};
pub(crate) use self::{
    instantiation::{
        is_region_only_args, matches_instantiation_with_ctx, parse_receipt_instantiations,
        same_monomorphic_def, split_callable_owner, MatchContext,
    },
    request::canonical_request_sha256,
};
