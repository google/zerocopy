// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Owned heap-field structs modeled on a Merkle-tree verifier's
//! `MerkleVerifier`, which owns its leaf hashes as a `Box<[Hash]>`.

#[derive(Clone, Copy)]
pub struct Hash(pub [u8; 32]);

pub struct Verifier {
    hashes: Box<[Hash]>,
}

impl Verifier {
    pub fn hash_count(&self) -> usize {
        self.hashes.len()
    }

    pub fn hashes(&self) -> &[Hash] {
        &self.hashes
    }
}

pub struct ReadSized {
    read_size: usize,
    bytes_per_hash: u32,
    hashes: Box<[Hash]>,
}

impl ReadSized {
    pub fn read_size(&self) -> usize {
        self.read_size
    }

    pub fn hash_count(&self) -> usize {
        self.hashes.len()
    }
}
