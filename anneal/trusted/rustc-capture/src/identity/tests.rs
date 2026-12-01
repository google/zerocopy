// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use super::*;

mod closure;
mod pages;
mod parsing;
mod superblock;

/// Page size of [`FakeProcess`].
const FAKE_PAGE: usize = 4096;

/// [`ProcessView`] in which every file appears to live on one superblock,
/// as all subvolumes of a Btrfs filesystem do.
struct FakeProcess {
    superblock_dev: u64,
    /// Mapped address ranges and their contents.
    memory: Vec<(usize, Vec<u8>)>,
    /// Start addresses of pages that hold private anonymous copies.
    modified_pages: BTreeSet<usize>,
}

impl ProcessView for FakeProcess {
    fn superblock_dev(&self, _file: &fs::File) -> io::Result<u64> {
        Ok(self.superblock_dev)
    }

    fn page_size(&self) -> io::Result<usize> {
        Ok(FAKE_PAGE)
    }

    fn pagemap(&self, addr: usize, count: usize) -> io::Result<Vec<u64>> {
        Ok((0..count)
            .map(|i| {
                if self.modified_pages.contains(&(addr + i * FAKE_PAGE)) {
                    1 << 63
                } else {
                    (1 << 63) | (1 << 61)
                }
            })
            .collect())
    }

    fn read_memory(&self, addr: usize, buf: &mut [u8]) -> io::Result<()> {
        for (start, bytes) in &self.memory {
            if addr >= *start && addr + buf.len() <= start + bytes.len() {
                buf.copy_from_slice(&bytes[addr - start..][..buf.len()]);
                return Ok(());
            }
        }
        Err(io::Error::new(io::ErrorKind::InvalidInput, "unmapped address"))
    }
}

/// Return `bytes` zero-padded to a whole number of [`FAKE_PAGE`] pages, as
/// the kernel maps a file's final partial page.
fn page_padded(bytes: &[u8]) -> Vec<u8> {
    let mut padded = bytes.to_vec();
    padded.resize(bytes.len().div_ceil(FAKE_PAGE) * FAKE_PAGE, 0);
    padded
}
