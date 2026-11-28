// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The shadow provenance table and its scoped allocation guard.

use super::*;

/// Registered allocation entry in [`ShadowProvenanceTable`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ShadowAllocEntry {
    pub alloc_id: u64,
    pub tag: String,
    pub base_addr: usize,
    pub byte_len: usize,
    pub mutable: bool,
}

/// Decoded abstract pointer provenance `(alloc_id, tag, offset)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolvedProvenance {
    pub alloc_id: u64,
    pub tag: String,
    pub offset: usize,
    pub mutable: bool,
}

/// Shadow-provenance allocation registry mapping watched runtime virtual
/// address intervals `[base_addr, base_addr + byte_len)` to abstract MIR
/// `(alloc_id, tag, offset)` coordinates.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ShadowProvenanceTable {
    next_alloc_id: u64,
    entries: Vec<ShadowAllocEntry>,
}

impl ShadowProvenanceTable {
    pub fn new() -> Self {
        Self { next_alloc_id: 1, entries: Vec::new() }
    }

    /// Register a live allocation region `[base_addr, base_addr + byte_len)`
    /// and return its assigned abstract `alloc_id`.
    pub fn register_allocation(
        &mut self,
        tag: impl Into<String>,
        base_addr: usize,
        byte_len: usize,
        mutable: bool,
    ) -> u64 {
        let alloc_id = self.next_alloc_id;
        self.next_alloc_id += 1;
        self.entries.push(ShadowAllocEntry {
            alloc_id,
            tag: tag.into(),
            base_addr,
            byte_len,
            mutable,
        });
        alloc_id
    }

    /// Register an existing Rust reference's backing memory region safely via
    /// strict-provenance `.addr()`.
    pub fn register_ref<T>(&mut self, tag: impl Into<String>, r: &T, mutable: bool) -> u64 {
        let base_addr = core::ptr::from_ref::<T>(r).addr();
        let byte_len = mem::size_of::<T>();
        self.register_allocation(tag, base_addr, byte_len, mutable)
    }

    /// Unregister `alloc_id` when its stack or heap lifetime ends so reused
    /// stack addresses never resolve to stale provenance.
    pub fn unregister_allocation(&mut self, alloc_id: u64) -> bool {
        let before = self.entries.len();
        self.entries.retain(|e| e.alloc_id != alloc_id);
        self.entries.len() != before
    }

    /// Register an allocation and return an RAII [`ScopedAllocationGuard`] that
    /// automatically unregisters `alloc_id` on drop.
    pub fn register_scoped_ref<'a, T>(
        &'a mut self,
        tag: impl Into<String>,
        r: &T,
        mutable: bool,
    ) -> ScopedAllocationGuard<'a> {
        let alloc_id = self.register_ref(tag, r, mutable);
        ScopedAllocationGuard { table: self, alloc_id }
    }

    /// Resolve a runtime address into its registered abstract provenance
    /// `(alloc_id, tag, offset)`, permitting one-past-the-end addresses when
    /// `allow_one_past_end` is `true`.
    pub fn resolve_addr(
        &self,
        addr: usize,
        allow_one_past_end: bool,
    ) -> Option<ResolvedProvenance> {
        for entry in self.entries.iter().rev() {
            let end = entry.base_addr.saturating_add(entry.byte_len);
            let in_bounds = if allow_one_past_end {
                addr >= entry.base_addr && addr <= end
            } else if entry.byte_len == 0 {
                addr == entry.base_addr
            } else {
                addr >= entry.base_addr && addr < end
            };
            if in_bounds {
                return Some(ResolvedProvenance {
                    alloc_id: entry.alloc_id,
                    tag: entry.tag.clone(),
                    offset: addr - entry.base_addr,
                    mutable: entry.mutable,
                });
            }
        }
        None
    }

    /// Decode a captured pointer byte slice (8 bytes on 64-bit targets) via the
    /// shadow provenance table.
    pub fn decode_pointer_bytes(
        &self,
        bytes: &[Option<u8>],
        allow_one_past_end: bool,
    ) -> Option<ResolvedProvenance> {
        if bytes.len() != mem::size_of::<usize>() {
            return None;
        }
        let mut raw = [0u8; mem::size_of::<usize>()];
        for (dst, opt) in raw.iter_mut().zip(bytes.iter()) {
            *dst = (*opt)?;
        }
        let addr = usize::from_le_bytes(raw);
        self.resolve_addr(addr, allow_one_past_end)
    }

    pub fn entries(&self) -> &[ShadowAllocEntry] {
        &self.entries
    }
}

/// RAII scope guard that removes a registered allocation from
/// [`ShadowProvenanceTable`] when dropped.
pub struct ScopedAllocationGuard<'a> {
    table: &'a mut ShadowProvenanceTable,
    alloc_id: u64,
}

impl ScopedAllocationGuard<'_> {
    pub fn alloc_id(&self) -> u64 {
        self.alloc_id
    }

    pub fn table(&self) -> &ShadowProvenanceTable {
        self.table
    }
}

impl Drop for ScopedAllocationGuard<'_> {
    fn drop(&mut self) {
        self.table.unregister_allocation(self.alloc_id);
    }
}
