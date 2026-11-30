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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resolve_bounds_zst_and_reverse_precedence() {
        let mut t = ShadowProvenanceTable::new();
        let a = t.register_allocation("buf", 0x1000, 4, false);
        assert_eq!(t.resolve_addr(0x1000, false).unwrap().alloc_id, a);
        assert_eq!(t.resolve_addr(0x1000, false).unwrap().offset, 0);
        assert_eq!(t.resolve_addr(0x1003, false).unwrap().offset, 3);
        assert_eq!(t.resolve_addr(0x1004, false), None);
        assert_eq!(t.resolve_addr(0x1004, true).unwrap().offset, 4);
        assert_eq!(t.resolve_addr(0x1005, true), None);

        let z = t.register_allocation("zst", 0x2000, 0, false);
        let zr = t.resolve_addr(0x2000, false).unwrap();
        assert_eq!((zr.alloc_id, zr.offset), (z, 0));
        assert_eq!(t.resolve_addr(0x2001, false), None);

        let _old = t.register_allocation("old", 0x3000, 8, false);
        let new = t.register_allocation("new", 0x3002, 4, true);
        let ov = t.resolve_addr(0x3003, false).unwrap();
        assert_eq!((ov.alloc_id, ov.offset, ov.mutable), (new, 1, true));
        assert_eq!(ov.tag, "new");
    }

    #[test]
    fn unregister_scoped_guard_and_decode_pointer_bytes() {
        let mut t = ShadowProvenanceTable::new();
        let val: u32 = 0x1234;
        let addr = core::ptr::from_ref(&val).addr();
        let scoped_id = {
            let g = t.register_scoped_ref("local", &val, false);
            let id = g.alloc_id();
            let hit = g.table().resolve_addr(addr, false).unwrap();
            assert_eq!(hit.alloc_id, id);
            id
        };
        assert_eq!(t.resolve_addr(addr, false), None);
        assert!(!t.unregister_allocation(scoped_id));
        assert!(!t.unregister_allocation(999));

        let id = t.register_allocation("heap", 0x4000, 16, true);
        assert_eq!(t.decode_pointer_bytes(&[Some(0)], false), None);
        let raw_addr = 0x4008usize.to_le_bytes();
        let mut raw: Vec<Option<u8>> = raw_addr.map(Some).into();
        let got = t.decode_pointer_bytes(&raw, false).unwrap();
        assert_eq!((got.alloc_id, got.offset, got.mutable), (id, 8, true));
        assert_eq!(got.tag, "heap");
        raw[0] = None;
        assert_eq!(t.decode_pointer_bytes(&raw, false), None);

        assert!(t.unregister_allocation(id));
        assert!(!t.unregister_allocation(id));
    }
}
