// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Minimal ELF64 little-endian image synthesis.

use super::Elf64Spec;

/// Synthesize a minimal, header-valid ELF64 little-endian executable or shared
/// object containing `PT_LOAD`, optional `PT_INTERP`, and `PT_DYNAMIC`
/// (`DT_STRTAB`, `DT_STRSZ`, `DT_NEEDED`, `DT_RUNPATH`, `DT_RPATH`, `DT_NULL`).
pub fn build_elf64_image(spec: &Elf64Spec) -> Vec<u8> {
    const EHDR_SIZE: usize = 64;
    const PHDR_SIZE: usize = 56;
    const VADDR_BASE: u64 = 0x0040_0000;

    let mut strtab = vec![0u8];
    let mut push_str = |s: &str| -> u64 {
        let off = strtab.len() as u64;
        strtab.extend_from_slice(s.as_bytes());
        strtab.push(0);
        off
    };

    let mut dyn_entries: Vec<(i64, u64)> = Vec::new();
    for needed in &spec.dt_needed {
        let off = push_str(needed);
        dyn_entries.push((1, off)); // DT_NEEDED
    }
    if let Some(runpath) = &spec.dt_runpath {
        let off = push_str(runpath);
        dyn_entries.push((29, off)); // DT_RUNPATH
    }
    if let Some(rpath) = &spec.dt_rpath {
        let off = push_str(rpath);
        dyn_entries.push((15, off)); // DT_RPATH
    }

    let phnum = 2 + usize::from(spec.pt_interp.is_some()); // PT_LOAD + PT_DYNAMIC [+ PT_INTERP]
    let ph_end = EHDR_SIZE + phnum * PHDR_SIZE;
    let interp_bytes = spec.pt_interp.as_ref().map(|s| {
        let mut b = s.as_bytes().to_vec();
        b.push(0);
        b
    });
    let interp_off = ph_end;
    let interp_len = interp_bytes.as_ref().map_or(0, Vec::len);
    let dyn_off = align8(interp_off + interp_len);

    // Reserve slots for DT_STRTAB, DT_STRSZ, and DT_NULL.
    let dyn_count = dyn_entries.len() + 3;
    let dyn_sz = dyn_count * 16;
    let strtab_off = dyn_off + dyn_sz;
    let total_len = strtab_off + strtab.len();

    let mut buf = vec![0u8; total_len];
    // ELF64 header
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2; // ELFCLASS64
    buf[5] = 1; // ELFDATA2LSB
    buf[6] = 1; // EV_CURRENT
    let e_type: u16 = if spec.is_shared_object { 3 } else { 2 };
    buf[16..18].copy_from_slice(&e_type.to_le_bytes());
    buf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    buf[20..24].copy_from_slice(&1u32.to_le_bytes()); // e_version
    buf[24..32].copy_from_slice(&VADDR_BASE.to_le_bytes()); // e_entry
    buf[32..40].copy_from_slice(&(EHDR_SIZE as u64).to_le_bytes()); // e_phoff
    buf[52..54].copy_from_slice(&(EHDR_SIZE as u16).to_le_bytes()); // e_ehsize
    buf[54..56].copy_from_slice(&(PHDR_SIZE as u16).to_le_bytes()); // e_phentsize
    buf[56..58].copy_from_slice(&(phnum as u16).to_le_bytes()); // e_phnum

    fn write_phdr(
        buf: &mut [u8],
        idx: usize,
        p_type: u32,
        p_flags: u32,
        off: usize,
        sz: usize,
    ) {
        let base = EHDR_SIZE + idx * PHDR_SIZE;
        let vaddr = VADDR_BASE + off as u64;
        buf[base..base + 4].copy_from_slice(&p_type.to_le_bytes());
        buf[base + 4..base + 8].copy_from_slice(&p_flags.to_le_bytes());
        buf[base + 8..base + 16].copy_from_slice(&(off as u64).to_le_bytes());
        buf[base + 16..base + 24].copy_from_slice(&vaddr.to_le_bytes());
        buf[base + 24..base + 32].copy_from_slice(&vaddr.to_le_bytes());
        buf[base + 32..base + 40].copy_from_slice(&(sz as u64).to_le_bytes());
        buf[base + 40..base + 48].copy_from_slice(&(sz as u64).to_le_bytes());
        buf[base + 48..base + 56].copy_from_slice(&0x1000u64.to_le_bytes());
    }

    // PT_LOAD covering the image so vaddr -> offset translation succeeds.
    write_phdr(&mut buf, 0, 1, 5, 0, total_len);
    let mut next_ph = 1;
    if let Some(interp) = &interp_bytes {
        buf[interp_off..interp_off + interp.len()].copy_from_slice(interp);
        write_phdr(&mut buf, next_ph, 3, 4, interp_off, interp.len()); // PT_INTERP
        next_ph += 1;
    }
    write_phdr(&mut buf, next_ph, 2, 6, dyn_off, dyn_sz); // PT_DYNAMIC

    dyn_entries.push((5, VADDR_BASE + strtab_off as u64)); // DT_STRTAB
    dyn_entries.push((10, strtab.len() as u64)); // DT_STRSZ
    dyn_entries.push((0, 0)); // DT_NULL

    for (i, (tag, val)) in dyn_entries.into_iter().enumerate() {
        let off = dyn_off + i * 16;
        buf[off..off + 8].copy_from_slice(&tag.to_le_bytes());
        buf[off + 8..off + 16].copy_from_slice(&val.to_le_bytes());
    }
    buf[strtab_off..strtab_off + strtab.len()].copy_from_slice(&strtab);
    buf
}

fn align8(n: usize) -> usize {
    (n + 7) & !7
}
