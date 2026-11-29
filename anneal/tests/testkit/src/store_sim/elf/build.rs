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

#[cfg(test)]
mod tests {
    use std::fs;

    use super::*;
    use crate::store_sim::elf::{Elf64Info, inspect_elf64};

    fn u16_le(b: &[u8], off: usize) -> u16 {
        u16::from_le_bytes(b[off..off + 2].try_into().unwrap())
    }
    fn u32_le(b: &[u8], off: usize) -> u32 {
        u32::from_le_bytes(b[off..off + 4].try_into().unwrap())
    }
    fn u64_le(b: &[u8], off: usize) -> u64 {
        u64::from_le_bytes(b[off..off + 8].try_into().unwrap())
    }
    fn i64_le(b: &[u8], off: usize) -> i64 {
        i64::from_le_bytes(b[off..off + 8].try_into().unwrap())
    }

    #[test]
    fn align8_rounds_up_multiples_and_non_multiples() {
        for (n, want) in [(0, 0), (1, 8), (7, 8), (8, 8), (9, 16), (16, 16)] {
            assert_eq!(align8(n), want, "align8({n})");
        }
    }

    #[test]
    fn build_elf64_image_headers_dynamic_entries_and_inspect_round_trip() {
        let tmp = tempfile::tempdir().unwrap();
        let exec_spec = Elf64Spec {
            is_shared_object: false,
            pt_interp: Some("/lib/ld-test.so.2".into()),
            dt_needed: vec!["liba.so".into(), "libb.so".into()],
            dt_runpath: Some("/run/p".into()),
            dt_rpath: Some("/old/p".into()),
        };
        let img = build_elf64_image(&exec_spec);
        assert_eq!(&img[0..7], b"\x7fELF\x02\x01\x01");
        assert_eq!((u16_le(&img, 16), u16_le(&img, 18), u32_le(&img, 20)), (2, 62, 1));
        assert_eq!((u64_le(&img, 24), u64_le(&img, 32)), (0x0040_0000, 64));
        assert_eq!((u16_le(&img, 52), u16_le(&img, 54), u16_le(&img, 56)), (64, 56, 3));

        // PT_LOAD (0), PT_INTERP (1), PT_DYNAMIC (2)
        let ph0 = (u32_le(&img, 64), u32_le(&img, 68), u64_le(&img, 72), u64_le(&img, 96));
        assert_eq!(ph0, (1, 5, 0, img.len() as u64));
        assert_eq!((u64_le(&img, 80), u64_le(&img, 88)), (0x0040_0000, 0x0040_0000));
        assert_eq!((u64_le(&img, 104), u64_le(&img, 112)), (img.len() as u64, 0x1000));

        let ph1_off = 64 + 56;
        let interp_off = u64_le(&img, ph1_off + 8) as usize;
        let interp_sz = u64_le(&img, ph1_off + 32) as usize;
        assert_eq!((u32_le(&img, ph1_off), u32_le(&img, ph1_off + 4)), (3, 4));
        assert_eq!(interp_off, 64 + 3 * 56);
        assert_eq!(&img[interp_off..interp_off + interp_sz], b"/lib/ld-test.so.2\0");

        let ph2_off = 64 + 2 * 56;
        let dyn_off = u64_le(&img, ph2_off + 8) as usize;
        let dyn_sz = u64_le(&img, ph2_off + 32) as usize;
        assert_eq!((u32_le(&img, ph2_off), u32_le(&img, ph2_off + 4)), (2, 6));
        assert_eq!(dyn_off, align8(interp_off + interp_sz));
        assert_eq!(dyn_sz, 7 * 16);

        let entries: Vec<(i64, u64)> = (0..7)
            .map(|i| (i64_le(&img, dyn_off + i * 16), u64_le(&img, dyn_off + i * 16 + 8)))
            .collect();
        let strtab_off = (entries[4].1 - 0x0040_0000) as usize;
        let strtab_len = entries[5].1 as usize;
        let strtab = &img[strtab_off..strtab_off + strtab_len];
        let cstr = |off: u64| {
            let s = &strtab[off as usize..];
            let nul = s.iter().position(|&b| b == 0).unwrap();
            std::str::from_utf8(&s[..nul]).unwrap().to_string()
        };
        assert_eq!(strtab[0], 0);
        assert_eq!(strtab_off + strtab_len, img.len());
        assert_eq!(entries[0].0, 1);
        assert_eq!(cstr(entries[0].1), "liba.so");
        assert_eq!(entries[1].0, 1);
        assert_eq!(cstr(entries[1].1), "libb.so");
        assert_eq!(entries[2].0, 29);
        assert_eq!(cstr(entries[2].1), "/run/p");
        assert_eq!(entries[3].0, 15);
        assert_eq!(cstr(entries[3].1), "/old/p");
        assert_eq!((entries[4].0, entries[5].0, entries[6]), (5, 10, (0, 0)));

        let exec_path = tmp.path().join("app");
        fs::write(&exec_path, &img).unwrap();
        assert_eq!(
            inspect_elf64(&exec_path).unwrap(),
            Elf64Info {
                is_executable_or_dyn: true,
                pt_interp: Some("/lib/ld-test.so.2".into()),
                dt_needed: vec!["liba.so".into(), "libb.so".into()],
                dt_runpath: Some("/run/p".into()),
                dt_rpath: Some("/old/p".into()),
            }
        );

        let dso_spec = Elf64Spec { is_shared_object: true, ..Default::default() };
        let dso = build_elf64_image(&dso_spec);
        assert_eq!((u16_le(&dso, 16), u16_le(&dso, 56)), (3, 2));
        let dso_dyn = 64 + 56;
        assert_eq!((u32_le(&dso, dso_dyn), u64_le(&dso, dso_dyn + 32)), (2, 3 * 16));
        let dso_path = tmp.path().join("libfoo.so");
        fs::write(&dso_path, &dso).unwrap();
        assert_eq!(
            inspect_elf64(&dso_path).unwrap(),
            Elf64Info {
                is_executable_or_dyn: true,
                pt_interp: None,
                dt_needed: Vec::new(),
                dt_runpath: None,
                dt_rpath: None,
            }
        );
    }
}
