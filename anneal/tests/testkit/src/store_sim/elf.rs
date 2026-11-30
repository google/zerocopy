// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Synthesis and inspection of minimal ELF64 images, and resolution of
//! their `DT_NEEDED` dependency closure under `DT_RUNPATH`/`DT_RPATH`.

use std::{fs, path::Path};

use crate::TestResult;

#[path = "elf/build.rs"]
mod build;
#[path = "elf/resolve.rs"]
mod resolve;

pub use self::{build::build_elf64_image, resolve::resolve_elf64_dependency_closure};

/// Parsed subset of ELF64 little-endian headers used to validate split-store
/// fixtures against `anneal-rustc-capture` and `glibc` dynamic-loader rules.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Elf64Info {
    pub is_executable_or_dyn: bool,
    pub pt_interp: Option<String>,
    pub dt_needed: Vec<String>,
    pub dt_runpath: Option<String>,
    pub dt_rpath: Option<String>,
}

/// Specification for generating a minimal valid ELF64 little-endian image
/// carrying exact `PT_LOAD`, `PT_INTERP`, and `PT_DYNAMIC` metadata.
#[derive(Clone, Debug, Default)]
pub struct Elf64Spec {
    pub is_shared_object: bool,
    pub pt_interp: Option<String>,
    pub dt_needed: Vec<String>,
    pub dt_runpath: Option<String>,
    pub dt_rpath: Option<String>,
}

/// Inspect an ELF64 little-endian binary or DSO from disk.
pub fn inspect_elf64(path: &Path) -> TestResult<Elf64Info> {
    let bytes =
        fs::read(path).map_err(|error| format!("read ELF {}: {error}", path.display()))?;
    if bytes.len() < 64 || &bytes[0..4] != b"\x7fELF" || bytes[4] != 2 || bytes[5] != 1 {
        return Err(format!("not a valid ELF64-LE binary: {}", path.display()));
    }
    let e_type = u16::from_le_bytes(bytes[16..18].try_into().unwrap());
    let e_phoff = u64::from_le_bytes(bytes[32..40].try_into().unwrap()) as usize;
    let e_phentsize = u16::from_le_bytes(bytes[54..56].try_into().unwrap()) as usize;
    let e_phnum = u16::from_le_bytes(bytes[56..58].try_into().unwrap()) as usize;
    let ph_end = e_phoff
        .checked_add(e_phentsize.saturating_mul(e_phnum))
        .ok_or_else(|| "ELF program header overflow".to_string())?;
    if e_phentsize < 56 || ph_end > bytes.len() {
        return Err(format!("truncated ELF program headers in {}", path.display()));
    }

    let mut loads: Vec<(u64, u64, u64)> = Vec::new();
    let mut pt_interp = None;
    let mut dynamic_seg = None;
    for i in 0..e_phnum {
        let base = e_phoff + i * e_phentsize;
        let p_type = u32::from_le_bytes(bytes[base..base + 4].try_into().unwrap());
        let p_offset = u64::from_le_bytes(bytes[base + 8..base + 16].try_into().unwrap());
        let p_vaddr = u64::from_le_bytes(bytes[base + 16..base + 24].try_into().unwrap());
        let p_filesz = u64::from_le_bytes(bytes[base + 32..base + 40].try_into().unwrap());
        match p_type {
            1 => loads.push((p_vaddr, p_offset, p_filesz)),
            2 => dynamic_seg = Some((p_offset as usize, p_filesz as usize)),
            3 if pt_interp.is_none() => {
                let start = p_offset as usize;
                let end = start.saturating_add(p_filesz as usize);
                if end <= bytes.len() {
                    let raw = &bytes[start..end];
                    let nul = raw.iter().position(|&b| b == 0).unwrap_or(raw.len());
                    pt_interp = std::str::from_utf8(&raw[..nul]).ok().map(str::to_owned);
                }
            }
            _ => {}
        }
    }

    let mut dt_needed = Vec::new();
    let mut dt_runpath = None;
    let mut dt_rpath = None;
    if let Some((dyn_off, dyn_sz)) = dynamic_seg
        && dyn_off.saturating_add(dyn_sz) <= bytes.len()
    {
        let mut strtab_vaddr = None;
        let mut strsz = None;
        let mut needed_offs = Vec::new();
        let mut rpath_off = None;
        let mut runpath_off = None;
        for chunk in bytes[dyn_off..dyn_off + dyn_sz].as_chunks::<16>().0 {
            let tag = i64::from_le_bytes(chunk[0..8].try_into().unwrap());
            let val = u64::from_le_bytes(chunk[8..16].try_into().unwrap());
            match tag {
                0 => break,
                1 => needed_offs.push(val),
                5 => strtab_vaddr = Some(val),
                10 => strsz = Some(val),
                15 => rpath_off = Some(val),
                29 => runpath_off = Some(val),
                _ => {}
            }
        }
        if let (Some(sv), Some(ss)) = (strtab_vaddr, strsz)
            && let Some(strtab_off) = vaddr_to_offset(&loads, sv, ss)
            && let Some(end) = usize::try_from(ss).ok().and_then(|n| strtab_off.checked_add(n))
            && let Some(strtab) = bytes.get(strtab_off..end)
        {
            let read_cstr = |off: u64| -> Option<String> {
                let tail = strtab.get(off as usize..)?;
                let nul = tail.iter().position(|&b| b == 0).unwrap_or(tail.len());
                std::str::from_utf8(&tail[..nul]).ok().map(str::to_owned)
            };
            for off in needed_offs {
                if let Some(s) = read_cstr(off) {
                    dt_needed.push(s);
                }
            }
            dt_runpath = runpath_off.and_then(read_cstr);
            dt_rpath = rpath_off.and_then(read_cstr);
        }
    }

    Ok(Elf64Info {
        is_executable_or_dyn: e_type == 2 || e_type == 3,
        pt_interp,
        dt_needed,
        dt_runpath,
        dt_rpath,
    })
}

pub(super) fn vaddr_to_offset(loads: &[(u64, u64, u64)], vaddr: u64, len: u64) -> Option<usize> {
    for &(pv, po, pfs) in loads {
        let Some(rel) = vaddr.checked_sub(pv) else {
            continue;
        };
        if let Some(end) = rel.checked_add(len)
            && end <= pfs
            && let Some(off) = po.checked_add(rel).and_then(|v| usize::try_from(v).ok())
        {
            return Some(off);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn minimal_elf(e_type: u16, phoff: u64, entsz: u16, phnum: u16, extra: usize) -> Vec<u8> {
        let mut b = vec![0u8; 64 + extra];
        b[0..4].copy_from_slice(b"\x7fELF");
        b[4] = 2;
        b[5] = 1;
        b[6] = 1;
        b[16..18].copy_from_slice(&e_type.to_le_bytes());
        b[32..40].copy_from_slice(&phoff.to_le_bytes());
        b[54..56].copy_from_slice(&entsz.to_le_bytes());
        b[56..58].copy_from_slice(&phnum.to_le_bytes());
        b
    }

    fn write_phdr(b: &mut [u8], off: usize, p_type: u32, p_offset: u64, p_filesz: u64) {
        b[off..off + 4].copy_from_slice(&p_type.to_le_bytes());
        b[off + 8..off + 16].copy_from_slice(&p_offset.to_le_bytes());
        b[off + 32..off + 40].copy_from_slice(&p_filesz.to_le_bytes());
    }

    fn inspect_bytes(dir: &Path, name: &str, bytes: &[u8]) -> TestResult<Elf64Info> {
        let p = dir.join(name);
        fs::write(&p, bytes).unwrap();
        inspect_elf64(&p)
    }

    #[test]
    fn inspect_elf64_validates_headers_and_e_type() {
        let dir = tempfile::tempdir().unwrap();
        assert!(inspect_elf64(&dir.path().join("missing")).unwrap_err().contains("read ELF"));

        let err = |n, b: &[u8]| inspect_bytes(dir.path(), n, b).unwrap_err();
        assert!(err("short", &minimal_elf(2, 0, 56, 0, 0)[..63]).contains("valid ELF64-LE"));
        let mut bad_magic = minimal_elf(2, 64, 56, 0, 0);
        bad_magic[0] = b'X';
        assert!(err("magic", &bad_magic).contains("valid ELF64-LE"));
        let mut bad_cls = minimal_elf(2, 64, 56, 0, 0);
        bad_cls[4] = 1;
        assert!(err("cls", &bad_cls).contains("valid ELF64-LE"));
        let mut bad_data = minimal_elf(2, 64, 56, 0, 0);
        bad_data[5] = 2;
        assert!(err("data", &bad_data).contains("valid ELF64-LE"));
        assert!(err("small_ent", &minimal_elf(2, 64, 55, 0, 0)).contains("truncated ELF program"));
        assert!(err("ovf", &minimal_elf(2, u64::MAX - 10, 56, 1, 0)).contains("overflow"));
        assert!(err("trunc_ph", &minimal_elf(2, 64, 56, 1, 55)).contains("truncated ELF program"));
        assert!(
            inspect_bytes(dir.path(), "ok_ph", &minimal_elf(2, 64, 56, 1, 56))
                .unwrap()
                .is_executable_or_dyn
        );

        let is_exec = |t, n| {
            inspect_bytes(dir.path(), n, &minimal_elf(t, 64, 56, 0, 0))
                .unwrap()
                .is_executable_or_dyn
        };
        assert!(is_exec(3, "dyn") && !is_exec(1, "rel") && !is_exec(4, "core"));
    }

    #[test]
    fn inspect_elf64_pt_interp_dt_null_and_vaddr_to_offset() {
        let dir = tempfile::tempdir().unwrap();
        // 2x PT_INTERP (first wins + NUL trim) and DT_NULL stop.
        let (phoff, dyn_off, str_off) = (64usize, 64 + 4 * 56, 64 + 4 * 56 + 7 * 16);
        let strtab = b"\0a.so\0tail\0";
        let i1 = str_off + strtab.len();
        let mut b = minimal_elf(2, phoff as u64, 56, 4, 4 * 56 + 7 * 16 + strtab.len() + 32);
        let blen = b.len() as u64;
        // PT_LOAD covering full file at vaddr 0x1000
        write_phdr(&mut b, phoff, 1, 0, blen);
        b[phoff + 16..phoff + 24].copy_from_slice(&0x1000u64.to_le_bytes());
        write_phdr(&mut b, phoff + 56, 3, i1 as u64, 15);
        b[i1..i1 + 15].copy_from_slice(b"/first\0ignored!");
        write_phdr(&mut b, phoff + 112, 3, (i1 + 16) as u64, 7);
        b[i1 + 16..i1 + 23].copy_from_slice(b"/second");
        write_phdr(&mut b, phoff + 168, 2, dyn_off as u64, 7 * 16);
        let tags: [(i64, u64); 7] = [
            (5, 0x1000 + str_off as u64),
            (10, strtab.len() as u64),
            (1, 1),
            (0, 0),
            (1, 6),
            (15, 6),
            (29, 6),
        ];
        for (idx, (t, v)) in tags.into_iter().enumerate() {
            b[dyn_off + idx * 16..dyn_off + idx * 16 + 8].copy_from_slice(&t.to_le_bytes());
            b[dyn_off + idx * 16 + 8..dyn_off + idx * 16 + 16].copy_from_slice(&v.to_le_bytes());
        }
        b[str_off..str_off + strtab.len()].copy_from_slice(strtab);

        let info = inspect_bytes(dir.path(), "dyn_null", &b).unwrap();
        assert_eq!(info.pt_interp.as_deref(), Some("/first"));
        assert_eq!(info.dt_needed, vec!["a.so"]);
        assert_eq!((info.dt_rpath, info.dt_runpath), (None, None));

        let mut no_nul = minimal_elf(2, 64, 56, 1, 56 + 7);
        write_phdr(&mut no_nul, 64, 3, 64 + 56, 7);
        no_nul[64 + 56..64 + 56 + 7].copy_from_slice(b"/no_nul");
        assert_eq!(
            inspect_bytes(dir.path(), "no_nul", &no_nul).unwrap().pt_interp.as_deref(),
            Some("/no_nul")
        );

        let loads = [(0x1000, 0x200, 0x100)];
        assert_eq!(vaddr_to_offset(&loads, 0x0fff, 1), None);
        assert_eq!(vaddr_to_offset(&loads, 0x1080, 0x80), Some(0x280));
        assert_eq!(vaddr_to_offset(&loads, 0x1080, 0x81), None);
        assert_eq!(vaddr_to_offset(&loads, 0x1000, u64::MAX), None);
        assert_eq!(vaddr_to_offset(&[(0x1000, u64::MAX, 0x100)], 0x1001, 1), None);
    }
}
