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
