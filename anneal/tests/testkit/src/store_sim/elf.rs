// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Synthesis and inspection of minimal ELF64 images, and resolution of
//! their `DT_NEEDED` dependency closure under `DT_RUNPATH`/`DT_RPATH`.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use crate::TestResult;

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

/// Simulate glibc `elf/dl-load.c` `DT_RUNPATH` / `DT_RPATH` / `DT_NEEDED`
/// transitive dependency resolution for an ELF64 root executable inside a
/// split store (with zero ambient `/lib` fallback).
pub fn resolve_elf64_dependency_closure(root_exe: &Path) -> TestResult<Vec<PathBuf>> {
    let mut loaded_names: BTreeSet<String> = BTreeSet::new();
    let mut loaded_paths: Vec<PathBuf> = Vec::new();
    resolve_recursive(root_exe, &[], &mut loaded_names, &mut loaded_paths)?;
    Ok(loaded_paths)
}

fn expand_origin(raw: &str, obj_path: &Path) -> Vec<PathBuf> {
    let origin = obj_path.parent().unwrap_or_else(|| Path::new("/"));
    raw.split(':')
        .filter(|s| !s.is_empty())
        .map(|entry| {
            let expanded = entry
                .replace("${ORIGIN}", &origin.to_string_lossy())
                .replace("$ORIGIN", &origin.to_string_lossy());
            PathBuf::from(expanded)
        })
        .collect()
}

fn resolve_recursive(
    obj_path: &Path,
    ancestor_rpaths: &[PathBuf],
    loaded_names: &mut BTreeSet<String>,
    loaded_paths: &mut Vec<PathBuf>,
) -> TestResult {
    let info = inspect_elf64(obj_path)?;
    // Per glibc `elf/dl-load.c`: `DT_RPATH` of an object is searched only when
    // that object has `DT_RUNPATH == NULL`; otherwise `DT_RUNPATH` supersedes
    // both its own and ancestor `DT_RPATH` entries for its direct `DT_NEEDED`.
    let has_runpath = info.dt_runpath.is_some();
    let own_runpath = info
        .dt_runpath
        .as_deref()
        .map(|s| expand_origin(s, obj_path))
        .unwrap_or_default();
    let own_rpath = info
        .dt_rpath
        .as_deref()
        .map(|s| expand_origin(s, obj_path))
        .unwrap_or_default();

    let mut search_dirs: Vec<PathBuf> = Vec::new();
    let mut next_ancestor_rpaths: Vec<PathBuf> = Vec::new();
    if !has_runpath {
        search_dirs.extend(own_rpath.iter().cloned());
        search_dirs.extend(ancestor_rpaths.iter().cloned());
        next_ancestor_rpaths.extend(own_rpath);
        next_ancestor_rpaths.extend(ancestor_rpaths.iter().cloned());
    } else {
        search_dirs.extend(own_runpath);
    }

    let mut direct_children = Vec::new();
    for needed in &info.dt_needed {
        if loaded_names.contains(needed) {
            continue;
        }
        let found = search_dirs
            .iter()
            .map(|dir| dir.join(needed))
            .find(|cand| cand.is_file())
            .ok_or_else(|| {
                format!(
                    "ELF loader could not resolve {needed} for {} (search_dirs={search_dirs:?})",
                    obj_path.display()
                )
            })?;
        loaded_names.insert(needed.clone());
        loaded_paths.push(found.clone());
        direct_children.push(found);
    }

    for child in direct_children {
        resolve_recursive(&child, &next_ancestor_rpaths, loaded_names, loaded_paths)?;
    }
    Ok(())
}
