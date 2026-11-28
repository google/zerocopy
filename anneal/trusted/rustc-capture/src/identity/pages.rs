// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Comparison of mapped file pages against the hashed file contents.

use super::*;

/// One accessible `/proc/self/maps` range of a file, with the pagemap entry
/// of each of its pages.
#[cfg(any(target_os = "linux", test))]
pub(super) struct MappedSegment {
    pub(super) start: usize,
    pub(super) file_offset: u64,
    /// File offset one past the last byte the range maps.
    pub(super) file_end: u64,
    pub(super) executable: bool,
    pub(super) pagemap: Vec<u64>,
    /// Pathname `/proc/self/maps` printed for the range, if any.
    pub(super) pathname: Option<Vec<u8>>,
}

/// Collect every range of `maps` whose identity is `maps_id` and that grants
/// any access. Only `---` guard ranges, which the process cannot touch, are
/// omitted; a range that grants access but cannot be read through
/// `/proc/self/mem` fails the comparison with an error.
///
/// The pagemap is sampled before any memory is compared, so a page that the
/// process privately modifies after sampling is compared as file-backed and
/// fails rather than being skipped.
#[cfg(any(target_os = "linux", test))]
pub(super) fn collect_mapped_segments(
    maps: MapsView<'_>,
    maps_id: (u64, u64),
    page_size: usize,
) -> io::Result<Vec<MappedSegment>> {
    let misaligned = || io::Error::new(io::ErrorKind::InvalidData, "misaligned maps range");
    let mut segments = Vec::new();
    for raw_line in maps.bytes.split(|&b| b == b'\n') {
        let Some(entry) = parse_maps_line(raw_line) else {
            continue;
        };
        if (entry.dev, entry.inode) != maps_id || entry.perms.starts_with(b"---") {
            continue;
        }
        if entry.start % page_size != 0
            || entry.end % page_size != 0
            || entry.offset % (page_size as u64) != 0
        {
            return Err(misaligned());
        }
        let count = (entry.end - entry.start) / page_size;
        let file_end = u64::try_from(entry.end - entry.start)
            .ok()
            .and_then(|len| entry.offset.checked_add(len))
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "maps range overflows"))?;
        let pagemap = maps.process.pagemap(entry.start, count)?;
        if pagemap.len() != count {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "short pagemap read",
            ));
        }
        segments.push(MappedSegment {
            start: entry.start,
            file_offset: entry.offset,
            file_end,
            executable: entry.perms.contains(&b'x'),
            pagemap,
            pathname: entry.pathname.map(<[u8]>::to_vec),
        });
    }
    Ok(segments)
}

/// Hash `file` from offset zero and compare `segments` against the hashed
/// bytes as described on [`open_and_hash_if_dev_ino_matches`]. Return the
/// digest, or `Ok(None)` on any mismatch.
#[cfg(any(target_os = "linux", test))]
pub(super) fn hash_and_compare_mapped_pages(
    file: &mut fs::File,
    file_len: u64,
    segments: &[MappedSegment],
    page_size: usize,
    process: &dyn ProcessView,
) -> io::Result<Option<String>> {
    use std::io::Read;

    let mut hasher = Sha256::new();
    let mut buffer = vec![0u8; 1 << 20];
    let mut memory = Vec::new();
    let mut compared_executable = false;
    let mut pos = 0u64;
    loop {
        let read = file.read(&mut buffer)?;
        if read == 0 {
            break;
        }
        let chunk = &buffer[..read];
        hasher.update(chunk);
        for segment in segments {
            if !compare_mapped_range(
                segment,
                pos,
                chunk,
                page_size,
                process,
                &mut memory,
                &mut compared_executable,
            )? {
                return Ok(None);
            }
        }
        pos += read as u64;
    }
    if pos != file_len {
        return Err(io::Error::other("file length changed while hashing"));
    }
    // The kernel zero-fills the part of a mapping's final page that lies past
    // end-of-file; pages wholly past end-of-file cannot be accessed at all.
    for segment in segments {
        let tail_start = pos.max(segment.file_offset);
        let tail_len = segment.file_end.saturating_sub(tail_start);
        if tail_len >= page_size as u64 {
            return Ok(None);
        }
        let zeros = vec![0u8; tail_len as usize];
        if !compare_mapped_range(
            segment,
            tail_start,
            &zeros,
            page_size,
            process,
            &mut memory,
            &mut compared_executable,
        )? {
            return Ok(None);
        }
    }
    if !compared_executable {
        return Ok(None);
    }
    Ok(Some(digest_to_hex(hasher.finalize().as_ref())))
}

/// Compare the part of `segment` that maps file bytes
/// `[chunk_offset, chunk_offset + chunk.len())` against `chunk`, page by page.
/// Return `Ok(false)` if a file-backed page differs or an executable page has
/// been privately modified.
#[cfg(any(target_os = "linux", test))]
fn compare_mapped_range(
    segment: &MappedSegment,
    chunk_offset: u64,
    chunk: &[u8],
    page_size: usize,
    process: &dyn ProcessView,
    memory: &mut Vec<u8>,
    compared_executable: &mut bool,
) -> io::Result<bool> {
    let lo = segment.file_offset.max(chunk_offset);
    let hi = segment
        .file_end
        .min(chunk_offset.saturating_add(chunk.len() as u64));
    if lo >= hi {
        return Ok(true);
    }
    memory.resize((hi - lo) as usize, 0);
    process.read_memory(segment.start + (lo - segment.file_offset) as usize, memory)?;
    let mut cursor = lo;
    while cursor < hi {
        let page_index = ((cursor - segment.file_offset) / page_size as u64) as usize;
        let page_end = (segment.file_offset + (page_index as u64 + 1) * page_size as u64).min(hi);
        if pagemap_entry_reflects_file(segment.pagemap[page_index]) {
            let expected =
                &chunk[(cursor - chunk_offset) as usize..(page_end - chunk_offset) as usize];
            let actual = &memory[(cursor - lo) as usize..(page_end - lo) as usize];
            if expected != actual {
                return Ok(false);
            }
            *compared_executable |= segment.executable;
        } else if segment.executable {
            return Ok(false);
        }
        cursor = page_end;
    }
    Ok(true)
}
