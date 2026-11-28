// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The process view abstraction over `/proc` and its fdinfo, mountinfo, auxv,
//! and pagemap parsers.

use super::*;

/// Process state consulted to confirm the file behind a `/proc/self/maps`
/// entry when the entry's `(st_dev, st_ino)` does not identify it uniquely.
#[cfg(any(target_os = "linux", test))]
pub(super) trait ProcessView {
    /// Return the device number of the superblock of the mount through which
    /// `file` was opened. This is the device `/proc/self/maps` prints for
    /// mappings of `file`.
    fn superblock_dev(&self, file: &fs::File) -> io::Result<u64>;

    /// Return the base page size in which `/proc/self/maps` ranges and
    /// `/proc/self/pagemap` entries are expressed.
    fn page_size(&self) -> io::Result<usize>;

    /// Return the `/proc/self/pagemap` entries of the `count` pages starting
    /// at the page-aligned address `addr`.
    fn pagemap(&self, addr: usize, count: usize) -> io::Result<Vec<u64>>;

    /// Fill `buf` with this process's memory starting at `addr`.
    fn read_memory(&self, addr: usize, buf: &mut [u8]) -> io::Result<()>;
}

/// Raw `/proc/self/maps` contents paired with the [`ProcessView`] that
/// confirms ambiguous entries.
#[cfg(any(target_os = "linux", test))]
#[derive(Clone, Copy)]
pub(super) struct MapsView<'a> {
    pub(super) bytes: &'a [u8],
    pub(super) process: &'a dyn ProcessView,
}

/// [`ProcessView`] of the running process, backed by `/proc/self`.
#[cfg(any(target_os = "linux", test))]
#[derive(Default)]
pub(super) struct LiveProcess {
    /// `/proc/self/mountinfo`, read once per verification; `None` if it was
    /// unreadable.
    mountinfo: std::cell::OnceCell<Option<Vec<u8>>>,
    /// `AT_PAGESZ` from `/proc/self/auxv`; `None` if it was unavailable.
    page_size: std::cell::OnceCell<Option<usize>>,
    /// Open `/proc/self/mem`; `None` if it could not be opened.
    mem: std::cell::OnceCell<Option<fs::File>>,
}

#[cfg(any(target_os = "linux", test))]
impl ProcessView for LiveProcess {
    // Linux prints the inode's superblock device `i_sb->s_dev` both in
    // `/proc/<pid>/maps` (`show_map_vma`) and in the third field of
    // `/proc/<pid>/mountinfo` (`show_mountinfo`), and `/proc/<pid>/fdinfo/<fd>`
    // names the mount of an open file in its `mnt_id` field. Resolving through
    // the open descriptor rather than a path keeps the answer tied to the
    // inode that was opened and hashed.
    #[cfg(unix)]
    fn superblock_dev(&self, file: &fs::File) -> io::Result<u64> {
        use std::os::fd::AsRawFd;

        let fdinfo = fs::read(format!("/proc/self/fdinfo/{}", file.as_raw_fd()))?;
        let mnt_id = parse_fdinfo_mnt_id(&fdinfo).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidData, "fdinfo has no mnt_id")
        })?;
        let mountinfo = self
            .mountinfo
            .get_or_init(|| fs::read("/proc/self/mountinfo").ok())
            .as_deref()
            .ok_or_else(|| io::Error::other("cannot read /proc/self/mountinfo"))?;
        parse_mountinfo_dev(mountinfo, mnt_id).ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::NotFound,
                format!("mount {mnt_id} not found in /proc/self/mountinfo"),
            )
        })
    }

    fn page_size(&self) -> io::Result<usize> {
        self.page_size
            .get_or_init(|| parse_auxv_page_size(&fs::read("/proc/self/auxv").ok()?))
            .ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "auxv has no valid AT_PAGESZ")
            })
    }

    #[cfg(unix)]
    fn pagemap(&self, addr: usize, count: usize) -> io::Result<Vec<u64>> {
        use std::os::unix::fs::FileExt;

        const ENTRY_BYTES: usize = 8;
        let page_size = self.page_size()?;
        let overflow = || io::Error::new(io::ErrorKind::InvalidInput, "pagemap range overflows");
        let len = count.checked_mul(ENTRY_BYTES).ok_or_else(overflow)?;
        let offset = u64::try_from(addr / page_size)
            .ok()
            .and_then(|page| page.checked_mul(ENTRY_BYTES as u64))
            .ok_or_else(overflow)?;
        let mut raw = vec![0u8; len];
        fs::File::open("/proc/self/pagemap")?.read_exact_at(&mut raw, offset)?;
        Ok(raw
            .chunks_exact(ENTRY_BYTES)
            .map(|entry| u64::from_ne_bytes(entry.try_into().unwrap()))
            .collect())
    }

    #[cfg(unix)]
    fn read_memory(&self, addr: usize, buf: &mut [u8]) -> io::Result<()> {
        use std::os::unix::fs::FileExt;

        let offset = u64::try_from(addr)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "address overflows"))?;
        self.mem
            .get_or_init(|| fs::File::open("/proc/self/mem").ok())
            .as_ref()
            .ok_or_else(|| io::Error::other("cannot open /proc/self/mem"))?
            .read_exact_at(buf, offset)
    }

    #[cfg(not(unix))]
    fn superblock_dev(&self, _file: &fs::File) -> io::Result<u64> {
        Err(io::Error::from(io::ErrorKind::Unsupported))
    }

    #[cfg(not(unix))]
    fn pagemap(&self, _addr: usize, _count: usize) -> io::Result<Vec<u64>> {
        Err(io::Error::from(io::ErrorKind::Unsupported))
    }

    #[cfg(not(unix))]
    fn read_memory(&self, _addr: usize, _buf: &mut [u8]) -> io::Result<()> {
        Err(io::Error::from(io::ErrorKind::Unsupported))
    }
}

/// Return the `mnt_id` field of a `/proc/<pid>/fdinfo/<fd>` file.
#[cfg(any(target_os = "linux", test))]
pub(super) fn parse_fdinfo_mnt_id(fdinfo: &[u8]) -> Option<u64> {
    fdinfo.split(|&b| b == b'\n').find_map(|line| {
        let value = line.strip_prefix(b"mnt_id:")?;
        parse_dec_u64(value.trim_ascii())
    })
}

/// Return the superblock device of mount `mnt_id` in a
/// `/proc/<pid>/mountinfo` file, encoded like `MetadataExt::dev()`.
///
/// The third field is the superblock's `major:minor` in decimal, unlike the
/// hexadecimal device numbers in `/proc/<pid>/maps`.
#[cfg(any(target_os = "linux", test))]
pub(super) fn parse_mountinfo_dev(mountinfo: &[u8], mnt_id: u64) -> Option<u64> {
    let mut found = None;
    for line in mountinfo.split(|&b| b == b'\n') {
        let mut fields = line.split(|&b| b == b' ');
        if fields.next().and_then(parse_dec_u64) != Some(mnt_id) {
            continue;
        }
        let (major, minor) = split_once_byte(fields.nth(1)?, b':')?;
        let dev = linux_makedev(parse_dec_u64(major)?, parse_dec_u64(minor)?);
        if found.replace(dev).is_some() {
            return None;
        }
    }
    found
}

/// Return the `AT_PAGESZ` value from a native-endian `/proc/<pid>/auxv`.
#[cfg(any(target_os = "linux", test))]
pub(super) fn parse_auxv_page_size(auxv: &[u8]) -> Option<usize> {
    const AT_NULL: usize = 0;
    const AT_PAGESZ: usize = 6;
    const WORD: usize = size_of::<usize>();
    for pair in auxv.chunks_exact(2 * WORD) {
        let key = usize::from_ne_bytes(pair[..WORD].try_into().ok()?);
        let value = usize::from_ne_bytes(pair[WORD..].try_into().ok()?);
        match key {
            AT_NULL => break,
            AT_PAGESZ => return value.is_power_of_two().then_some(value),
            _ => {}
        }
    }
    None
}

/// Return whether a `/proc/self/pagemap` entry describes a page whose mapped
/// contents still come from the kernel page cache of the backing file.
///
/// A private file mapping's page is either not yet faulted in (reads fault in
/// the page-cache page), present as the page-cache page itself (the
/// "file-page" bit), or a private anonymous copy made by a write (present
/// without the file-page bit, or swapped out). Only the last kind can differ
/// from the file. Bit assignments follow
/// <https://docs.kernel.org/admin-guide/mm/pagemap.html>.
#[cfg(any(target_os = "linux", test))]
pub(super) fn pagemap_entry_reflects_file(entry: u64) -> bool {
    const PRESENT: u64 = 1 << 63;
    const SWAPPED: u64 = 1 << 62;
    const FILE_PAGE: u64 = 1 << 61;
    if entry & SWAPPED != 0 {
        return false;
    }
    entry & PRESENT == 0 || entry & FILE_PAGE != 0
}
