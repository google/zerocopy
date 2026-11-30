// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Symlink-safe dirfd and atomic report writer for `anneal-diff --out`.

#[cfg(unix)]
use std::{
    collections::hash_map::RandomState,
    ffi::{CString, OsStr},
    hash::BuildHasher as _,
    io::ErrorKind,
    os::{
        fd::{AsRawFd as _, FromRawFd as _, OwnedFd},
        unix::ffi::OsStrExt as _,
    },
    path::Component,
};
use std::{fs, io::Write as _, path::Path};

#[cfg(unix)]
struct TempEntryGuard<'a> {
    parent_fd: &'a OwnedFd,
    name: CString,
    armed: bool,
}

#[cfg(unix)]
impl Drop for TempEntryGuard<'_> {
    fn drop(&mut self) {
        if self.armed {
            // SAFETY: `parent_fd` is a valid open directory fd and `name`
            // is a NUL-terminated single-component filename created by us.
            let _ = unsafe { libc::unlinkat(self.parent_fd.as_raw_fd(), self.name.as_ptr(), 0) };
        }
    }
}

#[cfg(unix)]
fn os_str_to_single_component_cstring(part: &OsStr, label: &str) -> Result<CString, String> {
    let bytes = part.as_bytes();
    if bytes.is_empty() || bytes == b"." || bytes == b".." || bytes.contains(&b'/') {
        return Err(format!("invalid {label}: {}", Path::new(part).display()));
    }
    CString::new(bytes)
        .map_err(|_| format!("{label} contains interior NUL byte: {}", Path::new(part).display()))
}

#[cfg(unix)]
fn map_dir_open_err(err: std::io::Error, abs_out: &Path, verb: &str) -> String {
    match err.raw_os_error() {
        Some(libc::ELOOP) => format!("--out ancestor must not be a symlink: {}", abs_out.display()),
        Some(libc::ENOTDIR) => format!("--out ancestor is not a directory: {}", abs_out.display()),
        _ => format!("{verb} {}: {err}", abs_out.display()),
    }
}

#[cfg(unix)]
fn open_dir_step(dir_fd: &OwnedFd, seg_cstr: &CString) -> Result<OwnedFd, std::io::Error> {
    loop {
        // SAFETY: `dir_fd` is a valid open directory fd and
        // `seg_cstr` is a single-component NUL-terminated name.
        let fd = unsafe {
            libc::openat(
                dir_fd.as_raw_fd(),
                seg_cstr.as_ptr(),
                libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
            )
        };
        if fd >= 0 {
            // SAFETY: `fd >= 0` is newly opened and owned here.
            return Ok(unsafe { OwnedFd::from_raw_fd(fd) });
        }
        let err = std::io::Error::last_os_error();
        if err.kind() != ErrorKind::Interrupted {
            return Err(err);
        }
    }
}

#[cfg(unix)]
fn open_out_parent_fd(parent: &Path, abs_out: &Path) -> Result<OwnedFd, String> {
    let root_cstr = CString::new("/").expect("static root CString");
    let raw_root = loop {
        // SAFETY: `root_cstr` is a valid NUL-terminated string (`"/"`).
        let fd = unsafe {
            libc::open(root_cstr.as_ptr(), libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC)
        };
        if fd >= 0 {
            break fd;
        }
        let err = std::io::Error::last_os_error();
        if err.kind() != ErrorKind::Interrupted {
            return Err(format!("open root directory `/`: {err}"));
        }
    };
    // SAFETY: `raw_root >= 0` is a freshly opened descriptor owned solely here.
    let mut cur_fd = unsafe { OwnedFd::from_raw_fd(raw_root) };

    for comp in parent.components() {
        match comp {
            Component::RootDir | Component::CurDir => {}
            Component::ParentDir | Component::Prefix(_) => {
                return Err(format!(
                    "--out must not contain parent-directory traversal ('..'): {}",
                    abs_out.display()
                ));
            }
            Component::Normal(seg) => {
                let seg_cstr = os_str_to_single_component_cstring(seg, "--out ancestor")?;
                cur_fd = match open_dir_step(&cur_fd, &seg_cstr) {
                    Ok(fd) => fd,
                    Err(e) if e.kind() == ErrorKind::NotFound => {
                        // SAFETY: `cur_fd` is a valid open directory fd and
                        // `seg_cstr` is a single-component NUL-terminated name.
                        if unsafe { libc::mkdirat(cur_fd.as_raw_fd(), seg_cstr.as_ptr(), 0o777) }
                            < 0
                        {
                            let mk_err = std::io::Error::last_os_error();
                            if mk_err.kind() != ErrorKind::AlreadyExists {
                                return Err(format!(
                                    "create parent directory for {}: {mk_err}",
                                    abs_out.display()
                                ));
                            }
                        }
                        open_dir_step(&cur_fd, &seg_cstr).map_err(|re| {
                            map_dir_open_err(re, abs_out, "open parent directory for")
                        })?
                    }
                    Err(e) => return Err(map_dir_open_err(e, abs_out, "open --out ancestor for")),
                };
            }
        }
    }
    Ok(cur_fd)
}

#[cfg(unix)]
fn check_leaf_fd(dir_fd: &OwnedFd, leaf: &CString, abs_out: &Path) -> Result<(), String> {
    // SAFETY: `libc::stat` is a plain C struct for which all-zero is valid.
    let mut st: libc::stat = unsafe { std::mem::zeroed() };
    // SAFETY: `dir_fd` is a valid open directory fd, `leaf` is a
    // valid NUL-terminated name, and `st` is writable `libc::stat` storage.
    let rc = unsafe {
        libc::fstatat(dir_fd.as_raw_fd(), leaf.as_ptr(), &mut st, libc::AT_SYMLINK_NOFOLLOW)
    };
    if rc != 0 {
        let err = std::io::Error::last_os_error();
        if err.kind() == ErrorKind::NotFound {
            return Ok(());
        }
        return Err(format!("stat --out {}: {err}", abs_out.display()));
    }
    let fmt = st.st_mode & libc::S_IFMT;
    if fmt == libc::S_IFLNK {
        return Err(format!("--out must not be a symlink: {}", abs_out.display()));
    }
    if fmt != libc::S_IFREG {
        return Err(format!(
            "--out destination exists and is not a regular file: {}",
            abs_out.display()
        ));
    }
    if st.st_nlink > 1 {
        return Err(format!(
            "--out destination must not be a hardlink (nlink={}): {}",
            st.st_nlink,
            abs_out.display()
        ));
    }
    Ok(())
}

#[cfg(unix)]
fn write_out_report_dirfd_unix(abs_out: &Path, contents: &[u8]) -> Result<(), String> {
    if !abs_out.is_absolute() {
        return Err(format!("--out must resolve to an absolute path: {}", abs_out.display()));
    }
    let parent = abs_out
        .parent()
        .ok_or_else(|| format!("--out path has no parent directory: {}", abs_out.display()))?;
    let leaf_os = abs_out
        .file_name()
        .ok_or_else(|| format!("--out must name a regular file path: {}", abs_out.display()))?;
    let leaf_cstr = os_str_to_single_component_cstring(leaf_os, "--out file name")?;
    let parent_fd = open_out_parent_fd(parent, abs_out)?;

    check_leaf_fd(&parent_fd, &leaf_cstr, abs_out)?;

    let pid = std::process::id();
    let hasher_state = RandomState::new();
    let mut staged: Option<(fs::File, TempEntryGuard<'_>)> = None;
    for attempt in 0u64..64 {
        let nonce = hasher_state.hash_one((pid, attempt));
        let tmp_name = CString::new(format!(".anneal-diff-tmp-{pid}-{nonce:016x}"))
            .expect("hex temp filename has no NUL");
        // SAFETY: `parent_fd` is a valid open directory fd and `tmp_name` is a
        // NUL-terminated single-component filename.
        let fd = unsafe {
            libc::openat(
                parent_fd.as_raw_fd(),
                tmp_name.as_ptr(),
                libc::O_WRONLY | libc::O_CREAT | libc::O_EXCL | libc::O_NOFOLLOW | libc::O_CLOEXEC,
                0o666,
            )
        };
        if fd >= 0 {
            // SAFETY: `fd >= 0` is newly created and owned solely here.
            let file = fs::File::from(unsafe { OwnedFd::from_raw_fd(fd) });
            staged =
                Some((file, TempEntryGuard { parent_fd: &parent_fd, name: tmp_name, armed: true }));
            break;
        }
        let err = std::io::Error::last_os_error();
        if err.kind() == ErrorKind::AlreadyExists || err.kind() == ErrorKind::Interrupted {
            continue;
        }
        return Err(format!("stage fuzz report in {}: {err}", parent.display()));
    }

    let (mut tmp_file, mut tmp_guard) = staged
        .ok_or_else(|| format!("exhausted temporary filename attempts in {}", parent.display()))?;

    tmp_file
        .write_all(contents)
        .and_then(|()| tmp_file.flush())
        .map_err(|e| format!("write staged fuzz report {}: {e}", abs_out.display()))?;
    drop(tmp_file);

    check_leaf_fd(&parent_fd, &leaf_cstr, abs_out)?;

    // Perform a single-component `renameat` strictly inside `parent_fd` so
    // neither source nor destination re-resolves ancestor pathnames.
    let pfd = parent_fd.as_raw_fd();
    // SAFETY: `pfd` is a valid open directory fd, and both `tmp_guard.name`
    // and `leaf_cstr` are NUL-terminated leaf names.
    if unsafe { libc::renameat(pfd, tmp_guard.name.as_ptr(), pfd, leaf_cstr.as_ptr()) } != 0 {
        let err = std::io::Error::last_os_error();
        return Err(format!("persist fuzz report {}: {err}", abs_out.display()));
    }
    tmp_guard.armed = false;
    Ok(())
}

pub(super) fn write_out_report_no_symlinks(abs_out: &Path, contents: &[u8]) -> Result<(), String> {
    #[cfg(unix)]
    {
        write_out_report_dirfd_unix(abs_out, contents)
    }

    #[cfg(not(unix))]
    {
        super::out_path::validate_out_ancestors_no_symlinks(abs_out)?;
        let parent = abs_out
            .parent()
            .ok_or_else(|| format!("--out path has no parent directory: {}", abs_out.display()))?;
        super::out_path::ensure_dir_chain_no_symlinks(parent)?;
        let mut temp = tempfile::NamedTempFile::new_in(parent)
            .map_err(|e| format!("stage fuzz report in {}: {e}", parent.display()))?;
        super::out_path::validate_out_ancestors_no_symlinks(abs_out)?;
        temp.write_all(contents)
            .and_then(|()| temp.flush())
            .map_err(|e| format!("write staged fuzz report {}: {e}", abs_out.display()))?;
        temp.persist(abs_out)
            .map_err(|e| format!("persist fuzz report {}: {e}", abs_out.display()))?;
        Ok(())
    }
}
