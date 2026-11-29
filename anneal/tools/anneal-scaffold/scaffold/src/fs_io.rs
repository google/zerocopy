// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Filesystem I/O helpers for reading captures and writing scaffolds.

use std::{fs, io::Read as _, path::Path};

use super::{check_path, Failure, MAX_CAPTURE_BYTES};

pub(super) fn read_capture(path: &Path) -> Result<String, Failure> {
    let bytes = read_regular(path)?
        .ok_or_else(|| Failure::Usage(format!("{} does not exist", path.display())))?;
    String::from_utf8(bytes).map_err(|_| Failure::Usage(format!("{} is not UTF-8", path.display())))
}

/// Linux `O_NOFOLLOW`, whose value differs by architecture: x86-64 uses
/// `include/uapi/asm-generic/fcntl.h`, and AArch64 overrides it in
/// `arch/arm64/include/uapi/asm/fcntl.h`, where `0o400000` is `O_LARGEFILE`.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const O_NOFOLLOW: i32 = 0o400000;
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
const O_NOFOLLOW: i32 = 0o100000;

/// `open(2)` flags that keep the final path component from being a symlink
/// and keep a FIFO swapped in for the file from blocking the open. Linux
/// `O_NONBLOCK` is `0o4000` on both architectures.
#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
const OPEN_FLAGS: i32 = O_NOFOLLOW | 0o4000;

/// Read a regular file of at most `MAX_CAPTURE_BYTES`, or return `None` if
/// nothing exists at `path`. A symlink, directory, or other non-regular file
/// is refused. The path is inspected without following symlinks, and the
/// opened descriptor must denote that same regular file, so swapping the
/// path between the check and the open cannot redirect the read.
pub(super) fn read_regular(path: &Path) -> Result<Option<Vec<u8>>, Failure> {
    check_path(path)?;
    let before = match fs::symlink_metadata(path) {
        Ok(meta) => meta,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(Failure::Usage(format!("cannot inspect {}: {e}", path.display()))),
    };
    if !before.is_file() {
        return Err(Failure::Usage(format!("{} is not a regular file", path.display())));
    }
    let io = |e: std::io::Error| Failure::Usage(format!("cannot read {}: {e}", path.display()));
    let mut options = fs::OpenOptions::new();
    options.read(true);
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
    {
        use std::os::unix::fs::OpenOptionsExt as _;
        options.custom_flags(OPEN_FLAGS);
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt as _;
        options.custom_flags(FILE_FLAG_OPEN_REPARSE_POINT);
    }
    let file = options.open(path).map_err(io)?;
    let opened = file.metadata().map_err(io)?;
    if !opened.is_file() || !same_file(&before, &opened) {
        return Err(Failure::Usage(format!("{} changed while being opened", path.display())));
    }
    if opened.len() > MAX_CAPTURE_BYTES {
        return Err(Failure::Usage(format!(
            "{} is larger than {MAX_CAPTURE_BYTES} bytes",
            path.display()
        )));
    }
    let mut bytes = Vec::new();
    file.take(MAX_CAPTURE_BYTES + 1).read_to_end(&mut bytes).map_err(io)?;
    if bytes.len() as u64 > MAX_CAPTURE_BYTES {
        return Err(Failure::Usage(format!("{} grew while being read", path.display())));
    }
    Ok(Some(bytes))
}

#[cfg(unix)]
fn same_file(a: &fs::Metadata, b: &fs::Metadata) -> bool {
    use std::os::unix::fs::MetadataExt as _;
    a.dev() == b.dev() && a.ino() == b.ino()
}

/// Windows `FILE_ATTRIBUTE_REPARSE_POINT`, set on symlinks and junctions.
#[cfg(windows)]
const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x400;

/// Windows `FILE_FLAG_OPEN_REPARSE_POINT`, which opens a reparse point itself
/// rather than what it points to.
#[cfg(windows)]
const FILE_FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;

/// Stable Rust exposes no file ID on Windows, so compare everything it does
/// expose about the file, and refuse a reparse point outright. Together
/// with opening the path with `FILE_FLAG_OPEN_REPARSE_POINT`, a symlink or
/// junction swapped in for the file is refused rather than followed.
#[cfg(windows)]
fn same_file(a: &fs::Metadata, b: &fs::Metadata) -> bool {
    use std::os::windows::fs::MetadataExt as _;
    a.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT == 0
        && a.file_attributes() == b.file_attributes()
        && a.creation_time() == b.creation_time()
        && a.last_write_time() == b.last_write_time()
        && a.file_size() == b.file_size()
}

/// Elsewhere there is no way to tell whether two paths name one file, so
/// none is ever taken to, and every read is refused.
#[cfg(not(any(unix, windows)))]
fn same_file(_: &fs::Metadata, _: &fs::Metadata) -> bool {
    false
}

/// Whether `out` already names the file `capture` names, through another
/// spelling of the path or a hard link. Writing through another spelling
/// would replace the capture; writing through a hard link would only detach
/// that name from it, but is refused too, as almost certainly a mistake.
pub(super) fn aliases(capture: &Path, out: &Path) -> bool {
    match (fs::metadata(capture), fs::symlink_metadata(out)) {
        #[cfg(unix)]
        (Ok(c), Ok(o)) => same_file(&c, &o),
        #[cfg(not(unix))]
        (Ok(_), Ok(_)) => fs::canonicalize(capture).ok() == fs::canonicalize(out).ok(),
        _ => false,
    }
}

/// Write through a sibling temporary file and rename it into place, so a
/// failed write never leaves a truncated scaffold. An existing output must be
/// a regular file; a symlink is refused rather than followed.
pub(super) fn write_output(path: &Path, contents: &str) -> Result<(), Failure> {
    check_path(path)?;
    match fs::symlink_metadata(path) {
        Ok(meta) if !meta.is_file() => {
            return Err(Failure::Usage(format!("{} is not a regular file", path.display())));
        }
        Ok(_) => {}
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(Failure::Usage(format!("cannot inspect {}: {e}", path.display()))),
    }
    let name = path
        .file_name()
        .ok_or_else(|| Failure::Usage(format!("{} has no file name", path.display())))?;
    let io = |e: std::io::Error| Failure::Usage(format!("cannot write {}: {e}", path.display()));
    // `create_new` refuses any existing entry, including a symlink, so a
    // stale or concurrent temporary file only moves on to the next name.
    let (tmp, mut file) = (0..100)
        .find_map(|n| {
            let mut tmp_name = std::ffi::OsString::from(".");
            tmp_name.push(name);
            tmp_name.push(format!(".tmp-{}-{n}", std::process::id()));
            let tmp = path.with_file_name(tmp_name);
            match fs::OpenOptions::new().write(true).create_new(true).open(&tmp) {
                Ok(file) => Some(Ok((tmp, file))),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => None,
                Err(e) => Some(Err(e)),
            }
        })
        .unwrap_or_else(|| {
            Err(std::io::Error::other("no free temporary file name next to the output"))
        })
        .map_err(io)?;
    // `rename` replaces the directory entry itself, so even an output swapped
    // for a symlink after the check above is replaced, never written through.
    let result = (|| {
        std::io::Write::write_all(&mut file, contents.as_bytes())?;
        file.sync_all()?;
        fs::rename(&tmp, path)
    })();
    if result.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    result.map_err(io)
}

#[cfg(test)]
mod tests {
    use std::{
        path::PathBuf,
        sync::atomic::{AtomicU64, Ordering},
    };

    use super::*;

    struct TempDir(PathBuf);
    impl TempDir {
        fn new() -> Self {
            static NEXT: AtomicU64 = AtomicU64::new(0);
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let p = std::env::temp_dir().join(format!("anneal-fs-{}-{id}", std::process::id()));
            fs::create_dir_all(&p).expect("mkdir");
            Self(p)
        }
        fn join(&self, name: &str) -> PathBuf {
            self.0.join(name)
        }
    }
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn usage_msg<T>(res: Result<T, Failure>) -> String {
        match res {
            Err(Failure::Usage(msg)) => msg,
            _ => panic!("expected Usage error"),
        }
    }

    #[test]
    fn read_capture_and_read_regular_handle_valid_missing_and_invalid_inputs() {
        let dir = TempDir::new();
        let txt = dir.join("cap.json");
        fs::write(&txt, "hello").expect("write capture");
        assert_eq!(read_capture(&txt).ok().as_deref(), Some("hello"));
        assert_eq!(read_regular(&dir.join("missing.json")).ok(), Some(None));
        assert!(usage_msg(read_capture(&dir.join("missing.json"))).contains("does not exist"));

        let raw = dir.join("raw.bin");
        fs::write(&raw, [0xff, 0x00]).expect("write binary");
        assert_eq!(read_regular(&raw).ok(), Some(Some(vec![0xff, 0x00])));
        assert!(usage_msg(read_capture(&raw)).contains("is not UTF-8"));
        assert!(usage_msg(read_regular(&dir.join("../escape"))).contains(".."));
        assert!(usage_msg(read_regular(&dir.0)).contains("is not a regular file"));
        #[cfg(unix)]
        {
            let link = dir.join("cap.link");
            std::os::unix::fs::symlink(&txt, &link).expect("symlink");
            assert!(usage_msg(read_regular(&link)).contains("is not a regular file"));
        }
    }

    #[test]
    fn same_file_and_aliases_distinguish_hard_links_from_distinct_files() {
        let dir = TempDir::new();
        let (a, b, hard) = (dir.join("a.txt"), dir.join("b.txt"), dir.join("hard.txt"));
        fs::write(&a, "a").expect("write a");
        fs::write(&b, "b").expect("write b");
        fs::hard_link(&a, &hard).expect("hard link");
        assert!(aliases(&a, &a) && aliases(&a, &hard));
        assert!(!aliases(&a, &b) && !aliases(&a, &dir.join("absent")));
        let meta = |p: &Path| fs::metadata(p).unwrap();
        assert!(same_file(&meta(&a), &meta(&hard)) && !same_file(&meta(&a), &meta(&b)));
    }

    #[test]
    fn write_output_writes_atomically_and_refuses_symlinks_and_dirs() {
        let dir = TempDir::new();
        let out = dir.join("Out.lean");
        assert!(write_output(&out, "v1").is_ok());
        assert_eq!(fs::read_to_string(&out).expect("read v1"), "v1");
        assert!(write_output(&out, "v2").is_ok());
        assert_eq!(fs::read_to_string(&out).expect("read v2"), "v2");
        let entries: Vec<_> =
            fs::read_dir(&dir.0).expect("read dir").map(|e| e.unwrap().file_name()).collect();
        assert_eq!(entries, ["Out.lean"]);
        assert!(usage_msg(write_output(&dir.join("../Out.lean"), "x")).contains(".."));
        assert!(usage_msg(write_output(&dir.0, "x")).contains("is not a regular file"));
        assert!(usage_msg(write_output(&dir.join("nope/Out.lean"), "x")).contains("cannot write"));
        #[cfg(unix)]
        {
            let link = dir.join("link.lean");
            std::os::unix::fs::symlink(&out, &link).expect("symlink");
            assert!(usage_msg(write_output(&link, "x")).contains("is not a regular file"));
            assert_eq!(fs::read_to_string(&out).expect("target intact"), "v2");
        }
    }
}
