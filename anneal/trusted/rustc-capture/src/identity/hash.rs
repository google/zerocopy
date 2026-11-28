// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! SHA-256 hashing, `(st_dev, st_ino)` identities, and logical sysroot
//! normalization.

use super::*;

/// Format a SHA-256 digest as lowercase hex using a byte loop compatible with
/// both `sha2` 0.10 and 0.11.
pub(super) fn digest_to_hex(bytes: &[u8]) -> String {
    let mut hex = String::with_capacity(bytes.len() * 2);
    for &byte in bytes {
        let _ = write!(hex, "{byte:02x}");
    }
    hex
}

pub(crate) fn sha256_bytes(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    digest_to_hex(digest.as_ref())
}

pub(super) fn sha256_reader<R: io::Read>(mut reader: R) -> io::Result<String> {
    let mut hasher = Sha256::new();
    let mut buffer = [0u8; 64 * 1024];
    loop {
        let read = reader.read(&mut buffer)?;
        if read == 0 {
            break;
        }
        hasher.update(&buffer[..read]);
    }
    let digest = hasher.finalize();
    Ok(digest_to_hex(digest.as_ref()))
}

#[cfg(unix)]
pub(crate) fn regular_file_dev_ino(path: &Path) -> io::Result<DevIno> {
    use std::os::unix::fs::MetadataExt;

    let meta = fs::metadata(path)?;
    if !meta.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "path is not a regular file",
        ));
    }
    Ok((meta.dev(), meta.ino()))
}

#[cfg(unix)]
pub(crate) fn dir_dev_ino(path: &Path) -> io::Result<DevIno> {
    use std::os::unix::fs::MetadataExt;

    let meta = fs::metadata(path)?;
    if !meta.is_dir() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "path is not a directory",
        ));
    }
    Ok((meta.dev(), meta.ino()))
}

/// Normalize a sysroot path lexically to an absolute logical path without
/// dereferencing symlinks, preserving virtual symlink-forest topologies such
/// as `<sysroot>/bin/rustc` beside `<sysroot>/lib/rustlib`, while still
/// verifying that the resolved target exists and is a directory.
pub(crate) fn normalize_logical_sysroot(raw: &Path) -> Result<PathBuf, Failure> {
    let absolute = std::path::absolute(raw).map_err(Failure::io)?;
    let logical = absolute
        .normalize_lexically()
        .map_err(|_| Failure::tool(format!("cannot normalize sysroot path: {}", raw.display())))?;
    let meta = fs::metadata(&logical).map_err(Failure::io)?;
    if !meta.is_dir() {
        return Err(Failure::tool(format!(
            "sysroot path is not a directory: {}",
            logical.display()
        )));
    }
    Ok(logical)
}

/// Open a regular file once, verify regular-file metadata on the open handle,
/// and return its SHA-256 digest together with `(st_dev, st_ino)` on Unix.
#[cfg(unix)]
pub(super) fn open_regular_and_hash(path: &Path) -> io::Result<(String, DevIno)> {
    use std::os::unix::fs::MetadataExt;

    let mut file = fs::File::open(path)?;
    let meta = file.metadata()?;
    if !meta.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "path is not a regular file",
        ));
    }
    let dev_ino = (meta.dev(), meta.ino());
    let digest = sha256_reader(&mut file)?;
    Ok((digest, dev_ino))
}

#[cfg(not(unix))]
pub(super) fn open_regular_and_hash(path: &Path) -> io::Result<(String, ())> {
    let mut file = fs::File::open(path)?;
    let meta = file.metadata()?;
    if !meta.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "path is not a regular file",
        ));
    }
    let digest = sha256_reader(&mut file)?;
    Ok((digest, ()))
}
