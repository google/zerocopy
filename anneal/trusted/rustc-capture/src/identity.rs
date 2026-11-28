// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pre-capture compiler identity verification and Linux driver residency.
//!
//! All checks in this module use 100% safe Rust without FFI or extra crates.
//!
//! The submodules share this module's namespace: each one imports
//! `super::*`, and this module glob-imports every submodule, so names
//! resolve as they did when this was a single file under every `cfg`.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::Command;

use sha2::{Digest, Sha256};

use crate::ir::{DriverIdentity, DriverLinkage};
use crate::{Failure, ir};

#[cfg(any(target_os = "linux", test))]
mod closure;
#[cfg(any(target_os = "linux", test))]
mod elf;
mod hash;
#[cfg(any(target_os = "linux", test))]
mod maps;
#[cfg(any(target_os = "linux", test))]
mod pages;
#[cfg(any(target_os = "linux", test))]
mod process;
#[cfg(any(target_os = "linux", test))]
mod residency;
#[cfg(test)]
mod tests;
mod toolchain;

#[cfg(any(target_os = "linux", test))]
use self::closure::*;
#[cfg(any(target_os = "linux", test))]
use self::elf::*;
pub(crate) use self::hash::{
    dir_dev_ino, normalize_logical_sysroot, regular_file_dev_ino, sha256_bytes,
};
#[cfg(any(target_os = "linux", test))]
use self::maps::*;
#[cfg(any(target_os = "linux", test))]
use self::pages::*;
#[cfg(any(target_os = "linux", test))]
use self::process::*;
#[cfg(any(target_os = "linux", test))]
use self::residency::*;
use self::{hash::*, toolchain::*};

/// Device and inode identity `(st_dev, st_ino)` for a regular file or
/// directory.
#[cfg(unix)]
pub(crate) type DevIno = (u64, u64);

/// Authenticated compiler identity and pinned sysroot directory inode returned
/// by [`verify_compiler`] for downstream TOCTOU checks and manifest emission.
pub(crate) struct VerifiedCompiler {
    #[cfg(unix)]
    pub(crate) sysroot_id: DevIno,
    pub(crate) rustc_sha256: String,
    pub(crate) driver: DriverIdentity,
}

#[cfg(target_os = "linux")]
fn verify_driver_residency(sysroot: &Path, host: &str) -> Result<DriverIdentity, Failure> {
    let self_addr = verify_driver_residency as *const () as usize;
    let driver_addr = rustc_driver::run_compiler as *const () as usize;
    let maps_bytes = fs::read("/proc/self/maps").map_err(Failure::io)?;
    let self_exe = Path::new("/proc/self/exe");
    let pt_interp_dirs = resolve_runtime_pt_interp_dirs(&maps_bytes, self_addr, self_exe);
    verify_maps_residency(
        &maps_bytes,
        sysroot,
        host,
        self_addr,
        driver_addr,
        self_exe,
        &pt_interp_dirs,
    )
}

#[cfg(not(target_os = "linux"))]
fn verify_driver_residency(_sysroot: &Path, _host: &str) -> Result<DriverIdentity, Failure> {
    Err(Failure::unsupported(
        "typed MIR capture requires Linux to authenticate the loaded rustc driver",
    ))
}

/// Verify ambient loader hygiene, sysroot layout, pinned linked driver
/// version, sanitized `<sysroot>/bin/rustc --version --verbose` agreement with
/// the pinned commit, pre/post `<sysroot>/bin/rustc` TOCTOU identity, and
/// Linux closed-world driver residency before entering `rustc`'s fatal-error
/// handler.
///
/// Returns the pinned sysroot directory `(st_dev, st_ino)` together with the
/// authenticated `rustc` and driver/DSO SHA-256 digests so downstream capture
/// checks can detect symlink retargeting and emit the digests in the manifest.
pub(crate) fn verify_compiler(sysroot: &Path, target: &str) -> Result<VerifiedCompiler, Failure> {
    reject_ambient_loader_env()?;
    #[cfg(unix)]
    let sysroot_id = dir_dev_ino(sysroot).map_err(|error| {
        Failure::tool(format!(
            "invalid Rust sysroot layout at {}: {error}",
            sysroot.display()
        ))
    })?;
    if !sysroot.is_dir()
        || !sysroot.join("lib").is_dir()
        || !sysroot.join("lib/rustlib").is_dir()
        || !sysroot
            .join("lib/rustlib")
            .join(target)
            .join("lib")
            .is_dir()
    {
        return Err(Failure::tool(format!(
            "invalid Rust sysroot layout at {}",
            sysroot.display()
        )));
    }
    let rustc_bin = sysroot.join("bin/rustc");
    let (rustc_sha256, rustc_id_before) = open_regular_and_hash(&rustc_bin).map_err(|error| {
        Failure::tool(format!(
            "invalid sysroot rustc binary at {}: {error}",
            rustc_bin.display()
        ))
    })?;

    // `rustc_version_str` reports the "version string for `rustc` itself".
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_interface/src/util.rs#L688-L691
    let linked_version = rustc_interface::util::rustc_version_str()
        .ok_or_else(|| Failure::tool("capture was linked against an unknown rustc revision"))?;
    if linked_version != ir::COMPILER_VERSION {
        return Err(Failure::tool(
            "capture was linked against an unexpected rustc revision",
        ));
    }

    let output = Command::new(&rustc_bin)
        .env_clear()
        .args(["--version", "--verbose"])
        .output()
        .map_err(Failure::io)?;
    if !output.status.success() {
        return Err(Failure::tool(format!(
            "sysroot rustc --version --verbose failed with status {}",
            output.status
        )));
    }
    let (rustc_sha256_after, rustc_id_after) =
        open_regular_and_hash(&rustc_bin).map_err(|error| {
            Failure::tool(format!(
                "cannot re-verify sysroot rustc binary at {}: {error}",
                rustc_bin.display()
            ))
        })?;
    if rustc_sha256 != rustc_sha256_after || rustc_id_before != rustc_id_after {
        return Err(Failure::tool(
            "sysroot rustc binary changed during compiler identity verification",
        ));
    }

    let text =
        String::from_utf8(output.stdout).map_err(|error| Failure::tool(error.to_string()))?;
    let verbose = parse_rustc_version_verbose(&text)?;
    if verbose.version != linked_version {
        return Err(Failure::tool(format!(
            "sysroot rustc version ({}) does not match linked rustc driver ({linked_version})",
            verbose.version
        )));
    }
    if verbose.commit != ir::COMPILER_COMMIT {
        return Err(Failure::tool(
            "sysroot rustc does not match the pinned full compiler commit",
        ));
    }
    if !is_valid_host_triple(&verbose.host) {
        return Err(Failure::tool(format!(
            "sysroot rustc reported invalid host triple: {:?}",
            verbose.host
        )));
    }
    let linked_host = rustc_session::config::host_tuple();
    if verbose.host != linked_host {
        return Err(Failure::tool(format!(
            "sysroot rustc host ({}) does not match linked rustc host ({linked_host})",
            verbose.host
        )));
    }

    let driver = verify_driver_residency(sysroot, &verbose.host)?;
    #[cfg(unix)]
    {
        let sysroot_id_after = dir_dev_ino(sysroot).map_err(Failure::io)?;
        if sysroot_id_after != sysroot_id {
            return Err(Failure::tool(
                "sysroot directory changed during compiler identity verification",
            ));
        }
    }
    Ok(VerifiedCompiler {
        #[cfg(unix)]
        sysroot_id,
        rustc_sha256,
        driver,
    })
}
