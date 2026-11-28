// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The five-cell split-store ELF layout built by [`ElfStoreBuilder`].

use std::fs;
use std::path::{Path, PathBuf};

use crate::TestResult;
use crate::workspace::{Building, WorkspaceBuilder};
use super::{Elf64Spec, build_elf64_image};

/// Identifier for each of the five ELF `DT_RUNPATH` / `DT_RPATH` / `DT_NEEDED`
/// test cells materialized by [`ElfStoreBuilder`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ElfStoreCell {
    Cell1NonTransitiveRunpathFailure,
    Cell2AncestorRpathSuppressedByRunpath,
    Cell3AncestorRpathFallback,
    Cell4PreloadedDtNeeded,
    Cell5OriginRelativeAndDedupSymlink,
}

/// Paths produced by [`ElfStoreBuilder::build_five_cell_layout`].
#[derive(Clone, Debug)]
pub struct FiveCellElfLayout {
    pub glibc_dir: PathBuf,
    pub loader_path: PathBuf,
    pub gcc_lib_dir: PathBuf,
    pub zlib_dir: PathBuf,
    pub sysroot_dir: PathBuf,
    pub cell_consumers: [(ElfStoreCell, PathBuf); 5],
}

/// Materializes Nix/CAS split-output ELF stores under `<root>/store/` backed
/// by `ReadOnlyTreeGuard` (`0o555` dirs / read-only files).
pub struct ElfStoreBuilder<'w> {
    ws: &'w mut WorkspaceBuilder<Building>,
    freeze_read_only: bool,
}

impl<'w> ElfStoreBuilder<'w> {
    /// Create a split-store builder targeting `ws`. When `freeze_read_only` is
    /// `true`, created store packages are frozen with `0o555` directories and
    /// `0o444`/`0o555` files under `ReadOnlyTreeGuard`.
    pub fn new(ws: &'w mut WorkspaceBuilder<Building>, freeze_read_only: bool) -> Self {
        Self {
            ws,
            freeze_read_only,
        }
    }

    /// Build the five-cell split C/toolchain runtime layout in `<root>/store/`:
    /// - `0001-glibc/lib/ld-linux-x86-64.so.2`
    /// - `0002-gcc-lib/lib/libgcc_s.so.1` symlinked to
    ///   `../../0003-gcc-libgcc/lib/libgcc_s.so.1`
    /// - `0003-gcc-libgcc/lib/libgcc_s.so.1`
    /// - `0004-zlib/lib/libz.so.1`
    /// - `0005-rust-sysroot/` (`bin/rustc`, `lib/librustc_driver-test.so`,
    ///   `lib/libLLVM-21.so`, `lib/rustlib/x86_64-unknown-linux-gnu/lib/...`)
    /// - `0006-elf-cells/...` holding Cell 1-5 executables and DSOs.
    pub fn build_five_cell_layout(&mut self) -> TestResult<FiveCellElfLayout> {
        let store_dir = self.ws.store_dir().to_path_buf();
        let glibc_dir = self
            .ws
            .add_store_package("0001-glibc", self.freeze_read_only, |pkg| {
                let lib = pkg.join("lib");
                fs::create_dir_all(&lib).map_err(|e| e.to_string())?;
                write_exec(
                    &lib.join("ld-linux-x86-64.so.2"),
                    &build_elf64_image(&Elf64Spec {
                        is_shared_object: true,
                        ..Default::default()
                    }),
                )
            })?;
        let loader_path = glibc_dir.join("lib/ld-linux-x86-64.so.2");

        let _gcc_real = self
            .ws
            .add_store_package("0003-gcc-libgcc", self.freeze_read_only, |pkg| {
                let lib = pkg.join("lib");
                fs::create_dir_all(&lib).map_err(|e| e.to_string())?;
                write_exec(
                    &lib.join("libgcc_s.so.1"),
                    &build_elf64_image(&Elf64Spec {
                        is_shared_object: true,
                        ..Default::default()
                    }),
                )
            })?;

        let gcc_lib_dir = self
            .ws
            .add_store_package("0002-gcc-lib", self.freeze_read_only, |pkg| {
                let lib = pkg.join("lib");
                fs::create_dir_all(&lib).map_err(|e| e.to_string())?;
                #[cfg(unix)]
                std::os::unix::fs::symlink(
                    "../../0003-gcc-libgcc/lib/libgcc_s.so.1",
                    lib.join("libgcc_s.so.1"),
                )
                .map_err(|e| e.to_string())?;
                Ok(())
            })?;

        let zlib_dir = self
            .ws
            .add_store_package("0004-zlib", self.freeze_read_only, |pkg| {
                let lib = pkg.join("lib");
                fs::create_dir_all(&lib).map_err(|e| e.to_string())?;
                write_exec(
                    &lib.join("libz.so.1"),
                    &build_elf64_image(&Elf64Spec {
                        is_shared_object: true,
                        ..Default::default()
                    }),
                )
            })?;

        let zlib_lib = store_dir.join("0004-zlib/lib");
        let sysroot_dir = self
            .ws
            .add_store_package("0005-rust-sysroot", self.freeze_read_only, |pkg| {
                let bin = pkg.join("bin");
                let lib = pkg.join("lib");
                let rustlib = lib.join("rustlib/x86_64-unknown-linux-gnu/lib");
                fs::create_dir_all(&bin).map_err(|e| e.to_string())?;
                fs::create_dir_all(&rustlib).map_err(|e| e.to_string())?;
                write_exec(
                    &bin.join("rustc"),
                    &build_elf64_image(&Elf64Spec {
                        pt_interp: Some(loader_path.to_string_lossy().into_owned()),
                        dt_needed: vec!["librustc_driver-test.so".into()],
                        dt_runpath: Some("$ORIGIN/../lib".into()),
                        ..Default::default()
                    }),
                )?;
                write_exec(
                    &lib.join("librustc_driver-test.so"),
                    &build_elf64_image(&Elf64Spec {
                        is_shared_object: true,
                        dt_needed: vec!["libLLVM-21.so".into(), "libgcc_s.so.1".into()],
                        dt_runpath: Some(format!(
                            "$ORIGIN:{}",
                            gcc_lib_dir.join("lib").display()
                        )),
                        ..Default::default()
                    }),
                )?;
                write_exec(
                    &lib.join("libLLVM-21.so"),
                    &build_elf64_image(&Elf64Spec {
                        is_shared_object: true,
                        dt_needed: vec!["libz.so.1".into()],
                        dt_runpath: Some(zlib_lib.to_string_lossy().into_owned()),
                        ..Default::default()
                    }),
                )?;
                #[cfg(unix)]
                std::os::unix::fs::symlink(
                    "../../../libLLVM-21.so",
                    rustlib.join("libLLVM-21.so"),
                )
                .map_err(|e| e.to_string())?;
                Ok(())
            })?;

        let cells_dir = self
            .ws
            .add_store_package("0006-elf-cells", self.freeze_read_only, |pkg| {
                let bin = pkg.join("bin");
                let mid = pkg.join("mid");
                let omni_lib = pkg.join("lib");
                fs::create_dir_all(&bin).map_err(|e| e.to_string())?;
                fs::create_dir_all(&mid).map_err(|e| e.to_string())?;
                fs::create_dir_all(&omni_lib).map_err(|e| e.to_string())?;

                // Shared local `libz.so.1` inside omnibus `lib/` for Cell 5.
                write_exec(
                    &omni_lib.join("libz.so.1"),
                    &build_elf64_image(&Elf64Spec {
                        is_shared_object: true,
                        ..Default::default()
                    }),
                )?;

                // Cell 1: Consumer has `DT_RUNPATH = mid:zlib_lib` and
                // `DT_NEEDED libmid_runpath.so`, while `libmid_runpath.so`
                // needs `libz.so.1` with empty `DT_RUNPATH`. Under ELF
                // `DT_RUNPATH` non-transitivity, `libz.so.1` is NOT found via
                // the consumer's `DT_RUNPATH`.
                write_exec(
                    &mid.join("libmid_runpath.so"),
                    &build_elf64_image(&Elf64Spec {
                        is_shared_object: true,
                        dt_needed: vec!["libz.so.1".into()],
                        ..Default::default()
                    }),
                )?;
                write_exec(
                    &bin.join("cell1-consumer"),
                    &build_elf64_image(&Elf64Spec {
                        pt_interp: Some(loader_path.to_string_lossy().into_owned()),
                        dt_needed: vec!["libmid_runpath.so".into()],
                        dt_runpath: Some(format!("{}:{}", mid.display(), zlib_lib.display())),
                        ..Default::default()
                    }),
                )?;

                // Cell 2: Consumer sets legacy `DT_RPATH = mid:zlib_lib`, while
                // `libmid_with_runpath.so` sets `DT_RUNPATH = mid` and needs
                // `libz.so.1`: non-empty `DT_RUNPATH` suppresses ancestor
                // `DT_RPATH` (`glibc` `elf/dl-load.c`).
                write_exec(
                    &mid.join("libmid_with_runpath.so"),
                    &build_elf64_image(&Elf64Spec {
                        is_shared_object: true,
                        dt_needed: vec!["libz.so.1".into()],
                        dt_runpath: Some(mid.to_string_lossy().into_owned()),
                        ..Default::default()
                    }),
                )?;
                write_exec(
                    &bin.join("cell2-consumer"),
                    &build_elf64_image(&Elf64Spec {
                        pt_interp: Some(loader_path.to_string_lossy().into_owned()),
                        dt_needed: vec!["libmid_with_runpath.so".into()],
                        dt_rpath: Some(format!("{}:{}", mid.display(), zlib_lib.display())),
                        ..Default::default()
                    }),
                )?;

                // Cell 3: Consumer sets `DT_RPATH = mid:zlib_lib` and leaf has
                // NO `DT_RUNPATH`: ancestor `DT_RPATH` resolves `libz.so.1`.
                write_exec(
                    &bin.join("cell3-consumer"),
                    &build_elf64_image(&Elf64Spec {
                        pt_interp: Some(loader_path.to_string_lossy().into_owned()),
                        dt_needed: vec!["libmid_runpath.so".into()],
                        dt_rpath: Some(format!("{}:{}", mid.display(), zlib_lib.display())),
                        ..Default::default()
                    }),
                )?;

                // Cell 4: Consumer preloads `DT_NEEDED libz.so.1` alongside
                // `libmid_runpath.so` (`patchelf --add-needed libz.so.1`) so
                // leaf `libmid_runpath.so` reuses already-loaded `libz.so.1`.
                write_exec(
                    &bin.join("cell4-consumer"),
                    &build_elf64_image(&Elf64Spec {
                        pt_interp: Some(loader_path.to_string_lossy().into_owned()),
                        dt_needed: vec!["libz.so.1".into(), "libmid_runpath.so".into()],
                        dt_runpath: Some(format!("{}:{}", mid.display(), zlib_lib.display())),
                        ..Default::default()
                    }),
                )?;

                // Cell 5: Co-located omnibus `$ORIGIN/../lib` `DT_RUNPATH`
                // directly resolves `libz.so.1`.
                write_exec(
                    &bin.join("cell5-consumer"),
                    &build_elf64_image(&Elf64Spec {
                        pt_interp: Some(loader_path.to_string_lossy().into_owned()),
                        dt_needed: vec!["libz.so.1".into()],
                        dt_runpath: Some("$ORIGIN/../lib".into()),
                        ..Default::default()
                    }),
                )?;
                Ok(())
            })?;

        Ok(FiveCellElfLayout {
            glibc_dir,
            loader_path,
            gcc_lib_dir,
            zlib_dir,
            sysroot_dir,
            cell_consumers: [
                (
                    ElfStoreCell::Cell1NonTransitiveRunpathFailure,
                    cells_dir.join("bin/cell1-consumer"),
                ),
                (
                    ElfStoreCell::Cell2AncestorRpathSuppressedByRunpath,
                    cells_dir.join("bin/cell2-consumer"),
                ),
                (
                    ElfStoreCell::Cell3AncestorRpathFallback,
                    cells_dir.join("bin/cell3-consumer"),
                ),
                (
                    ElfStoreCell::Cell4PreloadedDtNeeded,
                    cells_dir.join("bin/cell4-consumer"),
                ),
                (
                    ElfStoreCell::Cell5OriginRelativeAndDedupSymlink,
                    cells_dir.join("bin/cell5-consumer"),
                ),
            ],
        })
    }
}

pub(super) fn write_exec(path: &Path, bytes: &[u8]) -> TestResult {
    fs::write(path, bytes).map_err(|e| format!("write {}: {e}", path.display()))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(path, fs::Permissions::from_mode(0o755))
            .map_err(|e| format!("chmod {}: {e}", path.display()))?;
    }
    Ok(())
}
