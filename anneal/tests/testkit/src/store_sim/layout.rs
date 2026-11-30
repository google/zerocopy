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

#[path = "layout/cells.rs"]
mod cells;
#[path = "layout/runtime.rs"]
mod runtime;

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
        let runtime::RuntimeDirs {
            glibc_dir,
            loader_path,
            gcc_lib_dir,
            zlib_dir,
            zlib_lib,
            sysroot_dir,
        } = self.stage_runtime_and_sysroot()?;
        let cells_dir = self.stage_five_cells(&loader_path, &zlib_lib)?;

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
    crate::toolchain::write_executable_file(path, bytes)
}

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use super::*;

    fn assert_layout_for_freeze(freeze_read_only: bool) {
        let mut ws = WorkspaceBuilder::new("anneal-layout-", Duration::from_secs(5)).unwrap();
        let root = ws.root_dir().to_path_buf();
        let store = ws.store_dir().to_path_buf();

        let layout =
            ElfStoreBuilder::new(&mut ws, freeze_read_only).build_five_cell_layout().unwrap();

        let cells_dir = store.join("0006-elf-cells");
        assert_eq!(layout.glibc_dir, store.join("0001-glibc"));
        assert_eq!(layout.loader_path, layout.glibc_dir.join("lib/ld-linux-x86-64.so.2"));
        assert_eq!(layout.gcc_lib_dir, store.join("0002-gcc-lib"));
        assert_eq!(layout.zlib_dir, store.join("0004-zlib"));
        assert_eq!(layout.sysroot_dir, store.join("0005-rust-sysroot"));
        assert_eq!(
            layout.cell_consumers,
            [
                (
                    ElfStoreCell::Cell1NonTransitiveRunpathFailure,
                    cells_dir.join("bin/cell1-consumer"),
                ),
                (
                    ElfStoreCell::Cell2AncestorRpathSuppressedByRunpath,
                    cells_dir.join("bin/cell2-consumer"),
                ),
                (ElfStoreCell::Cell3AncestorRpathFallback, cells_dir.join("bin/cell3-consumer")),
                (ElfStoreCell::Cell4PreloadedDtNeeded, cells_dir.join("bin/cell4-consumer")),
                (
                    ElfStoreCell::Cell5OriginRelativeAndDedupSymlink,
                    cells_dir.join("bin/cell5-consumer"),
                ),
            ]
        );

        let gcc_real_dir = store.join("0003-gcc-libgcc");
        for dir in [
            &layout.glibc_dir,
            &layout.gcc_lib_dir,
            &gcc_real_dir,
            &layout.zlib_dir,
            &layout.sysroot_dir,
            &cells_dir,
        ] {
            assert!(dir.is_dir(), "missing dir {}", dir.display());
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                let mode = fs::metadata(dir).unwrap().permissions().mode() & 0o777;
                if freeze_read_only {
                    assert_eq!(mode, 0o555, "expected frozen dir {}", dir.display());
                } else {
                    assert_ne!(mode & 0o200, 0, "expected writable dir {}", dir.display());
                }
            }
        }

        let execs = [
            layout.loader_path.clone(),
            gcc_real_dir.join("lib/libgcc_s.so.1"),
            layout.zlib_dir.join("lib/libz.so.1"),
            layout.sysroot_dir.join("bin/rustc"),
            layout.sysroot_dir.join("lib/librustc_driver-test.so"),
            layout.sysroot_dir.join("lib/libLLVM-21.so"),
            cells_dir.join("lib/libz.so.1"),
            cells_dir.join("mid/libmid_runpath.so"),
            cells_dir.join("mid/libmid_with_runpath.so"),
        ];
        #[cfg(unix)]
        let expected_mode = if freeze_read_only { 0o555 } else { 0o755 };
        for file in execs.iter().chain(layout.cell_consumers.iter().map(|(_, p)| p)) {
            assert!(file.is_file(), "missing exec {}", file.display());
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                let mode = fs::metadata(file).unwrap().permissions().mode() & 0o777;
                assert_eq!(mode, expected_mode, "bad mode on {}", file.display());
            }
        }

        assert!(ElfStoreBuilder::new(&mut ws, freeze_read_only).build_five_cell_layout().is_err());

        ws.stage().unwrap().finish_with_options(Ok(()), false, None).unwrap();
        assert!(!root.exists());
    }

    #[test]
    fn new_and_build_five_cell_layout_populate_paths_and_respect_freeze_flag() {
        assert_layout_for_freeze(false);
        assert_layout_for_freeze(true);
    }

    #[test]
    fn write_exec_writes_executable_payload_and_rejects_missing_parent() {
        let dir = tempfile::tempdir().unwrap();
        let exe = dir.path().join("bin-probe");
        let payload = b"\x7fELF\x00layout-probe";

        write_exec(&exe, payload).unwrap();
        assert_eq!(fs::read(&exe).unwrap(), payload);
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = fs::metadata(&exe).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode, 0o755);
        }

        assert!(write_exec(&dir.path().join("missing/bin-probe"), payload).is_err());
    }
}
