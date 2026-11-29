// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Five ELF `DT_RUNPATH` / `DT_RPATH` / `DT_NEEDED` consumer cell binaries
//! and helper shared libraries for [`ElfStoreBuilder`].

use super::*;

impl ElfStoreBuilder<'_> {
    pub(super) fn stage_five_cells(
        &mut self,
        loader_path: &Path,
        zlib_lib: &Path,
    ) -> TestResult<PathBuf> {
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
        Ok(cells_dir)
    }
}
