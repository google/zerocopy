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

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use super::*;
    use crate::{store_sim::inspect_elf64, workspace::WorkspaceBuilder};

    fn check_elf(
        path: &Path,
        shared: bool,
        interp: Option<&str>,
        needed: &[&str],
        runpath: Option<&str>,
        rpath: Option<&str>,
    ) {
        let raw = fs::read(path).unwrap();
        let e_type = u16::from_le_bytes([raw[16], raw[17]]);
        assert_eq!(e_type, if shared { 3 } else { 2 }, "{}", path.display());
        let info = inspect_elf64(path).unwrap();
        assert!(info.is_executable_or_dyn, "{}", path.display());
        assert_eq!(info.pt_interp.as_deref(), interp, "{}", path.display());
        let exp_needed: Vec<String> = needed.iter().map(|s| (*s).to_owned()).collect();
        assert_eq!(info.dt_needed, exp_needed, "{}", path.display());
        assert_eq!(info.dt_runpath.as_deref(), runpath, "{}", path.display());
        assert_eq!(info.dt_rpath.as_deref(), rpath, "{}", path.display());
    }

    #[test]
    fn stage_five_cells_writes_expected_elf_headers_and_dynamic_tags() {
        let mut ws = WorkspaceBuilder::new("anneal-cells-", Duration::from_secs(5)).unwrap();
        let cells = ElfStoreBuilder::new(&mut ws, true)
            .stage_five_cells(Path::new("/store/ld-linux.so.2"), Path::new("/store/zlib/lib"))
            .unwrap();
        assert!(cells.ends_with("0006-elf-cells"));

        let mid = cells.join("mid");
        let mid_s = mid.to_str().unwrap();
        let pair = format!("{mid_s}:/store/zlib/lib");

        check_elf(&cells.join("lib/libz.so.1"), true, None, &[], None, None);
        check_elf(&cells.join("mid/libmid_runpath.so"), true, None, &["libz.so.1"], None, None);
        check_elf(
            &cells.join("mid/libmid_with_runpath.so"),
            true,
            None,
            &["libz.so.1"],
            Some(mid_s),
            None,
        );

        let loader = Some("/store/ld-linux.so.2");
        let cases = [
            ("bin/cell1-consumer", &["libmid_runpath.so"][..], Some(pair.as_str()), None),
            ("bin/cell2-consumer", &["libmid_with_runpath.so"][..], None, Some(pair.as_str())),
            ("bin/cell3-consumer", &["libmid_runpath.so"][..], None, Some(pair.as_str())),
            (
                "bin/cell4-consumer",
                &["libz.so.1", "libmid_runpath.so"][..],
                Some(pair.as_str()),
                None,
            ),
            ("bin/cell5-consumer", &["libz.so.1"][..], Some("$ORIGIN/../lib"), None),
        ];
        for (rel, needed, runpath, rpath) in cases {
            check_elf(&cells.join(rel), false, loader, needed, runpath, rpath);
        }
    }
}
