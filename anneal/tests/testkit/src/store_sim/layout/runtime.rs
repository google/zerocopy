// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Runtime DSO (`glibc`, `libgcc_s`, `zlib`) and synthetic Rust sysroot
//! store packages for [`ElfStoreBuilder`].

use super::*;

pub(super) struct RuntimeDirs {
    pub(super) glibc_dir: PathBuf,
    pub(super) loader_path: PathBuf,
    pub(super) gcc_lib_dir: PathBuf,
    pub(super) zlib_dir: PathBuf,
    pub(super) zlib_lib: PathBuf,
    pub(super) sysroot_dir: PathBuf,
}

impl ElfStoreBuilder<'_> {
    pub(super) fn stage_runtime_and_sysroot(&mut self) -> TestResult<RuntimeDirs> {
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
        Ok(RuntimeDirs { glibc_dir, loader_path, gcc_lib_dir, zlib_dir, zlib_lib, sysroot_dir })
    }
}

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use super::*;
    use crate::store_sim::{Elf64Info, inspect_elf64, resolve_elf64_dependency_closure};

    fn assert_dso(path: &Path, needed: &[&str], runpath: Option<String>) {
        let info = inspect_elf64(path).unwrap();
        assert_eq!(
            info,
            Elf64Info {
                is_executable_or_dyn: true,
                pt_interp: None,
                dt_needed: needed.iter().map(|s| (*s).to_owned()).collect(),
                dt_runpath: runpath,
                dt_rpath: None,
            },
            "unexpected ELF metadata on {}",
            path.display(),
        );
        assert_eq!(fs::read(path).unwrap()[16], 3, "expected ET_DYN on {}", path.display());
    }

    fn verify_runtime(freeze_read_only: bool) {
        let mut ws = WorkspaceBuilder::new("anneal-runtime-", Duration::from_secs(5)).unwrap();
        let root = ws.root_dir().to_path_buf();
        let store = ws.store_dir().to_path_buf();

        let dirs = ElfStoreBuilder::new(&mut ws, freeze_read_only).stage_runtime_and_sysroot().unwrap();
        assert_eq!(dirs.glibc_dir, store.join("0001-glibc"));
        assert_eq!(dirs.loader_path, dirs.glibc_dir.join("lib/ld-linux-x86-64.so.2"));
        assert_eq!(dirs.gcc_lib_dir, store.join("0002-gcc-lib"));
        assert_eq!(dirs.zlib_dir, store.join("0004-zlib"));
        assert_eq!(dirs.zlib_lib, store.join("0004-zlib/lib"));
        assert_eq!(dirs.sysroot_dir, store.join("0005-rust-sysroot"));

        assert_dso(&dirs.loader_path, &[], None);
        assert_dso(&store.join("0003-gcc-libgcc/lib/libgcc_s.so.1"), &[], None);
        assert_dso(&dirs.zlib_dir.join("lib/libz.so.1"), &[], None);

        let driver = dirs.sysroot_dir.join("lib/librustc_driver-test.so");
        let driver_runpath = format!("$ORIGIN:{}", dirs.gcc_lib_dir.join("lib").display());
        assert_dso(&driver, &["libLLVM-21.so", "libgcc_s.so.1"], Some(driver_runpath));

        let llvm = dirs.sysroot_dir.join("lib/libLLVM-21.so");
        assert_dso(&llvm, &["libz.so.1"], Some(dirs.zlib_lib.to_string_lossy().into_owned()));

        let rustc = dirs.sysroot_dir.join("bin/rustc");
        let rustc_info = inspect_elf64(&rustc).unwrap();
        assert_eq!(
            rustc_info,
            Elf64Info {
                is_executable_or_dyn: true,
                pt_interp: Some(dirs.loader_path.to_string_lossy().into_owned()),
                dt_needed: vec!["librustc_driver-test.so".into()],
                dt_runpath: Some("$ORIGIN/../lib".into()),
                dt_rpath: None,
            }
        );
        assert_eq!(fs::read(&rustc).unwrap()[16], 2, "expected ET_EXEC on rustc");

        let closure = resolve_elf64_dependency_closure(&rustc).unwrap();
        for lib in ["librustc_driver-test.so", "libLLVM-21.so", "libgcc_s.so.1", "libz.so.1"] {
            assert!(closure.iter().any(|p| p.ends_with(lib)), "missing {lib} in rustc closure");
        }

        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;

            let gcc_link = dirs.gcc_lib_dir.join("lib/libgcc_s.so.1");
            assert!(gcc_link.symlink_metadata().unwrap().file_type().is_symlink());
            assert_eq!(
                fs::read_link(&gcc_link).unwrap(),
                PathBuf::from("../../0003-gcc-libgcc/lib/libgcc_s.so.1"),
            );
            assert!(gcc_link.is_file());

            let rustlib_llvm =
                dirs.sysroot_dir.join("lib/rustlib/x86_64-unknown-linux-gnu/lib/libLLVM-21.so");
            assert!(rustlib_llvm.symlink_metadata().unwrap().file_type().is_symlink());
            assert_eq!(fs::read_link(&rustlib_llvm).unwrap(), PathBuf::from("../../../libLLVM-21.so"));
            assert!(rustlib_llvm.is_file());

            let dir_mode = fs::metadata(&dirs.sysroot_dir).unwrap().permissions().mode() & 0o777;
            if freeze_read_only {
                assert_eq!(dir_mode, 0o555);
            } else {
                assert_ne!(dir_mode & 0o200, 0);
            }
        }

        assert!(
            ElfStoreBuilder::new(&mut ws, freeze_read_only).stage_runtime_and_sysroot().is_err()
        );
        ws.stage().unwrap().finish_with_options(Ok(()), false, None).unwrap();
        assert!(!root.exists());
    }

    #[test]
    fn stage_runtime_and_sysroot_builds_runtime_packages_symlinks_and_elf_metadata() {
        verify_runtime(false);
        verify_runtime(true);
    }
}
