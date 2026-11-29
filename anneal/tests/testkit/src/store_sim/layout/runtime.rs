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
