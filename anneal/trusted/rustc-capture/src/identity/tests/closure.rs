// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests: Closed-world maps residency and runtime DSO closure authentication.

use super::*;

#[cfg(unix)]
#[test]
fn closed_world_maps_residency_verifies_dso_closure_and_static_driver() {
    use std::os::unix::fs::symlink;

    let dir = tempfile::tempdir().unwrap();
    let cas = dir.path().join("cas");
    let sysroot = dir.path().join("sysroot");
    let outside = dir.path().join("other-nightly/lib");
    fs::create_dir_all(&cas).unwrap();
    fs::create_dir_all(sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib")).unwrap();
    fs::create_dir_all(&outside).unwrap();

    let self_bin = cas.join("blob-self");
    let driver_blob = cas.join("blob-driver");
    let llvm_blob = cas.join("blob-llvm");
    let rogue_llvm = outside.join("libLLVM.so.22.1-rust-1.98.0-nightly");
    let rogue_cas = cas.join("blob-rogue-unnamed");
    fs::write(&self_bin, b"self-exe-bytes").unwrap();
    fs::write(&driver_blob, b"driver-so-bytes").unwrap();
    fs::write(&llvm_blob, b"llvm-so-bytes").unwrap();
    fs::write(&rogue_llvm, b"mismatched-llvm-bytes").unwrap();
    fs::write(&rogue_cas, b"rogue-cas-dso-bytes").unwrap();

    symlink(&driver_blob, sysroot.join("lib/librustc_driver-abc.so")).unwrap();
    symlink(
        &llvm_blob,
        sysroot.join("lib/libLLVM.so.22.1-rust-1.98.0-nightly"),
    )
    .unwrap();

    let fmt_dev_ino = |p: &Path| {
        let (dev, ino) = regular_file_dev_ino(p).unwrap();
        let major = ((dev >> 8) & 0xfff) | ((dev >> 32) & !0xfff);
        let minor = (dev & 0xff) | ((dev >> 12) & !0xff);
        format!("{major:02x}:{minor:02x} {ino}")
    };

    let self_id = fmt_dev_ino(&self_bin);
    let driver_id = fmt_dev_ino(&driver_blob);
    let llvm_id = fmt_dev_ino(&llvm_blob);
    let rogue_llvm_id = fmt_dev_ino(&rogue_llvm);
    let rogue_cas_id = fmt_dev_ino(&rogue_cas);

    // 1. Dynamic driver with CAS-backed driver + libLLVM + system libc passes.
    let valid_dynamic_maps = format!(
        "555555554000-555555558000 r-xp 00000000 {self_id}   {}\n\
         7f0000100000-7f0000200000 r-xp 00000000 {driver_id}   {}\n\
         7f0000200000-7f0000300000 r-xp 00000000 {llvm_id}   {}\n\
         7f0000300000-7f0000400000 r-xp 00000000 08:01 777   /usr/lib/x86_64-linux-gnu/libc.so.6\n",
        self_bin.display(),
        driver_blob.display(),
        llvm_blob.display(),
    );
    let id = verify_maps_residency(
        valid_dynamic_maps.as_bytes(),
        &sysroot,
        "x86_64-unknown-linux-gnu",
        0x5555_5555_5000,
        0x7f00_0015_0000,
        &self_bin,
        &[],
    )
    .unwrap();
    assert_eq!(id.linkage, DriverLinkage::DynamicDso);
    assert_eq!(id.driver_sha256, sha256_bytes(b"driver-so-bytes"));
    assert_eq!(
        id.dso_digests
            .get("libLLVM.so.22.1-rust-1.98.0-nightly")
            .map(String::as_str),
        Some(sha256_bytes(b"llvm-so-bytes").as_str())
    );

    // 2. Spliced mismatched `libLLVM.so` (even with matching driver) fails
    //    closed.
    let spliced_llvm_maps = format!(
        "555555554000-555555558000 r-xp 00000000 {self_id}   {}\n\
         7f0000100000-7f0000200000 r-xp 00000000 {driver_id}   {}\n\
         7f0000200000-7f0000300000 r-xp 00000000 {rogue_llvm_id}   {}\n",
        self_bin.display(),
        driver_blob.display(),
        rogue_llvm.display(),
    );
    let err = verify_maps_residency(
        spliced_llvm_maps.as_bytes(),
        &sysroot,
        "x86_64-unknown-linux-gnu",
        0x5555_5555_5000,
        0x7f00_0015_0000,
        &self_bin,
        &[],
    )
    .unwrap_err();
    assert!(err.diagnostics[0].contains("does not match any library in sysroot"), "{err:?}");

    // 3. Unnamed flat-CAS rogue executable DSO outside sysroot fails closed.
    let rogue_cas_maps = format!(
        "555555554000-555555558000 r-xp 00000000 {self_id}   {}\n\
         7f0000100000-7f0000200000 r-xp 00000000 {driver_id}   {}\n\
         7f0000200000-7f0000300000 r-xp 00000000 {rogue_cas_id}   {}\n",
        self_bin.display(),
        driver_blob.display(),
        rogue_cas.display(),
    );
    let err = verify_maps_residency(
        rogue_cas_maps.as_bytes(),
        &sysroot,
        "x86_64-unknown-linux-gnu",
        0x5555_5555_5000,
        0x7f00_0015_0000,
        &self_bin,
        &[],
    )
    .unwrap_err();
    assert!(
        err.diagnostics[0].contains("does not belong to verified sysroot"),
        "{err:?}"
    );

    // 4. Static-linked `rustc_private` driver (`driver_addr` in self VMA,
    //    zero `librustc_driver-*.so` in sysroot) succeeds by hashing self exe.
    let static_sysroot = dir.path().join("static-sysroot");
    fs::create_dir_all(static_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib"))
        .unwrap();
    let custom_loader_dir = dir.path().join("custom-sysroot/lib64");
    let static_maps = format!(
        "555555554000-555555558000 r-xp 00000000 {self_id}   {}\n\
         7f0000300000-7f0000400000 r-xp 00000000 08:01 778   {}/libc.so.6\n",
        self_bin.display(),
        custom_loader_dir.display(),
    );
    let static_id = verify_maps_residency(
        static_maps.as_bytes(),
        &static_sysroot,
        "x86_64-unknown-linux-gnu",
        0x5555_5555_5000,
        0x5555_5555_6000,
        &self_bin,
        &[custom_loader_dir],
    )
    .unwrap();
    assert_eq!(static_id.linkage, DriverLinkage::StaticExe);
    assert_eq!(static_id.driver_sha256, sha256_bytes(b"self-exe-bytes"));

    // 5. Static-linked driver with a stray `libLLVM` DSO mapped fails closed.
    let static_stray_maps = format!(
        "555555554000-555555558000 r-xp 00000000 {self_id}   {}\n\
         7f0000200000-7f0000300000 r-xp 00000000 {rogue_llvm_id}   {}\n",
        self_bin.display(),
        rogue_llvm.display(),
    );
    let err = verify_maps_residency(
        static_stray_maps.as_bytes(),
        &static_sysroot,
        "x86_64-unknown-linux-gnu",
        0x5555_5555_5000,
        0x5555_5555_6000,
        &self_bin,
        &[],
    )
    .unwrap_err();
    assert!(
        err.diagnostics[0].contains("statically linked capture driver unexpectedly mapped"),
        "{err:?}"
    );
}

#[cfg(unix)]
#[test]
fn runtime_closure_authenticates_split_symlinks_and_transitive_runpath() {
    use std::os::unix::fs::symlink;

    let make_runpath_elf = |runpath: &[u8]| {
        let mut elf = vec![0u8; 64 + 56 * 2];
        elf[0..4].copy_from_slice(b"\x7fELF");
        elf[4] = 2; // ELFCLASS64
        elf[5] = 1; // ELFDATA2LSB
        elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
        elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
        elf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum
        let dyn_offset = elf.len() as u64;
        let dyn_size = (4 * 16) as u64;
        let strtab_offset = dyn_offset + dyn_size;
        let mut strtab = runpath.to_vec();
        strtab.push(0);
        let strtab_size = strtab.len() as u64;
        let total_size = strtab_offset + strtab_size;
        // PHDR 0: PT_LOAD covering the entire file at vaddr == file offset.
        elf[64..68].copy_from_slice(&1u32.to_le_bytes());
        elf[64 + 8..64 + 16].copy_from_slice(&0u64.to_le_bytes());
        elf[64 + 16..64 + 24].copy_from_slice(&0u64.to_le_bytes());
        elf[64 + 32..64 + 40].copy_from_slice(&total_size.to_le_bytes());
        // PHDR 1: PT_DYNAMIC
        let p1 = 64 + 56;
        elf[p1..p1 + 4].copy_from_slice(&2u32.to_le_bytes());
        elf[p1 + 8..p1 + 16].copy_from_slice(&dyn_offset.to_le_bytes());
        elf[p1 + 32..p1 + 40].copy_from_slice(&dyn_size.to_le_bytes());
        for (tag, val) in [
            (5i64, strtab_offset), // DT_STRTAB
            (10i64, strtab_size),  // DT_STRSZ
            (29i64, 0u64),         // DT_RUNPATH
            (0i64, 0u64),          // DT_NULL
        ] {
            elf.extend_from_slice(&tag.to_le_bytes());
            elf.extend_from_slice(&val.to_le_bytes());
        }
        elf.extend_from_slice(&strtab);
        elf
    };

    let dir = tempfile::tempdir().unwrap();
    let sysroot = dir.path().join("sysroot");
    let gcc_lib = dir.path().join("gcc-15.2.0-lib/lib");
    let gcc_libgcc = dir.path().join("gcc-15.2.0-libgcc/lib");
    let trans_dep_lib = dir.path().join("trans-dep/lib");
    let evil_lib = dir.path().join("attacker-evil/lib");
    fs::create_dir_all(sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib")).unwrap();
    fs::create_dir_all(&gcc_lib).unwrap();
    fs::create_dir_all(&gcc_libgcc).unwrap();
    fs::create_dir_all(&trans_dep_lib).unwrap();
    fs::create_dir_all(&evil_lib).unwrap();

    let self_bin = dir.path().join("anneal-rustc-capture");
    let driver_so = sysroot.join("lib/librustc_driver-abc.so");
    // `libstdc++.so.6` in `gcc_lib` declares a transitive `DT_RUNPATH` to
    // `trans_dep_lib`.
    let libstdcxx = gcc_lib.join("libstdc++.so.6");
    let real_libgcc = gcc_libgcc.join("libgcc_s.so.1");
    let unrelated_libgcc_pkg = gcc_libgcc.join("libunrelated.so");
    let trans_so = trans_dep_lib.join("libtrans.so.1");
    let evil_libgcc = evil_lib.join("libgcc_s.so.1");
    let llvm_target = dir.path().join("outside/libLLVM.so.22");
    fs::create_dir_all(llvm_target.parent().unwrap()).unwrap();

    fs::write(&self_bin, b"self").unwrap();
    fs::write(&driver_so, b"driver").unwrap();
    fs::write(
        &libstdcxx,
        make_runpath_elf(trans_dep_lib.to_str().unwrap().as_bytes()),
    )
    .unwrap();
    fs::write(&real_libgcc, b"real-libgcc").unwrap();
    fs::write(&unrelated_libgcc_pkg, b"unrelated").unwrap();
    fs::write(&trans_so, b"trans").unwrap();
    fs::write(&evil_libgcc, b"evil-libgcc").unwrap();
    fs::write(&llvm_target, b"evil-llvm").unwrap();

    // Split-output Nix symlink:
    // `gcc-lib/lib/libgcc_s.so.1 -> gcc-libgcc/lib/libgcc_s.so.1`.
    symlink(&real_libgcc, gcc_lib.join("libgcc_s.so.1")).unwrap();
    // Symlink inside `gcc-lib/lib` pointing to a toolchain DSO or `cwd` must
    // NEVER admit it.
    symlink(&llvm_target, gcc_lib.join("libnot_llvm_alias.so")).unwrap();
    if let Ok(cwd) = std::env::current_dir() {
        assert!(!is_allowed_runtime_symlink_target(&cwd.join("libcwd.so")));
    }
    assert!(!is_allowed_runtime_symlink_target(Path::new("/tmp/libbad.so")));
    assert!(!is_allowed_runtime_symlink_target(Path::new("/nix/store/libbad.so")));
    assert!(!is_allowed_runtime_symlink_target(&llvm_target));

    let fmt_dev_ino = |p: &Path| {
        let (dev, ino) = regular_file_dev_ino(p).unwrap();
        let major = ((dev >> 8) & 0xfff) | ((dev >> 32) & !0xfff);
        let minor = (dev & 0xff) | ((dev >> 12) & !0xff);
        format!("{major:02x}:{minor:02x} {ino}")
    };

    let self_id = fmt_dev_ino(&self_bin);
    let driver_id = fmt_dev_ino(&driver_so);
    let stdcxx_id = fmt_dev_ino(&libstdcxx);
    let libgcc_id = fmt_dev_ino(&real_libgcc);
    let unrelated_id = fmt_dev_ino(&unrelated_libgcc_pkg);
    let trans_id = fmt_dev_ino(&trans_so);
    let evil_id = fmt_dev_ino(&evil_libgcc);
    let llvm_id = fmt_dev_ino(&llvm_target);

    // 1. Valid split-output symlink
    //    (`gcc-lib/lib/libgcc_s.so.1 -> gcc-libgcc/...`) plus transitive
    //    `DT_RUNPATH` (`libstdc++.so.6 -> trans-dep/lib/libtrans.so.1`) pass.
    let valid_maps = format!(
        "555555554000-555555558000 r-xp 00000000 {self_id}   {}\n\
         7f0000100000-7f0000200000 r-xp 00000000 {driver_id}   {}\n\
         7f0000200000-7f0000300000 r-xp 00000000 {stdcxx_id}   {}\n\
         7f0000300000-7f0000400000 r-xp 00000000 {libgcc_id}   {}\n\
         7f0000400000-7f0000500000 r-xp 00000000 {trans_id}   {}\n",
        self_bin.display(),
        driver_so.display(),
        libstdcxx.display(),
        real_libgcc.display(),
        trans_so.display(),
    );
    verify_maps_residency(
        valid_maps.as_bytes(),
        &sysroot,
        "x86_64-unknown-linux-gnu",
        0x5555_5555_5000,
        0x7f00_0015_0000,
        &self_bin,
        std::slice::from_ref(&gcc_lib),
    )
    .unwrap();

    // 2. Unrelated sibling file inside `gcc-libgcc/lib` (never symlinked from
    //    `gcc-lib/lib`) fails.
    let sibling_maps = format!(
        "555555554000-555555558000 r-xp 00000000 {self_id}   {}\n\
         7f0000100000-7f0000200000 r-xp 00000000 {driver_id}   {}\n\
         7f0000300000-7f0000400000 r-xp 00000000 {unrelated_id}   {}\n",
        self_bin.display(),
        driver_so.display(),
        unrelated_libgcc_pkg.display(),
    );
    assert!(
        verify_maps_residency(
            sibling_maps.as_bytes(),
            &sysroot,
            "x86_64-unknown-linux-gnu",
            0x5555_5555_5000,
            0x7f00_0015_0000,
            &self_bin,
            std::slice::from_ref(&gcc_lib),
        )
        .is_err()
    );

    // 3. Unauthenticated `/nix/store/attacker-evil/lib/libgcc_s.so.1` fails
    //    closed.
    let evil_maps = format!(
        "555555554000-555555558000 r-xp 00000000 {self_id}   {}\n\
         7f0000100000-7f0000200000 r-xp 00000000 {driver_id}   {}\n\
         7f0000300000-7f0000400000 r-xp 00000000 {evil_id}   {}\n",
        self_bin.display(),
        driver_so.display(),
        evil_libgcc.display(),
    );
    assert!(
        verify_maps_residency(
            evil_maps.as_bytes(),
            &sysroot,
            "x86_64-unknown-linux-gnu",
            0x5555_5555_5000,
            0x7f00_0015_0000,
            &self_bin,
            std::slice::from_ref(&gcc_lib),
        )
        .is_err()
    );

    // 4. Symlink inside `gcc-lib/lib` targeting a toolchain DSO (`libLLVM*`)
    //    is rejected.
    let llvm_symlink_maps = format!(
        "555555554000-555555558000 r-xp 00000000 {self_id}   {}\n\
         7f0000100000-7f0000200000 r-xp 00000000 {driver_id}   {}\n\
         7f0000300000-7f0000400000 r-xp 00000000 {llvm_id}   {}\n",
        self_bin.display(),
        driver_so.display(),
        llvm_target.display(),
    );
    assert!(
        verify_maps_residency(
            llvm_symlink_maps.as_bytes(),
            &sysroot,
            "x86_64-unknown-linux-gnu",
            0x5555_5555_5000,
            0x7f00_0015_0000,
            &self_bin,
            std::slice::from_ref(&gcc_lib),
        )
        .is_err()
    );
}
