// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The inspector output bound and the Lean child timeout, both run
//! against a fake unpinned toolchain, and the NDJSON comparator's bounds
//! on exported-name depth and length.

#[path = "limits/child_timeout.rs"]
mod child_timeout;
#[path = "limits/inspector_output.rs"]
mod inspector_output;
#[path = "limits/ndjson_name_bounds.rs"]
mod ndjson_name_bounds;

use super::*;

/// Write a fake unpinned Lean toolchain, Rust capture tool, and sysroot under
/// `root` for the `rustc`-mode crate `demo` (`lib.rs`, `Spec.lean`,
/// `Proof.lean`). Lean answers admission queries, writes stub `.olean`s, and
/// writes a 256-byte inspector `result.json`; `before_run` is shell run first
/// on every other Lean invocation. Returns `(lean, capture, sysroot)`.
#[cfg(unix)]
fn write_fake_unpinned_toolchain(
    root: &Path,
    before_run: &str,
) -> (std::path::PathBuf, std::path::PathBuf, std::path::PathBuf) {
    use std::{fs, os::unix::fs::PermissionsExt};

    fs::write(root.join("lib.rs"), b"pub fn id(x: u8) -> u8 { x }\n").unwrap();
    fs::write(root.join("Spec.lean"), b"-- spec\n").unwrap();
    fs::write(root.join("Proof.lean"), b"-- proof\n").unwrap();
    let sysroot = root.join("rust-sysroot");
    fs::create_dir_all(&sysroot).unwrap();

    let lean_prefix = root.join("lean-prefix");
    fs::create_dir_all(lean_prefix.join("bin")).unwrap();
    fs::create_dir_all(lean_prefix.join("lib/lean")).unwrap();
    fs::write(lean_prefix.join("lib/lean/Init.olean"), b"olean\x02init").unwrap();
    let fake_lean = lean_prefix.join("bin/lean");
    let lean_script = format!(
        "#!/bin/sh\n\
         set -eu\n\
         if [ \"${{1:-}}\" = '--version' ]; then\n\
           printf 'Lean (version 4.35.0)\\n'\n\
           exit 0\n\
         fi\n\
         if [ \"${{1:-}}\" = '--print-prefix' ]; then\n\
           printf '%s\\n' {prefix:?}\n\
           exit 0\n\
         fi\n\
         {before_run}\n\
         out_olean=''\n\
         run_mode=0\n\
         last=''\n\
         while [ \"$#\" -gt 0 ]; do\n\
           case \"$1\" in\n\
             -o)\n\
               shift\n\
               out_olean=\"$1\"\n\
               ;;\n\
             --run)\n\
               run_mode=1\n\
               ;;\n\
           esac\n\
           last=\"$1\"\n\
           shift\n\
         done\n\
         if [ -n \"$out_olean\" ]; then\n\
           printf 'olean\\002inspector' > \"$out_olean\"\n\
           exit 0\n\
         fi\n\
         if [ \"$run_mode\" -eq 1 ]; then\n\
           dd if=/dev/zero bs=256 count=1 of=\"$last\" status=none\n\
           exit 0\n\
         fi\n\
         exit 0\n",
        prefix = lean_prefix.display(),
    );
    fs::write(&fake_lean, lean_script).unwrap();
    fs::set_permissions(&fake_lean, fs::Permissions::from_mode(0o755)).unwrap();

    let fake_capture = root.join("fake-capture");
    let cap_script = "#!/bin/sh\n\
        set -eu\n\
        out_dir=''\n\
        while [ \"$#\" -gt 0 ]; do\n\
          if [ \"$1\" = '--out-dir' ]; then\n\
            shift\n\
            out_dir=\"$1\"\n\
          fi\n\
          shift\n\
        done\n\
        mkdir -p \"$out_dir\"\n\
        cat > \"$out_dir/capture.json\" <<'JSON'\n\
        {\n\
          \"schema_version\": 5,\n\
          \"compiler\": {\"commit\": \"f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1\"},\n\
          \"configuration\": {\n\
            \"crate_root\": \"lib.rs\",\n\
            \"crate_name\": \"demo\",\n\
            \"crate_type\": \"lib\",\n\
            \"panic\": \"unwind\",\n\
            \"overflow_checks\": false,\n\
            \"target\": \"x86_64-unknown-linux-gnu\",\n\
            \"edition\": \"2024\",\n\
            \"cfg\": [],\n\
            \"env\": {}\n\
          },\n\
          \"source_files\": [],\n\
          \"census\": [],\n\
          \"selected\": [],\n\
          \"program\": {\"scope\": {\"kind\": \"selected_unit\", \"roots\": [\"id\"]}, \"bodies\": []}\n\
        }\n\
        JSON\n\
        printf -- '-- captured\\n' > \"$out_dir/Captured.lean\"\n\
        printf '{\"status\":\"captured\"}\\n'\n";
    fs::write(&fake_capture, cap_script).unwrap();
    fs::set_permissions(&fake_capture, fs::Permissions::from_mode(0o755)).unwrap();
    (fake_lean, fake_capture, sysroot)
}
