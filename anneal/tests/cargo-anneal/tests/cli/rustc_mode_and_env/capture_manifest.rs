// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Passing `--env` flags and validating capture manifest metadata.

use super::*;

#[cfg(unix)]
#[test]
fn verify_passes_env_flags_and_rejects_mismatched_capture_env() {
    use std::{fs, os::unix::fs::PermissionsExt};

    let project = tempfile::tempdir().unwrap();
    fs::write(project.path().join("lib.rs"), b"pub fn f() -> u64 { 0 }\n").unwrap();
    fs::write(project.path().join("Spec.lean"), b"").unwrap();
    fs::write(project.path().join("Proof.lean"), b"").unwrap();
    let sysroot = project.path().join("sysroot");
    fs::create_dir_all(&sysroot).unwrap();
    let fake_lean = project.path().join("lean");
    fs::write(&fake_lean, b"#!/bin/sh\nexit 0\n").unwrap();
    fs::set_permissions(&fake_lean, fs::Permissions::from_mode(0o755)).unwrap();

    let recorded_args = project.path().join("capture_args.txt");
    let fake_capture = project.path().join("fake-capture");
    // Emit a syntactically valid schema-5 capture manifest whose
    // `configuration.env` disagrees with the requested `--env` binding.
    let script = format!(
        "#!/bin/sh\n\
         out_dir=\"\"\n\
         : > \"{args_file}\"\n\
         while [ \"$#\" -gt 0 ]; do\n\
           printf '%s\\n' \"$1\" >> \"{args_file}\"\n\
           if [ \"$1\" = \"--out-dir\" ]; then\n\
             shift\n\
             out_dir=\"$1\"\n\
             printf '%s\\n' \"$1\" >> \"{args_file}\"\n\
           fi\n\
           shift\n\
         done\n\
         mkdir -p \"$out_dir\"\n\
         cat > \"$out_dir/capture.json\" <<'JSON'\n\
         {{\n\
           \"schema_version\": 5,\n\
           \"compiler\": {{\"commit\": \"f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1\"}},\n\
           \"configuration\": {{\n\
             \"crate_root\": \"lib.rs\",\n\
             \"crate_name\": \"demo\",\n\
             \"crate_type\": \"lib\",\n\
             \"panic\": \"unwind\",\n\
             \"overflow_checks\": false,\n\
             \"target\": \"x86_64-unknown-linux-gnu\",\n\
             \"edition\": \"2024\",\n\
             \"cfg\": [],\n\
             \"env\": {{\"CARGO_PKG_VERSION\": \"0.0.0-mismatch\"}}\n\
           }},\n\
           \"source_files\": [],\n\
           \"census\": [],\n\
           \"selected\": [],\n\
           \"program\": {{\"scope\": {{\"kind\": \"selected_unit\", \"roots\": [\"f\"]}}, \"bodies\": []}}\n\
         }}\n\
         JSON\n\
         printf '{{\"status\":\"captured\"}}\\n'\n",
        args_file = recorded_args.display(),
    );
    fs::write(&fake_capture, script).unwrap();
    fs::set_permissions(&fake_capture, fs::Permissions::from_mode(0o755)).unwrap();

    let output = command(Route::Direct, project.path())
        .args([
            "verify",
            "--format",
            "json",
            "--capture",
            fake_capture.to_str().unwrap(),
            "--sysroot",
            sysroot.to_str().unwrap(),
            "--lean",
            fake_lean.to_str().unwrap(),
            "rustc",
            "lib.rs",
            "--crate-name",
            "demo",
            "--env",
            "CARGO_PKG_VERSION=0.8.64",
            "--select",
            "f",
            "--spec-file",
            "Spec=Spec.lean",
            "--proof-file",
            "Proof=Proof.lean",
        ])
        .output()
        .unwrap();
    assert_result(&output, 2, "", "");
    let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(receipt["status"], "tool_failed", "{receipt}");
    assert_eq!(receipt["phase"], "capture", "{receipt}");
    assert!(
        receipt["detail"]
            .as_str()
            .unwrap_or("")
            .contains("capture differs from the requested compilation or scope"),
        "{receipt}"
    );
    let args_text = fs::read_to_string(&recorded_args).unwrap();
    let recorded_lines: Vec<&str> = args_text.lines().collect();
    assert!(
        recorded_lines.contains(&"--env=CARGO_PKG_VERSION=0.8.64"),
        "expected --env=CARGO_PKG_VERSION=0.8.64 in capture args:\n{args_text}"
    );
    assert!(
        recorded_lines.windows(2).any(|w| w == ["--crate-type", "lib"]),
        "expected --crate-type lib in capture args:\n{args_text}"
    );
    assert!(
        recorded_lines.windows(2).any(|w| w == ["--panic", "unwind"]),
        "expected --panic unwind in capture args:\n{args_text}"
    );

    // Also confirm `cargo-anneal` rejects capture manifests whose reported
    // `crate_type`, `panic` strategy, or `overflow_checks` setting disagrees
    // with the request.
    for (bad_crate_type, bad_panic, bad_overflow, req_crate_type, req_panic, req_overflow) in [
        ("lib", "unwind", false, "bin", "unwind", false),
        ("bin", "unwind", false, "bin", "abort", false),
        ("bin", "unwind", true, "bin", "unwind", false),
        ("bin", "unwind", false, "bin", "unwind", true),
    ] {
        let mismatch_script = format!(
            "#!/bin/sh\n\
             out_dir=\"\"\n\
             while [ \"$#\" -gt 0 ]; do\n\
               if [ \"$1\" = \"--out-dir\" ]; then shift; out_dir=\"$1\"; fi\n\
               shift\n\
             done\n\
             mkdir -p \"$out_dir\"\n\
             cat > \"$out_dir/capture.json\" <<'JSON'\n\
             {{\n\
               \"schema_version\": 5,\n\
               \"compiler\": {{\"commit\": \"f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1\"}},\n\
               \"configuration\": {{\n\
                 \"crate_root\": \"lib.rs\",\n\
                 \"crate_name\": \"demo\",\n\
                 \"crate_type\": \"{bad_crate_type}\",\n\
                 \"panic\": \"{bad_panic}\",\n\
                 \"overflow_checks\": {bad_overflow},\n\
                 \"target\": \"x86_64-unknown-linux-gnu\",\n\
                 \"edition\": \"2024\",\n\
                 \"cfg\": [],\n\
                 \"env\": {{}}\n\
               }},\n\
               \"source_files\": [],\n\
               \"census\": [],\n\
               \"selected\": [],\n\
               \"program\": {{\"scope\": {{\"kind\": \"selected_unit\", \"roots\": [\"f\"]}}, \"bodies\": []}}\n\
             }}\n\
             JSON\n\
             printf '{{\"status\":\"captured\"}}\\n'\n"
        );
        fs::write(&fake_capture, mismatch_script).unwrap();
        fs::set_permissions(&fake_capture, fs::Permissions::from_mode(0o755)).unwrap();
        let mut mismatch_args = vec![
            "verify",
            "--format",
            "json",
            "--capture",
            fake_capture.to_str().unwrap(),
            "--sysroot",
            sysroot.to_str().unwrap(),
            "--lean",
            fake_lean.to_str().unwrap(),
            "rustc",
            "lib.rs",
            "--crate-name",
            "demo",
            "--crate-type",
            req_crate_type,
            "--panic",
            req_panic,
            "--select",
            "f",
            "--spec-file",
            "Spec=Spec.lean",
            "--proof-file",
            "Proof=Proof.lean",
        ];
        if req_overflow {
            mismatch_args.push("--overflow-checks");
        }
        let mismatch_out =
            command(Route::Direct, project.path()).args(&mismatch_args).output().unwrap();
        assert_result(&mismatch_out, 2, "", "");
        let mismatch_receipt: serde_json::Value =
            serde_json::from_slice(&mismatch_out.stdout).unwrap();
        assert_eq!(mismatch_receipt["status"], "tool_failed", "{mismatch_receipt}");
        assert_eq!(mismatch_receipt["phase"], "capture", "{mismatch_receipt}");
        assert!(
            mismatch_receipt["detail"]
                .as_str()
                .unwrap_or("")
                .contains("capture differs from the requested compilation or scope"),
            "{mismatch_receipt}"
        );
    }
}
