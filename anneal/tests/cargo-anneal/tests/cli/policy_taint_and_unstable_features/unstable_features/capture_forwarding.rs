// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Fake-capture forwarding and authentication checks for
//! `--allow-unstable-feature`.

use super::*;

/// Run `verify rustc` against a fake capture that records its arguments and
/// publishes `configuration_extra` merged into a matching configuration.
fn verify_with_fake_capture(
    project: &std::path::Path,
    configuration_extra: &str,
    extra_args: &[&str],
) -> (std::process::Output, String) {
    use std::{fs, os::unix::fs::PermissionsExt};

    fs::write(project.join("lib.rs"), b"pub fn id(x: u8) -> u8 { x }\n").unwrap();
    fs::write(project.join("Spec.lean"), b"-- spec\n").unwrap();
    fs::write(project.join("Proof.lean"), b"-- proof\n").unwrap();
    let sysroot = project.join("sysroot");
    fs::create_dir_all(&sysroot).unwrap();
    let fake_lean = project.join("fake-lean");
    fs::write(&fake_lean, b"#!/bin/sh\nexit 0\n").unwrap();
    fs::set_permissions(&fake_lean, fs::Permissions::from_mode(0o755)).unwrap();
    let recorded_args = project.join("capture.args");
    let fake_capture = project.join("fake-capture");
    let script = format!(
        "#!/bin/sh\n\
         set -eu\n\
         printf '%s\\n' \"$@\" > {args_file:?}\n\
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
             \"env\": {{}}{configuration_extra}\n\
           }},\n\
           \"source_files\": [],\n\
           \"census\": [],\n\
           \"selected\": [],\n\
           \"program\": {{\"scope\": {{\"kind\": \"selected_unit\", \"roots\": [\"id\"]}}, \"bodies\": []}}\n\
         }}\n\
         JSON\n\
         printf '{{\"status\":\"captured\"}}\\n'\n",
        args_file = recorded_args.display(),
    );
    fs::write(&fake_capture, script).unwrap();
    fs::set_permissions(&fake_capture, fs::Permissions::from_mode(0o755)).unwrap();

    let mut cmd = command(Route::Direct, project);
    cmd.args([
        "verify",
        "--format",
        "json",
        "--capture",
        fake_capture.to_str().unwrap(),
        "--sysroot",
        sysroot.to_str().unwrap(),
        "--lean",
        fake_lean.to_str().unwrap(),
    ])
    .args(extra_args)
    .args([
        "rustc",
        "lib.rs",
        "--crate-name",
        "demo",
        "--select",
        "id",
        "--spec-file",
        "Spec=Spec.lean",
        "--proof-file",
        "Proof=Proof.lean",
    ]);
    let output = cmd.output().unwrap();
    let args = fs::read_to_string(&recorded_args).unwrap_or_default();
    (output, args)
}

pub(super) fn verify_forwards_allowed_unstable_features_and_authenticates_capture() {
    let flags = [
        "--allow-unstable-feature",
        "doc_cfg,allocator_api",
        "--allow-unstable-feature",
        "doc_cfg",
    ];
    let detail = |output: &std::process::Output| -> serde_json::Value {
        serde_json::from_slice(&output.stdout).unwrap()
    };

    // Capture must record exactly the sorted, deduplicated operator list.
    for (label, extra) in [
        ("omitted allowlist", ""),
        ("narrowed allowlist", r#", "allowed_unstable_features": ["doc_cfg"]"#),
        (
            "observed outside allowlist",
            r#", "allowed_unstable_features": ["allocator_api", "doc_cfg"],
              "observed_unstable_features": ["specialization"]"#,
        ),
    ] {
        let project = tempfile::tempdir().unwrap();
        let (output, args) = verify_with_fake_capture(project.path(), extra, &flags);
        let receipt = detail(&output);
        assert_eq!(receipt["status"], "tool_failed", "{label}: {receipt}");
        assert_eq!(receipt["phase"], "capture", "{label}: {receipt}");
        assert!(receipt["detail"].as_str().unwrap().contains("unstable"), "{label}: {receipt}");
        assert_eq!(
            receipt["taint_reasons"],
            serde_json::json!(["unmodeled_unstable_features"]),
            "{label}: {receipt}"
        );
        let forwarded: Vec<&str> =
            args.lines().filter(|line| line.starts_with("--allow-unstable-feature")).collect();
        assert_eq!(
            forwarded,
            ["--allow-unstable-feature=allocator_api", "--allow-unstable-feature=doc_cfg"],
            "{label}: {args}"
        );
    }

    // A capture that reports features without the flag is refused too.
    let project = tempfile::tempdir().unwrap();
    let (output, args) = verify_with_fake_capture(
        project.path(),
        r#", "allowed_unstable_features": ["doc_cfg"]"#,
        &[],
    );
    let receipt = detail(&output);
    assert_eq!(receipt["phase"], "capture", "{receipt}");
    assert!(receipt["detail"].as_str().unwrap().contains("unstable"), "{receipt}");
    assert!(!args.contains("--allow-unstable-feature"), "{args}");

    // A matching capture passes the feature checks (verification then fails
    // later for unrelated reasons in this fake setup).
    let project = tempfile::tempdir().unwrap();
    let (output, _) = verify_with_fake_capture(
        project.path(),
        r#", "allowed_unstable_features": ["allocator_api", "doc_cfg"],
          "observed_unstable_features": ["doc_cfg"]"#,
        &flags,
    );
    let receipt = detail(&output);
    assert!(
        !receipt["detail"].as_str().unwrap_or("").contains("unstable"),
        "matching capture rejected: {receipt}"
    );
}
