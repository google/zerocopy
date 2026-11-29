// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The structured reason for an authored proof's heartbeat limit.

use super::*;

#[cfg(unix)]
#[test]
fn verify_emits_structured_reason_on_authored_proof_heartbeat_limit() {
    use std::{fs, os::unix::fs::PermissionsExt};

    let project = tempfile::tempdir().unwrap();
    let root = project.path();
    fs::write(root.join("lib.rs"), b"pub fn id(x: u8) -> u8 { x }\n").unwrap();
    fs::write(root.join("Spec.lean"), b"-- spec\n").unwrap();
    fs::write(root.join("Proof.lean"), b"-- proof\n").unwrap();
    let sysroot = root.join("rust-sysroot");
    fs::create_dir_all(&sysroot).unwrap();

    let lean_prefix = root.join("lean-prefix");
    fs::create_dir_all(lean_prefix.join("bin")).unwrap();
    fs::create_dir_all(lean_prefix.join("lib/lean/Init")).unwrap();
    fs::write(lean_prefix.join("lib/lean/Init.olean"), b"olean\x02init").unwrap();
    for m in ["Coe", "Core", "Notation", "Prelude", "SizeOf", "Tactics"] {
        fs::write(lean_prefix.join(format!("lib/lean/Init/{m}.olean")), b"olean\x02fnd").unwrap();
    }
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
         out_olean=''\n\
         run_mode=0\n\
         prev=''\n\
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
           prev=\"$last\"\n\
           last=\"$1\"\n\
           shift\n\
         done\n\
         if [ \"$run_mode\" -eq 1 ]; then\n\
           /usr/bin/python3 -c 'import json, sys; req = json.load(open(sys.argv[1])); m = req[\"mode\"]; fnd = [\"Init.Coe\", \"Init.Core\", \"Init.Notation\", \"Init.Prelude\", \"Init.SizeOf\", \"Init.Tactics\"]; res = {{\"headers\": [{{\"module\": n, \"imports\": [], \"isModule\": False}} for n, _ in req[\"sources\"]]}} if m == \"headers\" else ({{\"checked\": [n for n, _ in req[\"sources\"]], \"userDeclarations\": []}} if m == \"spec-preflight\" else ({{\"graph\": {{k: ([{{\"module\": d, \"importAll\": False, \"isExported\": True, \"isMeta\": False}} for d in fnd if d != k] if k == \"Init.Core\" else []) for k in fnd}}}} if m == \"resolve-imports\" else {{}})); json.dump({{\"ok\": True, \"result\": res}}, open(sys.argv[2], \"w\"))' \"$prev\" \"$last\"\n\
           exit 0\n\
         fi\n\
         case \"$out_olean\" in\n\
           */Proof.olean|Proof.olean)\n\
             printf '{{\"severity\":\"error\",\"kind\":\"runtime.maxHeartbeats\",\"data\":\"(deterministic) timeout\"}}\\n'\n\
             exit 1\n\
             ;;\n\
         esac\n\
         if [ -n \"$out_olean\" ]; then\n\
           printf 'olean\\002stub' > \"$out_olean\"\n\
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

    let receipt_out = root.join("emitted-receipt.json");
    let output = command(Route::Direct, root)
        .args([
            "verify",
            "--format",
            "json",
            "--no-cache",
            "--allow-unpinned-lean",
            "--allow-unsandboxed-elaboration",
            "--receipt-out",
            receipt_out.to_str().unwrap(),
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
            "--select",
            "id",
            "--spec-file",
            "Spec=Spec.lean",
            "--proof-file",
            "Proof=Proof.lean",
        ])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");

    let stdout_receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let file_receipt: serde_json::Value =
        serde_json::from_slice(&fs::read(&receipt_out).unwrap()).unwrap();
    for (label, receipt) in [("stdout", &stdout_receipt), ("receipt-out", &file_receipt)] {
        assert_eq!(receipt["status"], "proof_failed", "{label}: {receipt}");
        assert_eq!(receipt["phase"], "audit", "{label}: {receipt}");
        assert_eq!(receipt["reason"], "heartbeat_limit_exceeded", "{label}: {receipt}");
    }
}
