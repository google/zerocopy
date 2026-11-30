// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Binding of the request's crate root, standard-library crate, and
//! instantiation scope to the capture.
//!
//! This module holds the instantiation scope test. `crate_root` and
//! `stdlib_crate` hold the other tests.

use super::*;

#[path = "capture_request_binding/crate_root.rs"]
mod crate_root;
#[path = "capture_request_binding/stdlib_crate.rs"]
mod stdlib_crate;

#[test]
fn verify_passes_instantiate_flags_and_rejects_mismatched_capture_scope() {
    use std::{fs, os::unix::fs::PermissionsExt};

    let project = tempfile::tempdir().unwrap();
    fs::write(project.path().join("lib.rs"), b"pub fn id<T>(x: T) -> T { x }\n").unwrap();
    fs::write(project.path().join("Spec.lean"), b"-- spec\n").unwrap();
    fs::write(project.path().join("Proof.lean"), b"-- proof\n").unwrap();

    // Malformed `--instantiate` JSON and `--request` + `--instantiate` conflict
    // must fail CLI validation with exit 2 and empty stdout.
    for bad in [
        &["verify", "--request", "r.json", "--instantiate", r#"{"path":"id","args":["usize"]}"#][..],
        &[
            "verify",
            "rustc",
            "lib.rs",
            "--crate-name",
            "demo",
            "--instantiate",
            "not-json",
            "--spec-file",
            "Spec=Spec.lean",
            "--proof-file",
            "Proof=Proof.lean",
        ][..],
    ] {
        let output = command(Route::Direct, project.path()).args(bad).output().unwrap();
        assert_result(&output, 2, "", "error:");
        assert!(output.stdout.is_empty(), "{bad:?}: {output:?}");
    }

    let sysroot = project.path().join("sysroot");
    fs::create_dir(&sysroot).unwrap();
    let fake_lean = project.path().join("fake-lean");
    fs::write(&fake_lean, b"#!/bin/sh\nexit 0\n").unwrap();
    fs::set_permissions(&fake_lean, fs::Permissions::from_mode(0o755)).unwrap();

    let recorded_args = project.path().join("capture.args");
    let fake_capture = project.path().join("fake-capture");
    // Emit a capture manifest whose scope omits the requested instantiation so
    // cargo-anneal rejects the mismatched scope before invoking Lean.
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
             \"target\": \"x86_64-unknown-linux-gnu\",\n\
             \"edition\": \"2024\",\n\
             \"cfg\": [],\n\
             \"env\": {{}}\n\
           }},\n\
           \"source_files\": [],\n\
           \"census\": [],\n\
           \"selected\": [],\n\
           \"program\": {{\"scope\": {{\"kind\": \"selected_unit\", \"roots\": []}}, \"bodies\": []}}\n\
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
            "--instantiate",
            r#"{"path":"id","args":["usize"]}"#,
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
    assert!(
        args_text.lines().any(|line| line == r#"{"path":"id","args":["usize"]}"#),
        "expected serialized --instantiate JSON in capture args:\n{args_text}"
    );
}

#[test]
fn instantiate_cli_validation_conflicts_and_cargo_forwarding() {
    let d = tempfile::tempdir().unwrap();
    let (p, rt) = (d.path(), Route::Cargo);
    let base = "verify rustc lib.rs --crate-name c --spec-file S=S.lean --proof-file P=P.lean";
    let ex = "verify --manifest-path Cargo.toml --proof-dir p --exclude-trait core::fmt::Debug";
    let inst = r#"{"path":"f","args":[]}"#;
    for (cmd, v, msg) in [
        (base, r#"{"args":["u8"]}"#, "missing field `path`"),
        (base, r#"{"path":"f"}"#, "missing field `args`"),
        (base, r#"{"path":"f","args":"u8"}"#, "sequence"),
        (base, r#"{"path":"f","args":[1]}"#, "string"),
        (base, r#"{"path":"f","args":[],"extra":1}"#, "unknown field `extra`"),
        (ex, inst, "--exclude-trait"),
        ("verify --request r.json", inst, "--request"),
    ] {
        let a = ["--instantiate", v];
        let o = command(rt, p).args(cmd.split_whitespace()).args(a).output().unwrap();
        assert!(o.stdout.is_empty(), "{v}: {o:?}");
        let pfx = if cmd == base { "invalid `--instantiate` JSON" } else { "cannot be used with" };
        [pfx, "--instantiate", msg].into_iter().for_each(|s| assert_result(&o, 2, "", s));
    }
}

#[cfg(unix)]
struct Cap(tempfile::TempDir);
#[cfg(unix)]
impl Cap {
    fn new() -> Self {
        use std::{fs, os::unix::fs::PermissionsExt};
        let d = tempfile::tempdir().unwrap();
        let p = d.path();
        fs::create_dir(p.join("sys")).unwrap();
        fs::write(p.join("lib.rs"), "pub fn id<T>(x: T) -> T { x }\n").unwrap();
        for f in ["Spec.lean", "Proof.lean"] {
            fs::write(p.join(f), "").unwrap();
        }
        let sh = format!(
            "#!/bin/sh\nprintf '%s\\n' \"$@\" > {0}/args\nout=\"\"\nwhile [ \"$#\" -gt 0 ]; do [ \"$1\" = --out-dir ] && shift && out=\"$1\"; shift; done\nmkdir -p \"$out\"\n[ -s {0}/b ] && cp {0}/b \"$out/capture.json\"\ncat {0}/o; cat {0}/e >&2\nexit $(cat {0}/r)\n",
            p.display()
        );
        let ln = format!("#!/bin/sh\n: > {}/lean.ran\n", p.display());
        for (n, s) in [("cap", &sh), ("lean", &ln)] {
            fs::write(p.join(n), s).unwrap();
            fs::set_permissions(p.join(n), fs::Permissions::from_mode(0o755)).unwrap();
        }
        Self(d)
    }
    fn chk(&self, rt: Route, x: &[&str], b: &str, c: (i32, &str, &str), e: (i32, &str, &str)) {
        let p = self.0.path();
        for (k, v) in [("b", b), ("r", &c.0.to_string()), ("o", c.1), ("e", c.2)] {
            std::fs::write(p.join(k), v).unwrap();
        }
        let pre = format!(
            "verify --format json --capture {0}/cap --sysroot {0}/sys --lean {0}/lean rustc lib.rs --crate-name demo --spec-file Spec=Spec.lean --proof-file Proof=Proof.lean",
            p.display()
        );
        let o = command(rt, p).args(pre.split_whitespace()).args(x).output().unwrap();
        assert_eq!(o.status.code(), Some(e.0), "{o:?}");
        let r: serde_json::Value = serde_json::from_slice(&o.stdout).unwrap();
        assert_eq!(r["status"].as_str(), Some(e.1), "{r}");
        assert_eq!(r["phase"].as_str(), Some("capture"), "{r}");
        assert!(r["detail"].as_str().unwrap_or("").contains(e.2), "expected {}: {r}", e.2);
    }
    fn json(s: u32, ok_c: bool, m: u32, cfg: &str, sc: &str, src: &str) -> String {
        let com = if ok_c { "f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1" } else { "0000" };
        format!(
            r#"{{"schema_version":{s},"compiler":{{"commit":"{com}"}},"configuration":{{"crate_root":"lib.rs","crate_name":"demo","crate_type":"lib","panic":"unwind","overflow_checks":false,"target":"x86_64-unknown-linux-gnu","edition":"2024","cfg":[],"env":{{}}{cfg}}},"source_files":[{src}],"census":[],"selected":[],"program":{{"mir_profile_version":{m},"scope":{sc},"bodies":[]}}}}"#
        )
    }
}

#[cfg(unix)]
#[test]
fn capture_multiple_instantiations_and_exit_status_envelopes() {
    let e = Cap::new();
    let (ia, ib) = (r#"{"path":"a","args":["u8"]}"#, r#"{"path":"b","args":["u16"]}"#);
    let sc = format!(r#"{{"kind":"selected_unit","roots":[],"instantiations":[{ia}]}}"#);
    let (j, ok) = (Cap::json(5, true, 1, "", &sc, ""), r#"{"status":"captured"}"#);
    let fl = ["--instantiate", ib, "--instantiate", ia, "--instantiate", ia];
    let diff = "capture differs from the requested compilation or scope";
    e.chk(Route::Cargo, &fl, &j, (0, ok, ""), (2, "tool_failed", diff));
    let raw = std::fs::read_to_string(e.0.path().join("args")).unwrap();
    let a: Vec<_> = raw.lines().collect();
    assert!(a.windows(2).filter(|w| w[0] == "--instantiate").map(|w| w[1]).eq([ia, ib]));
    let u = r#"{"status":"unsupported","unsupported":[{"path":"p","reason":"r"}]}"#;
    let c = r#"{"status":"compiler_failed","diagnostics":["bad"]}"#;
    for (code, msg, err, rc, st, sub) in [
        (1, "", "cap-boom", 2, "tool_failed", "cap-boom"),
        (1, r#"{"status":"weird"}"#, "", 2, "tool_failed", "weird"),
        (1, u, "", 1, "unsupported", "unsupported"),
        (1, c, "", 2, "compiler_failed", "compiler_failed"),
        (0, ok, "", 2, "tool_failed", "No such file or directory"),
    ] {
        e.chk(Route::Direct, &["--select", "id"], "", (code, msg, err), (rc, st, sub));
    }
    assert!(!e.0.path().join("lean.ran").exists());
}

#[cfg(unix)]
#[test]
fn capture_manifest_schema_config_and_source_binding_rejections() {
    let e = Cap::new();
    let sc = r#"{"kind":"selected_unit","roots":["id"]}"#;
    let diff = "capture differs from the requested compilation or scope";
    let (sel, ok) = (&["--select", "id"], (0, r#"{"status":"captured"}"#, ""));
    let bad = |b: &str, m: &str| e.chk(Route::Direct, sel, b, ok, (2, "tool_failed", m));
    let (su, sd) = (r#"{"path":"other.rs","sha256":"00"}"#, r#"{"path":"lib.rs","sha256":"00"}"#);
    for (s, ok_c, m, sc_i, src, msg) in [
        (4, true, 1, sc, "", "unexpected capture schema or compiler"),
        (5, false, 1, sc, "", "unexpected capture schema or compiler"),
        (5, true, 3, sc, "", "unsupported captured MIR profile version 3"),
        (5, true, 1, r#"{"kind":"selected_unit","roots":["other"]}"#, "", diff),
        (5, true, 1, sc, su, "compiler read an undeclared source"),
        (5, true, 1, sc, sd, "compiler read different source bytes"),
    ] {
        bad(&Cap::json(s, ok_c, m, "", sc_i, src), msg);
    }
    for cfg in r#""crate_name":"wrong"|"crate_type":"bin"|"panic":"abort"|"overflow_checks":true|"target":"aarch64-unknown-linux-gnu"|"edition":"2021"|"cfg":["x"]|"env":{"K":"V"}"#.split('|') {
        bad(&Cap::json(5, true, 1, &format!(",{cfg}"), sc, ""), diff);
    }
    assert!(!e.0.path().join("lean.ran").exists());
}
