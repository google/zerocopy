// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end verification regressions for bundled `Anneal.AiPcc`.
//!
//! Exercises real `cargo-anneal verify` with `anneal-rustc-capture` and the
//! pinned Lean toolchain proving:
//! 1. Verbatim `zerocopy/src/` `<usize as PointerMetadata>::from_elem_count`
//!    and `<usize as PointerMetadata>::to_elem_count` using bundled
//!    `import Anneal.AiPcc.MirPcc`
//!    (`AutoProve.bodyVerified_of_autoVerifyAcyclic`) with zero manual WP
//!    stepping, emitting an untainted Receipt v3.
//! 2. A real signed-integer (`i8`, `i32`, `isize`) crate covering signed
//!    comparisons, arithmetic, unary negation/not, bitwise ops, shifts, and
//!    signed-to-unsigned casts using bundled `import Anneal.AiPcc.MirPcc`
//!    with zero manual WP stepping, emitting an untainted Receipt v3.

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

use serde_json::{json, Value};
use tempfile::TempDir;

#[path = "aipcc_e2e/signed_crate.rs"]
mod signed_crate;
#[path = "aipcc_e2e/spec_proof.rs"]
mod spec_proof;
#[path = "aipcc_e2e/zerocopy.rs"]
mod zerocopy;

use self::spec_proof::*;

struct Tools {
    cli: PathBuf,
    capture: PathBuf,
    lean: PathBuf,
    sysroot: PathBuf,
}

impl Tools {
    fn discover() -> Self {
        let install_root = override_path("ANNEAL_TEST_INSTALL_ROOT");
        let cli = first_override(&["ANNEAL_CLI"])
            .unwrap_or_else(|| PathBuf::from(env!("CARGO_BIN_EXE_cargo-anneal-test-bin")));
        let cli = required_file(cli, "cargo-anneal", "ANNEAL_CLI");
        let capture = first_override(&["ANNEAL_CAPTURE"])
            .or_else(|| {
                ["anneal-rustc-capture", "anneal-rustc-capture-test-bin"]
                    .into_iter()
                    .map(|name| cli.with_file_name(name))
                    .find(|sibling| sibling.is_file())
            })
            .or_else(|| install_root.as_ref().map(|root| root.join("bin/anneal-rustc-capture")))
            .unwrap_or_else(|| cli.with_file_name("anneal-rustc-capture"));
        let capture = required_file(
            capture,
            "anneal-rustc-capture; build it before running this test",
            "ANNEAL_CAPTURE",
        );
        let lean = first_override(&["ANNEAL_LEAN"])
            .or_else(|| install_root.as_ref().map(|root| root.join("lean/bin/lean")))
            .unwrap_or_else(cargo_anneal::default_lean_path);
        let lean = required_file(lean, "the pinned Lean executable", "ANNEAL_LEAN");
        let sysroot = first_override(&["ANNEAL_SYSROOT", "ANNEAL_TEST_RUST_SYSROOT"])
            .or_else(|| install_root.as_ref().map(|root| root.join("rust")))
            .unwrap_or_else(|| {
                let output = Command::new("rustup")
                    .args(["run", "nightly-2026-05-31", "rustc", "--print", "sysroot"])
                    .output()
                    .expect("install the pinned compiler or set ANNEAL_SYSROOT");
                assert!(
                    output.status.success(),
                    "cannot find the pinned compiler sysroot; set ANNEAL_SYSROOT:\n{}",
                    String::from_utf8_lossy(&output.stderr)
                );
                PathBuf::from(
                    String::from_utf8(output.stdout).expect("rustc sysroot must be UTF-8").trim(),
                )
            });
        assert!(
            sysroot.join("lib").is_dir(),
            "missing compiler sysroot {}; set ANNEAL_SYSROOT",
            sysroot.display()
        );
        let sysroot = fs::canonicalize(sysroot).expect("resolve test sysroot path");
        Self { cli, capture, lean, sysroot }
    }

    fn verify_command(&self) -> Command {
        let mut command = Command::new(&self.cli);
        command
            .arg("verify")
            .args(["--format", "json"])
            .arg("--capture")
            .arg(&self.capture)
            .arg("--lean")
            .arg(&self.lean)
            .arg("--sysroot")
            .arg(&self.sysroot);
        command
    }
}

fn override_path(name: &str) -> Option<PathBuf> {
    std::env::var_os(name).filter(|value| !value.is_empty()).map(PathBuf::from)
}

fn first_override(names: &[&str]) -> Option<PathBuf> {
    names.iter().find_map(|name| override_path(name))
}

fn required_file(path: PathBuf, what: &str, variable: &str) -> PathBuf {
    assert!(path.is_file(), "missing {what} at {}; set {variable}", path.display());
    fs::canonicalize(path).expect("resolve test tool path")
}

fn run_request(tools: &Tools, dir: &Path, name: &str, request: &Value) -> (Value, Output) {
    let req_path = dir.join(format!("{name}.json"));
    fs::write(&req_path, serde_json::to_vec_pretty(request).unwrap()).unwrap();
    let artifacts = dir.join(format!("artifacts-{name}"));
    let output = tools
        .verify_command()
        .current_dir(dir)
        .arg("--request")
        .arg(&req_path)
        .arg("--artifacts")
        .arg(&artifacts)
        .output()
        .unwrap_or_else(|e| panic!("failed to run {name}: {e}"));
    let value = serde_json::from_slice(&output.stdout).unwrap_or_else(|e| {
        panic!(
            "{name} did not emit JSON receipt: {e}\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    (value, output)
}

fn assert_untainted_receipt(name: &str, value: &Value, output: &Output, expected_status: &str) {
    assert_eq!(
        output.status.code(),
        Some(0),
        "{name} failed unexpectedly:\n{value}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(value["schema_version"], 3, "{name}: {value}");
    assert!(value.get("tainted").is_none(), "{name}: {value}");
    if let Some(reasons) = value.get("taint_reasons") {
        assert_eq!(reasons, &json!([]), "{name}: {value}");
    }
    assert_eq!(value["status"], expected_status, "{name}: {value}");
    assert_eq!(value["audit"]["exactType"], true, "{name}: {value}");
    assert_eq!(value["audit"]["replay"], true, "{name}: {value}");
    let axioms = value["audit"]["axioms"]
        .as_array()
        .unwrap_or_else(|| panic!("{name}: missing axioms array: {value}"));
    for ax in axioms {
        let ax_str = ax.as_str().unwrap_or_default();
        assert!(
            matches!(ax_str, "propext" | "Classical.choice" | "Quot.sound"),
            "{name}: unexpected axiom {ax_str:?} in {value}"
        );
    }
}

#[cfg(test)]
mod tests {
    use std::{ffi::OsStr, panic::catch_unwind};

    use super::*;

    fn dummy_tools(cli: PathBuf) -> Tools {
        Tools { cli, capture: "/c".into(), lean: "/l".into(), sysroot: "/s".into() }
    }

    fn clean_receipt() -> Value {
        json!({
            "schema_version": 3, "taint_reasons": [], "status": "Verified",
            "audit": {
                "exactType": true, "replay": true,
                "axioms": ["propext", "Classical.choice", "Quot.sound"]
            }
        })
    }

    #[test]
    fn override_and_required_file_resolve_or_panic() {
        let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        assert_eq!(override_path("CARGO_MANIFEST_DIR").as_ref(), Some(&manifest));
        assert_eq!(override_path("ANNEAL_AIPCC_E2E_UNSET_VAR"), None);
        assert_eq!(
            first_override(&["ANNEAL_AIPCC_E2E_UNSET_VAR", "CARGO_MANIFEST_DIR"]),
            Some(manifest)
        );
        assert_eq!(first_override(&["ANNEAL_AIPCC_E2E_UNSET_VAR"]), None);

        let tmp = TempDir::new().expect("tempdir");
        fs::create_dir(tmp.path().join("sub")).expect("create sub");
        let file = tmp.path().join("tool.bin");
        fs::write(&file, b"ok").expect("write file");
        let canon = fs::canonicalize(&file).expect("canonicalize file");
        assert_eq!(required_file(tmp.path().join("sub/../tool.bin"), "tool", "VAR"), canon);
        assert!(catch_unwind(|| required_file(tmp.path().join("missing"), "tool", "V")).is_err());
        assert!(catch_unwind(|| required_file(tmp.path().join("sub"), "dir", "V")).is_err());
    }

    #[test]
    fn verify_command_sets_expected_program_and_flags() {
        let cmd = dummy_tools("/b/cli".into()).verify_command();
        assert_eq!(cmd.get_program(), Path::new("/b/cli"));
        let args: Vec<&OsStr> = cmd.get_args().collect();
        let expected =
            ["verify", "--format", "json", "--capture", "/c", "--lean", "/l", "--sysroot", "/s"];
        assert_eq!(args, expected);
    }

    #[cfg(unix)]
    #[test]
    fn assert_untainted_receipt_accepts_clean_and_rejects_mutations() {
        use std::os::unix::process::ExitStatusExt;
        let output_with = |raw: i32| Output {
            status: std::process::ExitStatus::from_raw(raw),
            stdout: Vec::new(),
            stderr: Vec::new(),
        };
        let ok_out = output_with(0);
        assert_untainted_receipt("ok", &clean_receipt(), &ok_out, "Verified");
        let mut minimal = clean_receipt();
        minimal.as_object_mut().unwrap().remove("taint_reasons");
        minimal["audit"]["axioms"] = json!([]);
        assert_untainted_receipt("minimal", &minimal, &ok_out, "Verified");

        let rejects = |v, out: &Output| {
            catch_unwind(|| assert_untainted_receipt("mut", &v, out, "Verified")).is_err()
        };
        assert!(rejects(clean_receipt(), &output_with(1 << 8)));
        assert!(rejects(clean_receipt(), &output_with(9)));
        let mutators: [fn(&mut Value); 8] = [
            |v| v["schema_version"] = json!(2),
            |v| v["tainted"] = json!(true),
            |v| v["taint_reasons"] = json!(["unpinned"]),
            |v| v["status"] = json!("Failed"),
            |v| v["audit"]["exactType"] = json!(false),
            |v| v["audit"]["replay"] = json!(false),
            |v| v["audit"]["axioms"] = json!(["propext", "Lean.ofReduceBool"]),
            |v| v["audit"]["axioms"] = json!("bad"),
        ];
        for mutate in mutators {
            let mut mutated = clean_receipt();
            mutate(&mut mutated);
            assert!(rejects(mutated, &ok_out));
        }
    }
}
