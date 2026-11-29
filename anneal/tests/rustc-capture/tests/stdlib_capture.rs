// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Check the opt-in `--stdlib-crate` capture capability and the diagnostic
//! handling of imported standard-library sources.

#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::{
    path::{Path, PathBuf},
    process::{Command, Output},
};

use serde_json::Value;

#[path = "stdlib_capture/capability.rs"]
mod capability;
#[path = "stdlib_capture/sysroot_staging.rs"]
mod sysroot_staging;

fn sysroot() -> PathBuf {
    anneal_testkit::default_rust_sysroot().expect("resolve pinned compiler sysroot")
}

/// A self-contained `#![no_core]` crate that defines its own language items.
const NO_CORE: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#[lang = "pointee_sized"]
pub trait PointeeSized {}
#[lang = "meta_sized"]
pub trait MetaSized: PointeeSized {}
#[lang = "sized"]
pub trait Sized: MetaSized {}
#[lang = "copy"]
pub trait Copy {}
impl Copy for u8 {}
pub fn selected(x: u8) -> u8 { x }
"#;

struct Fixture {
    directory: tempfile::TempDir,
    root: PathBuf,
    sources: Vec<PathBuf>,
    outputs: usize,
}

impl Fixture {
    fn new(source: &str) -> Self {
        let directory = tempfile::tempdir().expect("create capture fixture");
        let root = directory.path().canonicalize().unwrap().join("src/lib.rs");
        std::fs::create_dir_all(root.parent().unwrap()).unwrap();
        std::fs::write(&root, source).unwrap();
        Self { directory, sources: vec![root.clone()], root, outputs: 0 }
    }

    /// Run a selected-root capture into a fresh output directory, returning
    /// the process output and that directory.
    fn capture(&mut self, crate_name: &str, extra: &[&str]) -> (Output, PathBuf) {
        self.outputs += 1;
        let output_dir = self.directory.path().join(format!("output-{}", self.outputs));
        let mut command = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"));
        command
            .current_dir(self.directory.path())
            .arg("capture")
            .arg("--crate-root")
            .arg(&self.root)
            .arg(format!("--crate-name={crate_name}"))
            .arg("--target=x86_64-unknown-linux-gnu")
            .arg("--out-dir")
            .arg(&output_dir)
            .arg("--sysroot")
            .arg(sysroot())
            .args(extra);
        for source in &self.sources {
            command.arg("--source-file").arg(source);
        }
        (command.output().expect("run capture"), output_dir)
    }
}

fn status(output: &Output) -> Value {
    serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|e| panic!("typed capture returns one JSON status ({e}): {output:?}"))
}

fn manifest(output_dir: &Path) -> Value {
    serde_json::from_slice(&std::fs::read(output_dir.join("capture.json")).unwrap()).unwrap()
}

fn assert_refused(output: &Output, output_dir: &Path, status_kind: &str, needle: &str) {
    assert_eq!(status(output)["status"], status_kind, "{output:?}");
    assert!(String::from_utf8_lossy(&output.stdout).contains(needle), "{output:?}");
    assert!(std::fs::symlink_metadata(output_dir.join("capture.json")).is_err());
}

fn synthetic_output(raw_status: i32, stdout: &[u8]) -> Output {
    use std::os::unix::process::ExitStatusExt;
    Output {
        status: std::process::ExitStatus::from_raw(raw_status),
        stdout: stdout.to_vec(),
        stderr: Vec::new(),
    }
}

#[test]
fn fixture_new_stages_lib_rs_and_manifest_reads_capture_json() {
    let fixture = Fixture::new(NO_CORE);
    let canon_root = fixture.directory.path().canonicalize().unwrap().join("src/lib.rs");
    assert_eq!(fixture.root, canon_root);
    assert_eq!(fixture.sources, vec![canon_root]);
    assert_eq!(fixture.outputs, 0);
    assert_eq!(std::fs::read_to_string(&fixture.root).unwrap(), NO_CORE);
    assert!(NO_CORE.contains("pub fn selected"));
    assert!(sysroot().is_dir());

    std::fs::write(fixture.directory.path().join("capture.json"), r#"{"status":"ok","id":7}"#)
        .unwrap();
    let parsed = manifest(fixture.directory.path());
    assert_eq!(parsed["status"], "ok");
    assert_eq!(parsed["id"], 7);
}

#[test]
fn status_and_assert_refused_accept_matching_refusal_without_manifest() {
    let tmp = tempfile::tempdir().unwrap();
    let out = synthetic_output(256, br#"{"status":"unsupported","reason":"div_u8 rejected"}"#);
    assert_eq!(status(&out)["reason"], "div_u8 rejected");
    assert_refused(&out, tmp.path(), "unsupported", "div_u8 rejected");
}

#[test]
fn assert_refused_panics_on_bad_json_wrong_status_missing_needle_or_manifest() {
    use std::panic::{AssertUnwindSafe, catch_unwind};
    let tmp = tempfile::tempdir().unwrap();
    let bad_json = synthetic_output(256, b"not-json");
    assert!(catch_unwind(AssertUnwindSafe(|| status(&bad_json))).is_err());

    let ok_out = synthetic_output(256, br#"{"status":"unsupported","reason":"bad body"}"#);
    assert!(
        catch_unwind(AssertUnwindSafe(|| assert_refused(&ok_out, tmp.path(), "error", "bad")))
            .is_err()
    );
    assert!(
        catch_unwind(AssertUnwindSafe(|| assert_refused(
            &ok_out,
            tmp.path(),
            "unsupported",
            "other"
        )))
        .is_err()
    );

    let dangling = tmp.path().join("capture.json");
    std::os::unix::fs::symlink(tmp.path().join("missing-target"), &dangling).unwrap();
    assert!(
        catch_unwind(AssertUnwindSafe(|| assert_refused(
            &ok_out,
            tmp.path(),
            "unsupported",
            "bad"
        )))
        .is_err()
    );
}
