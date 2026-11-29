// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end tests of `cargo-anneal-obligations`, including a ledger over the
//! real `zerocopy` proof units and inline specifications.
//!
//! This file holds the shared helpers; the modules under `cli/` hold the
//! synthetic and real-`zerocopy` CLI tests.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

use serde_json::{json, Value};

#[path = "cli/ratchet.rs"]
mod ratchet;
#[path = "cli/synthetic_inputs.rs"]
mod synthetic_inputs;
#[path = "cli/zerocopy_instantiations.rs"]
mod zerocopy_instantiations;
#[path = "cli/zerocopy_ledger.rs"]
mod zerocopy_ledger;
#[path = "cli/zerocopy_must_use.rs"]
mod zerocopy_must_use;

/// A scratch directory removed on drop.
struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Scratch {
        let dir =
            std::env::temp_dir().join(format!("anneal-obligations-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Scratch(dir)
    }

    fn write(&self, name: &str, value: &Value) -> PathBuf {
        let path = self.0.join(name);
        fs::write(&path, serde_json::to_string_pretty(value).unwrap()).unwrap();
        path
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run<I, S>(args: I) -> Output
where
    I: IntoIterator<Item = S>,
    S: AsRef<std::ffi::OsStr>,
{
    Command::new(env!("CARGO_BIN_EXE_cargo-anneal-obligations")).args(args).output().unwrap()
}

fn stdout(out: &Output) -> String {
    String::from_utf8(out.stdout.clone()).unwrap()
}

fn stderr(out: &Output) -> String {
    String::from_utf8(out.stderr.clone()).unwrap()
}

/// A verified selected-unit receipt for crate `demo` that selects `a` out of
/// functions `a` and `b`.
fn receipt() -> Value {
    json!({
        "schema_version": 3,
        "status": "selected_unit_verified",
        "taint_reasons": [],
        "experimental": true,
        "spec_warnings": [],
        "scope": {"kind": "selected_unit", "roots": ["a"]},
        "configuration": {"crate_name": "demo"},
        "correspondence_provenance": {"schema_version": 1},
        "census": [
            {"def_id": 1, "path": "a", "kind": "Fn", "has_body": true,
             "selected": true, "required": true},
            {"def_id": 2, "path": "b", "kind": "Fn", "has_body": true,
             "selected": false, "required": true},
        ],
        "selected": [{"def_id": 1, "path": "a", "body_index": 0}],
        "audit": {
            "canonicalRoot": "Trusted.MirSemantics.UnitTheorem",
            "axioms": ["propext"],
            "sorryDeclarations": [],
            "replay": true,
            "exactType": true,
        },
    })
}

fn request(roots: &[&str]) -> Value {
    json!({
        "schema_version": 1,
        "compilation": {"crate_name": "demo"},
        "scope": {"kind": "selected_unit", "roots": roots},
    })
}

/// The `zerocopy` crate root.
fn zerocopy() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../../zerocopy")
}
