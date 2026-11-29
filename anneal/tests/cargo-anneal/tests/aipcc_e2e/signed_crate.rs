// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Bundled `Anneal.AiPcc` regression on a synthetic signed-integer crate.

use super::*;

const SIGNED_CRATE_LIB: &str = r#"#![no_std]

pub fn signed_branch_arith(x: i32) -> i32 {
    if x >= -100 {
        if x <= 100 {
            let y = (x + 10) - 5;
            let z = (y ^ !x) * 3;
            -z
        } else {
            100
        }
    } else {
        -100
    }
}

pub fn signed_isize_casts(x: isize, y: i8) -> usize {
    let shifted = (x << (y & 7)) >> 1;
    ((shifted + 1) as usize) ^ ((y as isize) as usize)
}
"#;

/// Proves a signed-integer (`i8`, `i32`, `isize`) crate end-to-end via bundled
/// `Anneal.AiPcc.MirPcc` with zero manual WP stepping.
#[test]
fn verifies_signed_integer_crate_via_bundled_aipcc() {
    let tools = Tools::discover();
    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();
    fs::write(rust_dir.join("lib.rs"), SIGNED_CRATE_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), AIPCC_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), AIPCC_TWO_BODY_PROOF).unwrap();

    let request = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": rust_dir.to_str().unwrap(),
            "crate_root": "lib.rs",
            "crate_name": "signed_aipcc_demo",
            "edition": "2021",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": [],
            "source_files": ["lib.rs"]
        },
        "scope": {"kind": "crate"},
        "proof": {
            "source_root": lean_dir.to_str().unwrap(),
            "specification": "Spec.specs",
            "theorem": "Proof.verify",
            "sources": [
                {"module": "Spec", "path": "Spec.lean", "role": "specification"},
                {"module": "Proof", "path": "Proof.lean", "role": "proof"}
            ]
        }
    });

    let (value, output) = run_request(&tools, dir.path(), "signed-aipcc-ok", &request);
    assert_untainted_receipt("signed-aipcc-ok", &value, &output, "crate_verified");
}
