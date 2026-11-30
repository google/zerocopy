// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Cargo-mode verification of `std` and `#![no_std] #![no_main]` binaries.

use super::*;

#[path = "cargo_binaries/nostd_nomain.rs"]
mod nostd_nomain;

#[test]
fn cargo_shortcut_verifies_std_and_nostd_nomain_binaries() {
    let staged = new_workspace("anneal-cargo-bins-").stage().unwrap();
    let work = staged.work_dir();

    // 1. Standard library binary (`fn main() {}`) verified whole-crate.
    let unit_lean = work.join("unit-lean");
    fs::create_dir_all(&unit_lean).unwrap();
    fs::write(
        unit_lean.join("Spec.lean"),
        lean_source(
            "import Trusted.MirSemantics",
            "open Trusted.MirSemantics\nnamespace Spec\n\
             def specs : Specs := { safety := fun _ _ => True, property := fun _ => True }\n\
             end Spec",
        ),
    )
    .unwrap();
    fs::write(
        unit_lean.join("Proof.lean"),
        lean_source(
            "import Expected\nimport Anneal.MirWp.Execution",
            "open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp\nnamespace Proof\n\
             theorem verify : Expected.claim := by\n  \
               refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, trivial⟩\n  \
               intro id body found\n  \
               cases id with\n  \
               | zero =>\n    \
                 injection found with hEq\n    \
                 subst hEq\n    \
                 refine bodyVerified_of_safe rfl rfl (fun args valid _ => ?_)\n    \
                 cases args with\n    \
                 | nil =>\n      \
                   have hRun : Runs Captured.body_0 4 [] .unit := rfl\n      \
                   exact (run_initial_success hRun).1\n    \
                 | cons _ _ => cases valid\n  \
               | succ _ => cases found\n\
             end Proof",
        ),
    )
    .unwrap();

    let std_pkg = work.join("std-bin");
    fs::create_dir_all(std_pkg.join("src")).unwrap();
    fs::write(
        std_pkg.join("Cargo.toml"),
        "[package]\nname = \"std-bin\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(std_pkg.join("src/main.rs"), "fn main() {}\n").unwrap();
    let std_manifest = std_pkg.join("Cargo.toml");
    let std_inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            std_manifest.as_os_str(),
            OsStr::new("--proof-dir"),
            unit_lean.as_os_str(),
        ]),
    );
    let std_res = run_verify_inv(&staged, &std_inv);
    let std_ok = expect_verified(&std_res, "crate_verified", true);
    assert_eq!(std_ok.configuration["crate_type"], "bin");
    assert_eq!(std_ok.configuration["panic"], "unwind");

    nostd_nomain::assert_nostd_nomain_binary_scenarios(&staged, work);
}
