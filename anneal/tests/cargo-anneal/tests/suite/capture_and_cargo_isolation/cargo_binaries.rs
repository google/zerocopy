// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Cargo-mode verification of `std` and `#![no_std] #![no_main]` binaries.

use super::*;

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

    // 2. `#![no_std] #![no_main]` binary with `_start -> !` and
    //    `zx_process_exit(1) -> !`.
    let nostd_src = br#"#![no_std]
#![no_main]

use core::panic::PanicInfo;

unsafe extern "C" {
    fn zx_process_exit(code: i32) -> !;
}

#[panic_handler]
fn panic(_info: &PanicInfo<'_>) -> ! {
    unsafe { zx_process_exit(2) }
}

#[unsafe(no_mangle)]
pub extern "C" fn _start() -> ! {
    unsafe { zx_process_exit(0) }
}

/// # Safety
/// `ok` must be `true`; otherwise `zx_process_exit(1)` diverges.
pub unsafe fn guarded_exit(ok: bool) -> bool {
    if ok {
        true
    } else {
        unsafe { zx_process_exit(1) }
    }
}
"#;
    let nostd_pkg = work.join("nostd-bin");
    fs::create_dir_all(nostd_pkg.join("src")).unwrap();
    fs::write(
        nostd_pkg.join("Cargo.toml"),
        "[package]\nname = \"nostd-bin\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(nostd_pkg.join("src/main.rs"), nostd_src).unwrap();

    let nostd_lean = work.join("nostd-lean");
    fs::create_dir_all(&nostd_lean).unwrap();
    fs::write(
        nostd_lean.join("Spec.lean"),
        lean_source(
            "import Trusted.MirSemantics",
            "open Trusted.MirAst Trusted.MirSemantics\nnamespace Spec\n\
             def specs : Specs := { safety := fun _ args => args = [.bool true], property := fun _ => True }\n\
             end Spec",
        ),
    )
    .unwrap();
    fs::write(
        nostd_lean.join("Proof.lean"),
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
                 refine bodyVerified_of_safe rfl rfl (fun args _ req => ?_)\n    \
                 have hArg : args = [.bool true] := req rfl\n    \
                 subst hArg\n    \
                 have hRun : Runs Captured.body_0 8 [.bool true] (.bool true) := rfl\n    \
                 exact (run_initial_success hRun).1\n  \
               | succ _ => cases found\n\
             end Proof",
        ),
    )
    .unwrap();

    let nostd_manifest = nostd_pkg.join("Cargo.toml");

    // 2a. Passing run (`--panic abort --select guarded_exit`).
    let ok_inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            nostd_manifest.as_os_str(),
            OsStr::new("--proof-dir"),
            nostd_lean.as_os_str(),
            OsStr::new("--panic"),
            OsStr::new("abort"),
            OsStr::new("--select"),
            OsStr::new("guarded_exit"),
        ]),
    );
    let ok_res = run_verify_inv(&staged, &ok_inv);
    let ok_rec = expect_verified(&ok_res, "selected_unit_verified", true);
    assert_eq!(ok_rec.configuration["crate_name"], "nostd_bin");
    assert_eq!(ok_rec.configuration["crate_type"], "bin");
    assert_eq!(ok_rec.configuration["panic"], "abort");
    assert!(ok_rec.taint_reasons.is_empty());
    assert!(
        !ok_rec.assumptions.iter().any(|a| a.contains("as .aborted")),
        "local #[panic_handler] receipt must not claim .aborted modeling: {:?}",
        ok_rec.assumptions
    );

    // 2b. Default `--panic unwind` fails compilation on `#![no_std]` binary.
    let no_panic_inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            nostd_manifest.as_os_str(),
            OsStr::new("--proof-dir"),
            nostd_lean.as_os_str(),
            OsStr::new("--select"),
            OsStr::new("guarded_exit"),
        ]),
    );
    let no_panic_res = run_verify_inv(&staged, &no_panic_inv);
    expect_failed(&no_panic_res, 2, "compiler_failed", Some("capture"), "rustc rejected");
    let no_panic_stderr = String::from_utf8_lossy(&no_panic_res.process.stderr);
    assert!(
        no_panic_stderr.contains("unwinding panics are not supported without std"),
        "expected missing std unwind diagnostic on stderr:\n{no_panic_stderr}"
    );

    // 2c. Whole-crate scope without `--select` fails closed at capture.
    let whole_inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            nostd_manifest.as_os_str(),
            OsStr::new("--proof-dir"),
            nostd_lean.as_os_str(),
            OsStr::new("--panic"),
            OsStr::new("abort"),
        ]),
    );
    let whole_res = run_verify_inv(&staged, &whole_inv);
    expect_failed(&whole_res, 1, "unsupported", Some("capture"), "unsupported");

    // 2d. Weakening Spec to permit `guarded_exit(false)` reaches
    //     `zx_process_exit(1)` (`.unsupported` -> fault) and fails audit.
    fs::write(
        nostd_lean.join("Spec.lean"),
        lean_source(
            "import Trusted.MirSemantics",
            "open Trusted.MirAst Trusted.MirSemantics\nnamespace Spec\n\
             def specs : Specs := { safety := fun _ _ => True, property := fun _ => True }\n\
             end Spec",
        ),
    )
    .unwrap();
    fs::write(
        nostd_lean.join("Proof.lean"),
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
                 refine bodyVerified_of_safe rfl rfl (fun args _ _ => ?_)\n    \
                 have hRun : Runs Captured.body_0 8 [.bool false] (.bool false) := rfl\n    \
                 exact (run_initial_success hRun).1\n  \
               | succ _ => cases found\n\
             end Proof",
        ),
    )
    .unwrap();
    let weak_res = run_verify_inv(&staged, &ok_inv);
    expect_failed(&weak_res, 1, "proof_failed", Some("audit"), "Proof.lean");
}
