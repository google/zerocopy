// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Per-case capture and scalar-spec runners and their placeholder Lean
//! modules.

use super::*;

const DUMMY_SPEC_LEAN: &str = "\
-- Copyright 2026 The Fuchsia Authors
-- Licensed under the Apache License v2.0 / MIT / BSD-3-Clause.

prelude
import Trusted.MirSemantics

namespace Spec

def specs : Trusted.MirSemantics.Specs := {}

end Spec
";

const DUMMY_PROOF_LEAN: &str = "\
-- Copyright 2026 The Fuchsia Authors
-- Licensed under the Apache License v2.0 / MIT / BSD-3-Clause.

prelude
import Expected

namespace Proof

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, trivial⟩
  intro _ _ found
  cases found

end Proof
";

pub(super) fn run_capture_case(case: &FixtureCase) -> CaseExpectationResult {
    let mut builder = new_workspace(&format!("cap-{}", case.name));
    builder
        .write_work_file(
            "Cargo.toml",
            b"[package]\nname = \"fixture\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .expect("write Cargo.toml");
    builder.write_work_file("src/lib.rs", case.source.as_bytes()).expect("write src/lib.rs");
    builder.write_work_file("Spec.lean", DUMMY_SPEC_LEAN.as_bytes()).expect("write Spec.lean");
    builder.write_work_file("Proof.lean", DUMMY_PROOF_LEAN.as_bytes()).expect("write Proof.lean");
    let staged = builder.stage().expect("stage capture workspace");

    let lib_path = staged.work_dir().join("src/lib.rs");
    let spec_arg = format!("Spec={}", staged.work_dir().join("Spec.lean").display());
    let proof_arg = format!("Proof={}", staged.work_dir().join("Proof.lean").display());
    let needs_art = !case.mir_contains.is_empty() || !case.mir_not_contains.is_empty();
    let art_dir = staged.work_dir().join("artifacts");

    let mut args = vec!["rustc".to_owned(), lib_path.display().to_string()];
    args.extend([
        "--crate-name".to_owned(),
        "fixture".to_owned(),
        "--spec-file".to_owned(),
        spec_arg,
        "--proof-file".to_owned(),
        proof_arg,
    ]);
    if needs_art {
        args.push("--artifacts".to_owned());
        args.push(art_dir.display().to_string());
    }
    let arg_refs: Vec<&str> = args.iter().map(String::as_str).collect();
    let run = run_verify_strs(&staged, &arg_refs);
    let result = translate_verify_run(&run, &[], needs_art.then_some(art_dir.as_path()));
    finish_corpora_workspace(staged, result)
}

pub(super) fn run_scalar_spec_case(case_dir: &Path, case: &FixtureCase) -> CaseExpectationResult {
    let spec_src = fs::read_to_string(case_dir.join("Spec.lean"))
        .unwrap_or_else(|e| panic!("read {}/Spec.lean: {e}", case_dir.display()));
    let proof_src = fs::read_to_string(case_dir.join("Proof.lean"))
        .unwrap_or_else(|e| panic!("read {}/Proof.lean: {e}", case_dir.display()));
    let proof_ranges = extract_proof_line_ranges(&proof_src);

    let mut builder = new_workspace(&format!("spec-{}", case.name));
    builder.write_work_file("lib.rs", case.source.as_bytes()).expect("write lib.rs");
    builder.write_work_file("Spec.lean", spec_src.as_bytes()).expect("write Spec.lean");
    builder.write_work_file("Proof.lean", proof_src.as_bytes()).expect("write Proof.lean");
    let staged = builder.stage().expect("stage scalar spec workspace");

    let lib_path = staged.work_dir().join("lib.rs");
    let spec_arg = format!("Spec={}", staged.work_dir().join("Spec.lean").display());
    let proof_arg = format!("Proof={}", staged.work_dir().join("Proof.lean").display());
    let needs_art = !case.mir_contains.is_empty() || !case.mir_not_contains.is_empty();
    let art_dir = staged.work_dir().join("artifacts");

    let mut args = vec!["rustc".to_owned(), lib_path.display().to_string()];
    args.extend([
        "--crate-name".to_owned(),
        "fixture".to_owned(),
        "--spec-file".to_owned(),
        spec_arg,
        "--proof-file".to_owned(),
        proof_arg,
    ]);
    if needs_art {
        args.push("--artifacts".to_owned());
        args.push(art_dir.display().to_string());
    }
    let arg_refs: Vec<&str> = args.iter().map(String::as_str).collect();
    let run = run_verify_strs(&staged, &arg_refs);
    let result =
        translate_verify_run(&run, &proof_ranges, needs_art.then_some(art_dir.as_path()));
    finish_corpora_workspace(staged, result)
}
