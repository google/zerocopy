// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pass 1 replay, trust tiers, and root reachability of the C11 and C++20
//! operational semantics (`Trusted.CppAst`, `Trusted.CppSemantics`) and their
//! untrusted proof theory (`Anneal.CppEquiv`).

use super::*;

/// The `candidate:refinement` modules defining the C11 and C++20 AST and
/// operational semantics.
const CPP_TRUSTED_MODULES: [&str; 6] = [
    "Trusted.CppAst",
    "Trusted.CppSemantics",
    "Trusted.CppSemantics.Eval",
    "Trusted.CppSemantics.Memory",
    "Trusted.CppSemantics.State",
    "Trusted.CppSemantics.Step",
];

/// Maps a `Trusted.*` or `Anneal.*` module name to its repository-relative
/// source path; returns `None` for toolchain modules such as `Init.*`.
fn repo_module_path(module: &str) -> Option<String> {
    let rel = module.replace('.', "/");
    if module == "Trusted" || module.starts_with("Trusted.") {
        Some(format!("trusted/lean/{rel}.lean"))
    } else if module.starts_with("Anneal.") {
        Some(format!("theory/{rel}.lean"))
    } else {
        None
    }
}

/// Returns the modules named by the `import` commands in the header of
/// `source` (the header ends at the first non-blank, non-comment line that is
/// not a `module`, `prelude`, or `import` command).
fn header_imports(source: &str) -> Vec<String> {
    let mut imports = Vec::new();
    for line in source.lines().map(str::trim) {
        if line.is_empty() || line.starts_with("--") || line == "module" || line == "prelude" {
            continue;
        }
        match line.strip_prefix("public import ").or_else(|| line.strip_prefix("import ")) {
            Some(target) => imports.push(target.trim().to_string()),
            None => break,
        }
    }
    imports
}

/// Copies the transitive `Trusted.*` / `Anneal.*` import closure of `roots`
/// from `checkout` into `dst`, preserving repository-relative paths.
fn copy_import_closure(checkout: &Path, dst: &Path, roots: &[&str]) -> BTreeSet<String> {
    let mut seen = BTreeSet::new();
    let mut queue: VecDeque<String> = roots.iter().map(|r| r.to_string()).collect();
    while let Some(module) = queue.pop_front() {
        let Some(rel) = repo_module_path(&module) else { continue };
        if !seen.insert(module.clone()) {
            continue;
        }
        let src = fs::read_to_string(checkout.join(&rel))
            .unwrap_or_else(|e| panic!("read {rel} for {module}: {e}"));
        let out = dst.join(&rel);
        fs::create_dir_all(out.parent().unwrap()).unwrap();
        fs::write(&out, &src).unwrap();
        queue.extend(header_imports(&src));
    }
    seen
}

/// Verifies that the six `Trusted.Cpp*` modules (`candidate:refinement`)
/// compile, pass `"preflight"` and Pass-1 kernel replay onto
/// `foundation-lock.json` together with their untrusted `Anneal.CppEquiv`
/// proofs, emit no `partial` / `._unsafe_rec` constants, keep every
/// declaration mechanically reachable from the planned model-pinned root
/// `Trusted.CppSemantics.CppEnvelopeTheorem`, and remain isolated from
/// `vetted` modules.
#[test]
fn trusted_cpp_semantics_pass1_replay_reachability_and_vetted_isolation() {
    replay_reachability::trusted_cpp_semantics_pass1_replay_reachability_and_vetted_isolation();
}

/// Kernel-checked execution canaries in `Anneal.CppEquivCanaries`.
const CPP_CANARIES: [&str; 47] = [
    "Anneal.CppEquivCanaries.canary_isoUB_overflow",
    "Anneal.CppEquivCanaries.canary_wrapv_wraps",
    "Anneal.CppEquivCanaries.canary_dangling_read",
    "Anneal.CppEquivCanaries.canary_live_read",
    "Anneal.CppEquivCanaries.canary_packed_member",
    "Anneal.CppEquivCanaries.canary_unpacked_misaligned",
    "Anneal.CppEquivCanaries.canary_zeroInit_padded",
    "Anneal.CppEquivCanaries.canary_padded_copy_unsupported",
    "Anneal.CppEquivCanaries.canary_bitCast_bool_unsupported",
    "Anneal.CppEquivCanaries.canary_bool_bitfield_padded",
    "Anneal.CppEquivCanaries.canary_const_write",
    "Anneal.CppEquivCanaries.canary_nonconst_write",
    "Anneal.CppEquivCanaries.canary_overlap_copy",
    "Anneal.CppEquivCanaries.canary_disjoint_copy",
    "Anneal.CppEquivCanaries.canary_subobject_oob",
    "Anneal.CppEquivCanaries.canary_subobject_inbounds",
    "Anneal.CppEquivCanaries.canary_ptr_addr_bound",
    "Anneal.CppEquivCanaries.canary_const_zeroInit_write",
    "Anneal.CppEquivCanaries.canary_subobject_rel_unsupported",
    "Anneal.CppEquivCanaries.canary_subobject_rel_same_array",
    "Anneal.CppEquivCanaries.canary_underaligned_alloc_deref",
    "Anneal.CppEquivCanaries.canary_underaligned_stack_ptrcast",
    "Anneal.CppEquivCanaries.canary_bitfield_rmw",
    "Anneal.CppEquivCanaries.canary_bitfield_whole_byte_uninit",
    "Anneal.CppEquivCanaries.canary_bitfield_partial_uninit_unsupported",
    "Anneal.CppEquivCanaries.canary_proj_type_mismatch_unsupported",
    "Anneal.CppEquivCanaries.canary_profile_thread_isolation_gap",
    "Anneal.CppEquivCanaries.canary_scalar_overlap_assign",
    "Anneal.CppEquivCanaries.canary_zst_rejected",
    "Anneal.CppEquivCanaries.canary_char_read_uninit_unsupported",
    "Anneal.CppEquivCanaries.canary_char_read_ptr_unsupported",
    "Anneal.CppEquivCanaries.canary_agg_copy_uninit_unsupported",
    "Anneal.CppEquivCanaries.canary_double_storageLive_stack_unsupported",
    "Anneal.CppEquivCanaries.canary_ptr_lt_null_classification",
    "Anneal.CppEquivCanaries.canary_call_and_ref_param",
    "Anneal.CppEquivCanaries.canary_admission_rejections",
    "Anneal.CppEquivCanaries.canary_body_admit_uninhabited_params_rejected",
    "Anneal.CppEquivCanaries.canary_bitCast_nonnull_ptr_unsupported",
    "Anneal.CppEquivCanaries.canary_addrOf_and_ptrAdd_misaligned_unsupported",
    "Anneal.CppEquivCanaries.canary_ptrcast_narrows_struct_subrange",
    "Anneal.CppEquivCanaries.canary_infinite_loop_not_wellFormed",
    "Anneal.CppEquivCanaries.canary_biTotalEquiv_binds_policy_and_strictAliasing",
    "Anneal.CppEquivCanaries.canary_r3_soundness_closures",
    "Anneal.CppEquivCanaries.canary_r4_nested_array_ptrcast_closures",
    "Anneal.CppEquivCanaries.canary_r5_record_padding_clobber",
    "Anneal.CppEquivCanaries.canary_r6_padded_addrof_and_hygiene",
    "Anneal.CppEquivCanaries.canary_r7_overlap_cast_and_ptrdiff_max",
];

/// Returns a Lean script that, for each `(olean, required)` pair, checks that
/// the module declares every `required` constant and no `partial` or
/// `._unsafe_rec` constant.
fn olean_check_script(oleans: &[(String, Vec<&str>)]) -> String {
    let cases: Vec<String> = oleans
        .iter()
        .map(|(path, required)| {
            let names: Vec<String> = required.iter().map(|n| format!("`{n}")).collect();
            format!("({path:?}, [{}])", names.join(", "))
        })
        .collect();
    format!(
        r#"import Lean
open Lean in
def main : IO Unit := do
  for (path, required) in ([{}] : List (String × List Name)) do
    let (data, _) ← readModuleData (System.FilePath.mk path)
    for n in required do
      unless data.constants.any (fun ci => ci.name == n) do
        throw (IO.userError s!"missing {{n}} in {{path}}")
    for ci in data.constants do
      if ci.isPartial || ci.name.toString.endsWith "._unsafe_rec" then
        throw (IO.userError s!"unexpected partial/_unsafe_rec constant: {{ci.name}}")
    for n in data.extraConstNames do
      if n.toString.endsWith "._unsafe_rec" then
        throw (IO.userError s!"unexpected extra _unsafe_rec constant: {{n}}")
"#,
        cases.join(",\n      ")
    )
}

/// Verifies that `Anneal.PureLift.CppBridge`, which the Pass-1 fixture above
/// cannot load (its `Trusted.MirModel` import would make the checker require
/// the whole MIR weakest-precondition stack), compiles from its import closure
/// with the pinned Lean and emits no `partial` / `._unsafe_rec` constants.
/// Pass-1 audit admits paired `._unsafe_rec` helpers, so this check is the one
/// that rules them out.
#[test]
fn cpp_bridge_compiles_without_partial_or_unsafe_rec() {
    bridge_compilation::cpp_bridge_compiles_without_partial_or_unsafe_rec();
}

#[path = "pass1_cpp_semantics/bridge_compilation.rs"]
mod bridge_compilation;
#[path = "pass1_cpp_semantics/replay_reachability.rs"]
mod replay_reachability;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repo_module_path_maps_trusted_and_anneal_prefixes() {
        assert_eq!(repo_module_path("Trusted").as_deref(), Some("trusted/lean/Trusted.lean"));
        assert_eq!(
            repo_module_path("Trusted.CppSemantics.Eval").as_deref(),
            Some("trusted/lean/Trusted/CppSemantics/Eval.lean")
        );
        assert_eq!(
            repo_module_path("Anneal.CppEquiv").as_deref(),
            Some("theory/Anneal/CppEquiv.lean")
        );
        for non_repo in ["Anneal", "TrustedFoo", "AnnealFoo", "Init.Prelude", ""] {
            assert_eq!(repo_module_path(non_repo), None, "{non_repo:?} must not map");
        }
    }

    #[test]
    fn header_imports_parses_header_and_stops_at_body() {
        let src = "\n  -- comment\nmodule\nprelude\n\
            public import   Trusted.A \nimport   Anneal.B\n\
            namespace Demo\nimport Trusted.Late\npublic import Anneal.Late\n";
        assert_eq!(header_imports(src), vec!["Trusted.A", "Anneal.B"]);
        assert!(header_imports("def x := 1\nimport Trusted.A\n").is_empty());
        assert!(header_imports("").is_empty());
    }

    #[test]
    fn copy_import_closure_copies_diamond_cycle_and_skips_toolchain() {
        let tmp = tempfile::TempDir::new().unwrap();
        let src_root = tmp.path().join("src");
        let dst_root = tmp.path().join("dst");
        let files = [
            (
                "trusted/lean/Trusted/A.lean",
                "public import Trusted.B\nimport Init.Data\nimport Anneal.C\n",
            ),
            ("trusted/lean/Trusted/B.lean", "module\nimport Trusted.A\n"),
            ("theory/Anneal/C.lean", "import Trusted.B\ndef c := 1\n"),
        ];
        for (rel, body) in files {
            let p = src_root.join(rel);
            fs::create_dir_all(p.parent().unwrap()).unwrap();
            fs::write(p, body).unwrap();
        }
        let closure = copy_import_closure(&src_root, &dst_root, &["Trusted.A", "Init.Core"]);
        assert_eq!(
            closure,
            ["Anneal.C", "Trusted.A", "Trusted.B"].into_iter().map(str::to_owned).collect()
        );
        for (rel, body) in files {
            assert_eq!(fs::read_to_string(dst_root.join(rel)).unwrap(), body);
        }
        assert!(!dst_root.join("Init").exists());
    }

    #[test]
    #[should_panic(expected = "read trusted/lean/Trusted/Missing.lean for Trusted.Missing")]
    fn copy_import_closure_panics_on_missing_module_source() {
        let tmp = tempfile::TempDir::new().unwrap();
        copy_import_closure(tmp.path(), &tmp.path().join("dst"), &["Trusted.Missing"]);
    }

    #[test]
    fn olean_check_script_formats_cases_and_hygiene_checks() {
        let empty = olean_check_script(&[]);
        assert!(empty.contains("([] : List (String × List Name))"));
        assert!(empty.contains("ci.isPartial || ci.name.toString.endsWith \"._unsafe_rec\""));
        assert!(empty.contains("for n in data.extraConstNames do"));

        let one = olean_check_script(&[("a.olean".into(), vec!["Foo", "Bar"])]);
        assert!(one.contains("(\"a.olean\", [`Foo, `Bar])"));

        let multi = olean_check_script(&[
            ("a.olean".into(), vec!["Foo"]),
            ("b.olean".into(), vec!["Bar", "Baz"]),
        ]);
        assert!(multi.contains("(\"a.olean\", [`Foo]),\n      (\"b.olean\", [`Bar, `Baz])"));
    }
}
