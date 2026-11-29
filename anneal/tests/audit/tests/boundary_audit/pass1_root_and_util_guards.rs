// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pass 1 target-root squatting (`Proof`, `IncorrectnessCheck`,
//! `IncorrectnessExpected`, `Spec`, `Specs`) and `Init.Util` pointer / runtime
//! panic primitive gates across `"preflight"` and compiled `.olean` `"audit"`.

#[path = "pass1_root_and_util_guards/forged_audit.rs"]
mod forged_audit;
#[path = "pass1_root_and_util_guards/forged_cases.rs"]
mod forged_cases;

use super::*;

#[test]
fn rejects_target_root_squatting_and_init_util_primitives_in_pass1() {
    let fix = TempFixture::new(Some(HEADER));
    fs::create_dir_all(fix.root.join("theory")).unwrap();
    fs::write(
        fix.root.join("theory/Anneal.lean"),
        "prelude\nimport Init.NotationExtra\nimport Trusted\n",
    )
    .unwrap();
    let mut checker = fix.checker();
    checker.set_require_mir_wp(false);
    checker.run().unwrap();
    let stage = checker.stage().to_path_buf();
    let theory_lib = stage.join("lib");
    let forged_src = stage.join("src/forged-target-roots");
    let pf_src = stage.join("src/pf-target-roots");
    fs::create_dir_all(&pf_src).unwrap();

    // 1. Surface `"preflight"` rejects declarations and `export` aliases under
    // every target verification/refutation root (`Proof`, `IncorrectnessCheck`,
    // `IncorrectnessExpected`, `Spec`, `Specs`) in `theory/` and `Trusted`.
    for reserved_root in ["Proof", "IncorrectnessCheck", "IncorrectnessExpected", "Spec", "Specs"] {
        for (role_mod, tier_hdr, allow_semi) in
            [("Anneal", "", true), ("Trusted", "-- anneal-trust-tier: vetted\n", false)]
        {
            let decl_src = format!(
                "{tier_hdr}prelude\nimport Init.NotationExtra\n\
                 namespace {reserved_root}\n\
                 theorem squatted : True := True.intro\n\
                 end {reserved_root}\n"
            );
            let p_decl = pf_src.join(format!("decl_{role_mod}_{reserved_root}.lean"));
            fs::write(&p_decl, &decl_src).unwrap();
            let err_decl = checker
                .inspect(InspectorRequest::Preflight {
                    sources: vec![(role_mod.to_string(), p_decl)],
                    base_trusted_sources: Vec::new(),
                    allow_local_semireducible: allow_semi,
                })
                .expect_err(&format!(
                    "preflight must reject {role_mod} {reserved_root} declaration"
                ));
            assert_eq!(
                (err_decl.code, err_decl.phase.as_str()),
                (1, "preflight"),
                "{role_mod} {reserved_root}: {err_decl}"
            );
            assert!(
                err_decl.message.contains(&format!(
                    "cannot declare in reserved kernel namespace {reserved_root}"
                )),
                "{role_mod} {reserved_root}: {err_decl}"
            );

            let exp_src = format!(
                "{tier_hdr}prelude\nimport Init.Core\n\
                 namespace {role_mod}.Foo\ndef item : Prop := True\nend {role_mod}.Foo\n\
                 namespace {reserved_root}\n\
                 export {role_mod}.Foo (item)\n\
                 end {reserved_root}\n"
            );
            let p_exp = pf_src.join(format!("exp_{role_mod}_{reserved_root}.lean"));
            fs::write(&p_exp, &exp_src).unwrap();
            let err_exp = checker
                .inspect(InspectorRequest::Preflight {
                    sources: vec![(role_mod.to_string(), p_exp)],
                    base_trusted_sources: Vec::new(),
                    allow_local_semireducible: allow_semi,
                })
                .expect_err(&format!("preflight must reject {role_mod} {reserved_root} export"));
            assert_eq!(
                (err_exp.code, err_exp.phase.as_str()),
                (1, "preflight"),
                "{role_mod} {reserved_root} export: {err_exp}"
            );
            assert!(
                err_exp.message.contains(&format!("in reserved kernel namespace {reserved_root}")),
                "{role_mod} {reserved_root} export: {err_exp}"
            );
        }
    }

    // 2. Surface `"preflight"` rejects `Init.Util` pointer-identity primitives
    // (`withPtrAddr`, `withPtrEq`, `withPtrEqDecEq`, `lean_ptr_addr`,
    // `lean_is_exclusive_obj`) and runtime panic / bang helpers (`panicCore`,
    // `panic`, `panicWithPos`, `panicWithPosWithDecl`, `outOfBounds`,
    // `mkPanicMessage`, `String.Pos.sliceOrPanic`, `GetElem?.getElem!`,
    // `List.head!`) across both `theory/` and `Trusted`.
    let forbidden_refs: &[(&str, &str)] = &[
        ("withPtrAddr", "def x (n : Nat) : Nat := withPtrAddr n (fun _ => n) (fun _ _ => rfl)\n"),
        (
            "withPtrEq",
            "def x (a b : Nat) : Bool := withPtrEq a b (fun _ => Nat.beq a b) (fun h => h ▸ Nat.beq_refl a)\n",
        ),
        (
            "withPtrEqDecEq",
            "def x (a b : Nat) : Decidable (a = b) := withPtrEqDecEq a b (fun _ => inferInstance)\n",
        ),
        ("lean_ptr_addr", "def x : Nat := lean_ptr_addr\n"),
        ("lean_is_exclusive_obj", "def x : Nat := lean_is_exclusive_obj\n"),
        ("panicCore", "def x : Nat := panicCore \"p\"\n"),
        ("panic", "def x : Nat := panic \"p\"\n"),
        ("panicWithPos", "def x : Nat := panicWithPos \"m\" 1 1 \"p\"\n"),
        ("panicWithPosWithDecl", "def x : Nat := panicWithPosWithDecl \"m\" \"d\" 1 1 \"p\"\n"),
        ("outOfBounds", "def x : Nat := outOfBounds\n"),
        ("mkPanicMessage", "def x : String := mkPanicMessage \"m\" 1 1 \"p\"\n"),
        ("sliceOrPanic", "def x (p : Nat) : Nat := p.sliceOrPanic\n"),
        ("getElemBang", "def x (xs : Array Nat) (i : Nat) : Nat := GetElem?.getElem! xs i\n"),
        ("headBang", "def x (xs : List Nat) (i : Nat) : Nat := List.head! xs\n"),
        (
            "listGetBangInternal",
            "def x (xs : List Nat) (i : Nat) : Nat := List.get!Internal xs i\n",
        ),
        ("listGetBangInThm", "theorem x : List.get!Internal [1] 0 = 1 := rfl\n"),
        ("abbrevStructWithPanic", "def x (s : Nat) : Nat := { s with panic }\n"),
        ("abbrevStructFieldPanic", "def x : Nat := { a := 0, panic }\n"),
        ("projPanicCore", "def x (s : Nat) : Nat := (s).panicCore\n"),
        ("dotPanic", "def x : Nat := .panic\n"),
    ];
    for (label, body) in forbidden_refs {
        let p_th = pf_src.join(format!("th_{label}.lean"));
        fs::write(
            &p_th,
            format!(
                "prelude\nimport Init.Util\nimport Init.GetElem\n\
                 import Init.Data.Array.Basic\nimport Init.Data.Nat.Basic\n\
                 namespace Anneal\n{body}end Anneal\n"
            ),
        )
        .unwrap();
        let err_th = checker
            .inspect(InspectorRequest::Preflight {
                sources: vec![("Anneal".to_string(), p_th)],
                base_trusted_sources: Vec::new(),
                allow_local_semireducible: true,
            })
            .expect_err(&format!("theory {label} must fail preflight"));
        assert_eq!(
            (err_th.code, err_th.phase.as_str()),
            (1, "preflight"),
            "theory {label}: {err_th}"
        );
        assert!(err_th.message.contains("disallowed reference"), "theory {label}: {err_th}");

        let p_tr = pf_src.join(format!("tr_{label}.lean"));
        fs::write(
            &p_tr,
            format!(
                "-- anneal-trust-tier: vetted\nprelude\nimport Init.Util\n\
                 import Init.GetElem\nimport Init.Data.Array.Basic\n\
                 import Init.Data.Nat.Basic\nnamespace Trusted\n{body}end Trusted\n"
            ),
        )
        .unwrap();
        let err_tr = checker
            .inspect(InspectorRequest::Preflight {
                sources: vec![("Trusted".to_string(), p_tr)],
                base_trusted_sources: Vec::new(),
                allow_local_semireducible: false,
            })
            .expect_err(&format!("trusted {label} must fail preflight"));
        assert_eq!(
            (err_tr.code, err_tr.phase.as_str()),
            (1, "preflight"),
            "trusted {label}: {err_tr}"
        );
        assert!(err_tr.message.contains("disallowed reference"), "trusted {label}: {err_tr}");
    }

    // Explicit `{ s with panic := 0 }`, `{ panic := 0 }`, `(x).panic`, and
    // `.outOfBounds` record-field / dotted-constructor syntax passes surface
    // `"preflight"` in both `theory/` and `Trusted`.
    let allowed_field_ctor_body = "def withExplicitPanicField (s : Nat) : Nat := { s with panic := 0 }\n\
         def initExplicitPanicField : Nat := { panic := 0 }\n\
         def projPanicField (x : Nat) : Nat := (x).panic\n\
         def dotOutOfBounds : Nat := .outOfBounds\n";
    for (role_mod, tier_hdr, allow_semi) in
        [("Anneal", "", true), ("Trusted", "-- anneal-trust-tier: vetted\n", false)]
    {
        let p_ok = pf_src.join(format!("ok_field_ctor_{role_mod}.lean"));
        fs::write(
            &p_ok,
            format!(
                "{tier_hdr}prelude\nimport Init.Util\nimport Init.GetElem\n\
                 import Init.Data.Array.Basic\nimport Init.Data.Nat.Basic\n\
                 namespace {role_mod}\n{allowed_field_ctor_body}end {role_mod}\n"
            ),
        )
        .unwrap();
        checker
            .inspect(InspectorRequest::Preflight {
                sources: vec![(role_mod.to_string(), p_ok)],
                base_trusted_sources: Vec::new(),
                allow_local_semireducible: allow_semi,
            })
            .unwrap_or_else(|e| {
                panic!(
                    "{role_mod} explicit panic field / .outOfBounds syntax must pass preflight: {e}"
                )
            });
    }

    forged_audit::check_forged_olean_target_roots_and_panic_refs(
        &mut checker,
        &forged_src,
        &theory_lib,
    );
}
