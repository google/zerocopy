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

    // 3. Forged `.olean` artifacts bypassing surface `"preflight"` are
    // independently rejected in Pass-1 `"audit"` (`validateRepoConstant`,
    // `validateRepoAliases`, and `validateRepoAutoParamAndMeta`).
    let forged_cases: &[(&str, &[&str], &str, &str)] = &[
        (
            "Anneal.ForgeSquatProof",
            &[],
            "prelude\nimport Init.Core\ntheorem Proof.verify : True := True.intro\n",
            "in reserved kernel namespace Proof",
        ),
        (
            "Anneal.ForgeSquatIncorrectnessCheck",
            &[],
            "prelude\nimport Init.Core\ntheorem IncorrectnessCheck.verified : True := True.intro\n",
            "in reserved kernel namespace IncorrectnessCheck",
        ),
        (
            "Anneal.ForgeSquatIncorrectnessExpected",
            &[],
            "prelude\nimport Init.Core\ndef IncorrectnessExpected.claim : Prop := True\n",
            "in reserved kernel namespace IncorrectnessExpected",
        ),
        (
            "Anneal.ForgeSquatSpec",
            &[],
            "prelude\nimport Init.Core\ndef Spec.targetSpec : Prop := True\n",
            "in reserved kernel namespace Spec",
        ),
        (
            "Anneal.ForgeSquatSpecs",
            &[],
            "prelude\nimport Init.Core\ndef Specs.helper : Prop := True\n",
            "in reserved kernel namespace Specs",
        ),
        (
            "Anneal.ForgeExportSpecAlias",
            &[],
            "prelude\nimport Init.Core\n\
             namespace Anneal.Foo.Spec\ndef targetSpec : Prop := True\nend Anneal.Foo.Spec\n\
             export Anneal.Foo (Spec.targetSpec)\n",
            "cannot export alias Spec.targetSpec in reserved kernel namespace Spec",
        ),
        (
            "Anneal.ForgePanicCore",
            &[],
            "prelude\nimport Init.Core\ndef Anneal.ForgePanicCore.x : Nat := panicCore \"p\"\n",
            "disallowed reference panicCore",
        ),
        (
            "Anneal.ForgePanic",
            &[],
            "prelude\nimport Init.Core\ndef Anneal.ForgePanic.x : Nat := panic \"p\"\n",
            "disallowed reference panic",
        ),
        (
            "Anneal.ForgePanicWithPos",
            &["Init.Util", "Init.NotationExtra"],
            "prelude\nimport Init.Util\nimport Init.NotationExtra\n\
             def Anneal.ForgePanicWithPos.x : Nat := panicWithPos \"m\" 1 1 \"p\"\n",
            "disallowed reference panicWithPos",
        ),
        (
            "Anneal.ForgePanicWithPosWithDecl",
            &["Init.Util", "Init.NotationExtra"],
            "prelude\nimport Init.Util\nimport Init.NotationExtra\n\
             def Anneal.ForgePanicWithPosWithDecl.x : Nat := panicWithPosWithDecl \"m\" \"d\" 1 1 \"p\"\n",
            "disallowed reference panicWithPosWithDecl",
        ),
        (
            "Anneal.ForgeOutOfBounds",
            &["Init.GetElem", "Init.NotationExtra"],
            "prelude\nimport Init.GetElem\nimport Init.NotationExtra\n\
             def Anneal.ForgeOutOfBounds.x : Nat := outOfBounds\n",
            "disallowed reference outOfBounds",
        ),
        (
            "Anneal.ForgeGetElemBang",
            &["Init.GetElem", "Init.Data.Array.Basic", "Init.NotationExtra"],
            "prelude\nimport Init.GetElem\nimport Init.Data.Array.Basic\nimport Init.NotationExtra\n\
             def Anneal.ForgeGetElemBang.x (xs : Array Nat) (i : Nat) : Nat := GetElem?.getElem! xs i\n",
            "disallowed reference GetElem?.getElem!",
        ),
        (
            "Anneal.ForgeListGetBangDef",
            &["Init.GetElem", "Init.NotationExtra"],
            "prelude\nimport Init.GetElem\nimport Init.NotationExtra\n\
             def Anneal.ForgeListGetBangDef.x (xs : List Nat) (i : Nat) : Nat := List.get!Internal xs i\n",
            "disallowed reference List.get!Internal",
        ),
        (
            "Anneal.ForgeListGetBangThmType",
            &["Init.GetElem", "Init.NotationExtra"],
            "prelude\nimport Init.GetElem\nimport Init.NotationExtra\n\
             theorem Anneal.ForgeListGetBangThmType.x : List.get!Internal [1] 0 = 1 := rfl\n",
            "disallowed reference List.get!Internal",
        ),
        (
            "Anneal.ForgePanicInThmProof",
            &[],
            "prelude\nimport Init.Core\n\
             theorem Anneal.ForgePanicInThmProof.x : (0 : Nat) = 0 := Eq.refl (panicCore \"p\")\n",
            "disallowed reference panicCore",
        ),
        (
            "Anneal.ForgeWithPtrAddr",
            &["Init.Util"],
            "prelude\nimport Init.Util\n\
             def Anneal.ForgeWithPtrAddr.x (n : Nat) : Nat := withPtrAddr n (fun _ => n) (fun _ _ => rfl)\n",
            "disallowed reference withPtrAddr",
        ),
        (
            "Anneal.ForgeWithPtrEq",
            &["Init.Util", "Init.Data.Nat.Basic"],
            "prelude\nimport Init.Util\nimport Init.Data.Nat.Basic\n\
             def Anneal.ForgeWithPtrEq.x (a b : Nat) : Bool := withPtrEq a b (fun _ => Nat.beq a b) (fun h => h ▸ Nat.beq_refl a)\n",
            "disallowed reference withPtrEq",
        ),
        (
            "Anneal.ForgeWithPtrEqDecEq",
            &["Init.Util", "Init.Data.Nat.Basic"],
            "prelude\nimport Init.Util\nimport Init.Data.Nat.Basic\n\
             def Anneal.ForgeWithPtrEqDecEq.x (a b : Nat) : Decidable (a = b) := withPtrEqDecEq a b (fun _ => inferInstance)\n",
            "disallowed reference withPtrEqDecEq",
        ),
        (
            "Anneal.ForgePanicPreresolvedAuto",
            &[],
            "prelude\nimport Init.Core\n\
             def Anneal.ForgePanicPreresolvedAuto.f._auto_1 : Lean.Syntax :=\n  \
               Lean.Syntax.ident Lean.SourceInfo.none (String.toRawSubstring \"x\")\n    \
                 (Lean.Name.mkStr1 \"x\")\n    \
                 (List.cons (Lean.Syntax.Preresolved.decl (Lean.Name.mkStr1 \"panicCore\") List.nil) List.nil)\n\
             def Anneal.ForgePanicPreresolvedAuto.f (_h : autoParam (0 = 0) Anneal.ForgePanicPreresolvedAuto.f._auto_1) : Nat := 0\n",
            "disallowed reference x",
        ),
        (
            "Anneal.ForgeBangPreresolvedAuto",
            &[],
            "prelude\nimport Init.Core\n\
             def Anneal.ForgeBangPreresolvedAuto.f._auto_1 : Lean.Syntax :=\n  \
               Lean.Syntax.ident Lean.SourceInfo.none (String.toRawSubstring \"x\")\n    \
                 (Lean.Name.mkStr1 \"x\")\n    \
                 (List.cons (Lean.Syntax.Preresolved.decl (Lean.Name.mkStr2 \"GetElem?\" \"getElem!\") List.nil) List.nil)\n\
             def Anneal.ForgeBangPreresolvedAuto.f (_h : autoParam (0 = 0) Anneal.ForgeBangPreresolvedAuto.f._auto_1) : Nat := 0\n",
            "disallowed reference x",
        ),
    ];
    for &(module, imports, body, expected_msg) in forged_cases {
        compile_forged_module(&mut checker, &forged_src, &theory_lib, imports, module, body);
        let err = checker
            .inspect(InspectorRequest::Audit {
                trusted: vec!["Trusted".to_string()],
                theory: vec!["Anneal".to_string(), module.to_string()],
                module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
            })
            .unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "audit"), "{module}: {err}");
        assert!(err.message.contains(expected_msg), "{module}: {err}");
        let adm = checker.admitted_mut().unwrap();
        adm.artifacts.remove(module);
        adm.graph.remove(module);
    }

    // Forged `Lean.aliasExtension` entries exporting panic or `'!'`-helper
    // alias names (`isForbiddenRepoPanicRef aliasUser`) to benign targets are
    // rejected in Pass-1 `"audit"` (`validateRepoAliases`).
    for (label, alias_mod, entry_expr, expected_msg) in [
        (
            "panic_alias",
            "Anneal.ForgePanicAlias",
            "(`panicCore, `Anneal.ForgePanicAlias.ok)",
            "disallowed export alias panicCore in Anneal.ForgePanicAlias",
        ),
        (
            "bang_alias",
            "Anneal.ForgeBangAlias",
            "(`Anneal.ForgeBangAlias.bad!, `Anneal.ForgeBangAlias.ok)",
            "disallowed export alias Anneal.ForgeBangAlias.bad! in Anneal.ForgeBangAlias",
        ),
    ] {
        compile_forged_module(
            &mut checker,
            &forged_src,
            &theory_lib,
            &[],
            alias_mod,
            &format!("prelude\nimport Init.Core\ndef {alias_mod}.ok : Prop := True\n"),
        );
        let olean_path = theory_lib.join(format!("{}.olean", alias_mod.replace('.', "/")));
        let patch_src = forged_src.join(format!("patch_{label}.lean"));
        fs::write(
            &patch_src,
            format!(
                "import Lean\nopen Lean in\ndef main : IO Unit := do\n  \
                   let p := System.FilePath.mk {:?}\n  \
                   let (data, _) ← readModuleData p\n  \
                   let e : Array EnvExtensionEntry := unsafe unsafeCast \
                     (#[{entry_expr}] : Array (Name × Name))\n  \
                   saveModuleData p `{alias_mod} \
                     {{ data with entries := data.entries.push (Lean.aliasExtension.name, e) }}\n",
                olean_path.to_string_lossy()
            ),
        )
        .unwrap();
        checker
            .process(
                label,
                &[
                    "-j1".into(),
                    "-M2048".into(),
                    "--run".into(),
                    patch_src.to_string_lossy().into(),
                ],
            )
            .unwrap();
        let err = checker
            .inspect(InspectorRequest::Audit {
                trusted: vec!["Trusted".to_string()],
                theory: vec!["Anneal".to_string(), alias_mod.to_string()],
                module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
            })
            .unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "audit"), "{label}: {err}");
        assert!(err.message.contains(expected_msg), "{label}: {err}");
        let adm = checker.admitted_mut().unwrap();
        adm.artifacts.remove(alias_mod);
        adm.graph.remove(alias_mod);
    }

    // 4. `Init.GetElem`'s `List.get!Internal` inside a proof-irrelevant
    // `.thmInfo` proof value (emitted by `Lean.Meta.mkStringLitNeProof` for
    // `simp` on distinct string literals in Pass 2) remains admitted in
    // compiled `.olean` audits while `ForgeListGetBangDef`,
    // `ForgeListGetBangThmType`, and `ForgePanicInThmProof` above fail closed.
    let thm_proof_mod = "Anneal.ValidListGetBangInThmProof";
    compile_forged_module(
        &mut checker,
        &forged_src,
        &theory_lib,
        &["Init.GetElem", "Init.NotationExtra"],
        thm_proof_mod,
        "prelude\nimport Init.GetElem\nimport Init.NotationExtra\n\
         theorem Anneal.ValidListGetBangInThmProof.x : (1 : Nat) = 1 :=\n\
           Eq.refl (List.get!Internal [1] 0)\n",
    );
    checker
        .inspect(InspectorRequest::Audit {
            trusted: vec!["Trusted".to_string()],
            theory: vec!["Anneal".to_string(), thm_proof_mod.to_string()],
            module_tiers: BTreeMap::from([("Trusted".to_string(), TrustTier::Vetted)]),
        })
        .expect("List.get!Internal inside erased .thmInfo proof value must remain admitted");
    let adm = checker.admitted_mut().unwrap();
    adm.artifacts.remove(thm_proof_mod);
    adm.graph.remove(thm_proof_mod);
}
