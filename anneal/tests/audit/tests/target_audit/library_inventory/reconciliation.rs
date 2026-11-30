// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Library inventory reconciliation, discarded alternates, and metadata
//! conflict tests.

use super::fixture::target_library_inventory_case;

#[test]
fn rejects_reached_library_name_missing_from_inventory() {
    target_library_inventory_case(
        "AAAAMissingInventory",
        "missing",
        Some("uninventoried target library dependency TargetInventoryWitness.logical"),
    );
}

#[test]
fn rejects_discarded_and_selected_library_proof_bodies() {
    for module in ["AAAAAlternate", "ZZZZAlternate"] {
        target_library_inventory_case(
            module,
            "bad",
            Some("alternate pinned theorem proof check List.drop.eq_def"),
        );
    }
}

#[test]
fn checks_alternate_only_dependencies_and_accepts_valid_proofs() {
    target_library_inventory_case("AAAAAlternate", "extra-axiom", Some("unapproved axiom"));
    target_library_inventory_case(
        "AAAAAlternate",
        "source-edge",
        Some("installed library List.drop.eq_def references target source Proof.verify"),
    );
    target_library_inventory_case("AAAAAlternate", "valid", None);
}

/// An IR-only reexport cannot replace the earlier foundation origin. Rejecting
/// this control would mistake harmless metadata for a missing library body.
#[test]
fn accepts_ir_extra_name_for_existing_foundation_declaration() {
    target_library_inventory_case("ZZZZFoundationExtra", "foundation-extra", None);
}

/// This is an importer-refusal control, not an importer-reachable false-proof
/// exploit. The direct helper regression in the parent module tests Anneal's
/// own invariant.
#[test]
fn pinned_importer_rejects_equal_body_metadata_conflicts() {
    for mode in ["metadata-all", "metadata-levels"] {
        target_library_inventory_case(
            "AAAAAlternate",
            mode,
            Some("environment already contains 'List.drop.eq_def'"),
        );
    }
}

// Reconciles late-sorting `.library` alternates (`ZZZZAlternate`) and
// `.source .specification` alternates of a genuine `.library` theorem
// (`Nat.log2.eq_1` from `Init.Data.Nat.Log2`, outside `foundation-lock.json`),
// covering selected and discarded ill-typed bodies, `Lean.Syntax` edges, and
// transitive `specAltDeps`.
#[test]
fn reconciles_late_library_and_source_specification_alternates() {
    use super::super::*;

    let c_msg = "installed library List.drop.eq_def references target source Proof.verify";
    target_library_inventory_case("ZZZZAlternate", "source-edge", Some(c_msg));
    target_library_inventory_case("ZZZZAlternate", "valid", None);

    let mut f = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.verify : Expected.claim := let _ := Nat.log2.eq_1; And.intro rfl BitVec.and_self\n",
    );
    f.set(
        "Model",
        TargetRole::Model,
        "prelude\nimport Init.Data.BitVec.Basic\n\
         def Model.dbgHelper (n : Nat) : Nat := dbgTrace \"x\" fun _ => n\n\
         namespace Trusted.MirSemantics\nstructure Crate where\n  program : BitVec 8\n  \
         specs : BitVec 8 → Prop\n\
         def UnitTheorem (c : Crate) : Prop := c.program.toNat = 7 ∧ c.specs c.program\n",
    );
    let mut c = f.accepted_checker();
    let spec_olean = c.stage().join("lib/Spec.olean");
    let exp_olean = c.stage().join("lib/Expected.olean");
    let orig_spec = fs::read(&spec_olean).unwrap();
    let orig_exp = fs::read(&exp_olean).unwrap();
    let sysroot = c.admitted().unwrap().prefix.clone();
    let script = c.stage().join("PatchSpecAlt.lean");
    for (mode, expected) in [
        ("bad-body-selected", "kernel replay rejected target dependency"),
        ("bad-body-discarded", "alternate pinned theorem proof check Nat.log2.eq_1"),
        (
            "syntax-edge",
            "specification declaration Nat.log2.eq_1 cannot reference Lean.Syntax.missing",
        ),
        ("spec-alt-dep", "specification transitively references disallowed constant dbgTrace"),
    ] {
        let _ = fs::remove_file(&spec_olean);
        fs::write(&spec_olean, &orig_spec).unwrap();
        let _ = fs::remove_file(&exp_olean);
        fs::write(&exp_olean, &orig_exp).unwrap();
        run_lean_script(
            &mut c,
            &format!("patch-spec-{mode}"),
            &script,
            &format!(
                "import Lean\nopen Lean in\ndef main : IO Unit := do\n  \
                 initSearchPath (System.FilePath.mk {:?})\n  \
                 let env ← importModules #[{{module := `Init.Data.Nat.Log2}}] {{}} \
                   (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private)\n  \
                 let some (.thmInfo orig) := env.checked.get.find? `Nat.log2.eq_1 \
                   | throw (IO.userError \"missing Nat.log2.eq_1\")\n  \
                 let p := System.FilePath.mk {:?}\n  let (data, _) ← readModuleData p\n  \
                 let val := if {mode:?} == \"bad-body-selected\" || {mode:?} == \"bad-body-discarded\" then Expr.const `True []\n    \
                   else if {mode:?} == \"syntax-edge\" then Expr.letE `_s (.sort .zero) (.const `Lean.Syntax.missing []) orig.value false\n    \
                   else Expr.letE `_h (.const `Nat []) (mkApp (.const `Model.dbgHelper []) (mkNatLit 0)) orig.value false\n  \
                 let alt : ConstantInfo := .thmInfo {{ orig with value := val }}\n  \
                 saveModuleData p `Spec {{ data with constNames := data.constNames.push `Nat.log2.eq_1, constants := data.constants.push alt }}\n  \
                 if {mode:?} == \"bad-body-discarded\" then\n    \
                   let ep := System.FilePath.mk {:?}\n    let (edata, _) ← readModuleData ep\n    \
                   saveModuleData ep `Expected {{ edata with constNames := edata.constNames.push `Nat.log2.eq_1, constants := edata.constants.push (.thmInfo orig) }}\n",
                sysroot.to_string_lossy(),
                spec_olean.to_string_lossy(),
                exp_olean.to_string_lossy(),
            ),
        );
        if mode.starts_with("bad-body-") {
            let err = c
                .inspect(anneal_audit::InspectorRequest::TargetAudit { request: f.request.clone() })
                .unwrap_err();
            assert_eq!((err.code, err.phase.as_str()), (2, "target-audit"), "{err}");
            assert!(err.message.contains(expected), "{err}");
        } else {
            reject_inspected(&mut c, f.request.clone(), expected);
        }
    }
}

// Verifies `.source` first-origin tracking (`Capture` -> `Expected` identical
// copy cannot mask a `Specification` edge) and `proofExport` alternate checking
// (both genuine `.library` override in `Proof` using `Nat.log2.eq_1` and
// two-module `Proof` alternates).
#[test]
fn rejects_capture_identical_copy_bypass_and_proof_export_alternates() {
    use anneal_audit::InspectorRequest::TargetAudit;

    use super::super::*;

    let assert_alt_fail = |chk: &mut Checker, req: TargetAuditRequest, thm: &str| {
        let err = chk.inspect(TargetAudit { request: req }).unwrap_err();
        assert_eq!(err.code, 2, "{err}");
        assert!(
            err.message.contains(&format!("alternate pinned theorem proof check {thm}")),
            "{err}"
        );
    };

    let f_cap = Fixture::new(PROOF);
    let mut c_cap = f_cap.accepted_checker();
    let (cap_p, exp_p, s_cap) = (
        c_cap.stage().join("lib/Captured.olean"),
        c_cap.stage().join("lib/Expected.olean"),
        c_cap.stage().join("ForgeCapExpCopy.lean"),
    );
    let cap_src = format!(
        "import Lean\nopen Lean in\ndef main : IO Unit := do\n  \
         let capP := System.FilePath.mk {:?}\n  let expP := System.FilePath.mk {:?}\n  \
         let (capD, _) ← readModuleData capP\n  let (expD, _) ← readModuleData expP\n  \
         let ty := mkApp (.const `Spec.specs []) (mkApp2 (.const `BitVec.ofNat []) (mkNatLit 8) (mkNatLit 7))\n  \
         let val := Expr.letE `_sp (.sort .zero) ty (.const `True.intro []) false\n  \
         let leak : ConstantInfo := .thmInfo {{ name := `Shared.capLeak, levelParams := [], type := .const `True [], value := val, all := [`Shared.capLeak] }}\n  \
         saveModuleData capP `Captured {{ capD with constNames := capD.constNames.push `Shared.capLeak, constants := capD.constants.push leak }}\n  \
         saveModuleData expP `Expected {{ expD with constNames := expD.constNames.push `Shared.capLeak, constants := expD.constants.push leak }}\n",
        cap_p.to_string_lossy(),
        exp_p.to_string_lossy()
    );
    run_lean_script(&mut c_cap, "forge-cap-exp-copy", &s_cap, &cap_src);
    let cap_want = "target authority violation Shared.capLeak references Spec.specs";
    reject_inspected(&mut c_cap, f_cap.request.clone(), cap_want);

    let f_p = Fixture::new(PROOF);
    let mut c_p = f_p.accepted_checker();
    let (prf_p, s_p) = (c_p.stage().join("lib/Proof.olean"), c_p.stage().join("ForgePrfAlt.lean"));
    let sysroot = c_p.admitted().unwrap().prefix.clone();
    let p_src = format!(
        "import Lean\nopen Lean in\ndef main : IO Unit := do\n  \
         initSearchPath (System.FilePath.mk {:?})\n  \
         let env ← importModules #[{{module := `Init.Data.Nat.Log2}}] {{}} (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private)\n  \
         let some (.thmInfo orig) := env.checked.get.find? `Nat.log2.eq_1 | throw (IO.userError \"missing Nat.log2.eq_1\")\n  \
         let p := System.FilePath.mk {:?}\n  let (d, _) ← readModuleData p\n  \
         let bad : ConstantInfo := .thmInfo {{ orig with value := .const `True [] }}\n  \
         saveModuleData p `Proof {{ d with constNames := d.constNames.push `Nat.log2.eq_1, constants := d.constants.push bad }}\n",
        sysroot.to_string_lossy(),
        prf_p.to_string_lossy()
    );
    run_lean_script(&mut c_p, "forge-proof-lib-alt", &s_p, &p_src);
    assert_alt_fail(&mut c_p, f_p.request.clone(), "Nat.log2.eq_1");

    let mut f_two = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\ntheorem Shared.proofAlt : True := True.intro\ntheorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    f_two.set(
        "HelperProof",
        TargetRole::Proof,
        "prelude\nimport Init.Core\ntheorem Shared.proofAlt : True := (fun h : True => h) True.intro\n",
    );
    let mut c_two = f_two.accepted_checker();
    let ok_rep = c_two.inspect(TargetAudit { request: f_two.request.clone() }).unwrap();
    assert!(ok_rep["checkedAlternateProofs"].as_u64().unwrap() >= 2);
    let (p2_p, s_p2) =
        (c_two.stage().join("lib/HelperProof.olean"), c_two.stage().join("ForgeTwoPrf.lean"));
    let p2_src = format!(
        "import Lean\nopen Lean in\ndef main : IO Unit := do\n  \
         let p := System.FilePath.mk {:?}\n  let (d, _) ← readModuleData p\n  \
         let cs := d.constants.map fun ci => if ci.name == `Shared.proofAlt then .thmInfo {{ name := `Shared.proofAlt, levelParams := [], type := .const `True [], value := .const `Bool.true [], all := [`Shared.proofAlt] }} else ci\n  \
         saveModuleData p `HelperProof {{ d with constants := cs }}\n",
        p2_p.to_string_lossy()
    );
    run_lean_script(&mut c_two, "forge-two-proof-bad", &s_p2, &p2_src);
    assert_alt_fail(&mut c_two, f_two.request.clone(), "Shared.proofAlt");
}

// Direct Lean unit probe of `verifyModuleHeaderInventory`, `sameConstantShape`
// (defn/induct/ctor/rec fields), `checkExtraConstNoCheckedCollision`, and
// `buildStoredRoleMap` (forward overwriting across modules, unmapped-module
// erasure, and skipping entries with mismatched `sameConstantShape`).
#[test]
fn direct_inventory_shape_and_extra_const_collision_invariants() {
    use super::super::*;

    let f = Fixture::new(PROOF);
    let mut checker = f.checker();
    let inspector = checker.tool_admission().unwrap().inspector.clone();
    let sysroot_lit =
        serde_json::to_string(&checker.admitted().unwrap().prefix.to_string_lossy().into_owned())
            .unwrap();
    let mod_a_lit = serde_json::to_string(
        &checker.stage().join("RoleModA.olean").to_string_lossy().into_owned(),
    )
    .unwrap();
    let mod_b_lit = serde_json::to_string(
        &checker.stage().join("RoleModB.olean").to_string_lossy().into_owned(),
    )
    .unwrap();
    let mod_c_lit = serde_json::to_string(
        &checker.stage().join("RoleModC.olean").to_string_lossy().into_owned(),
    )
    .unwrap();
    let mod_d_lit = serde_json::to_string(
        &checker.stage().join("RoleModD.olean").to_string_lossy().into_owned(),
    )
    .unwrap();
    let mut src = fs::read_to_string(inspector).unwrap();
    src.push_str(&format!(
        "\n#eval do\n  TrustedBoundary.initHermeticSearchPath {sysroot_lit}\n  \
         let tA : Lean.ConstantInfo := .thmInfo {{ name := `Inv.a, levelParams := [], type := .const `True [], value := .const `True.intro [], all := [`Inv.a] }}\n  \
         let mdOk : Lean.ModuleData := {{ isModule := false, imports := #[], constNames := #[`Inv.a], constants := #[tA], extraConstNames := #[], entries := #[] }}\n  \
         TrustedBoundary.verifyModuleHeaderInventory `ModOk mdOk\n  \
         let rejectInv (label want : String) (act : IO Unit) : IO Unit := do\n    \
           let ok ← try act; pure false catch e => pure ((e.toString.splitOn want).length > 1)\n    \
           unless ok do throw <| IO.userError s!\"{{label}} unexpectedly accepted\"\n  \
         rejectInv \"bad-keys\" \"invalid inventory ModKey\" <| TrustedBoundary.verifyModuleHeaderInventory `ModKey {{ mdOk with constNames := #[`Inv.b] }}\n  \
         rejectInv \"dup-decl\" \"duplicate declaration Inv.a\" <| TrustedBoundary.verifyModuleHeaderInventory `ModDup {{ mdOk with constNames := #[`Inv.a, `Inv.a], constants := #[tA, tA] }}\n  \
         let dv : Lean.DefinitionVal := {{ name := `D, levelParams := [], type := .const `Nat [], value := .lit (.natVal 0), hints := .abbrev, safety := .safe, all := [`D] }}\n  \
         if TrustedBoundary.sameConstantShape (.defnInfo dv) (.defnInfo {{ dv with hints := .opaque }}) then throw <| IO.userError \"defn\" \n  \
         let iv : Lean.InductiveVal := {{ name := `I, levelParams := [], type := .sort (.succ .zero), numParams := 0, numIndices := 0, all := [`I], ctors := [`I.mk], numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }}\n  \
         if TrustedBoundary.sameConstantShape (.inductInfo iv) (.inductInfo {{ iv with numParams := 1 }}) then throw <| IO.userError \"induct\"\n  \
         let cv : Lean.ConstructorVal := {{ name := `I.mk, levelParams := [], type := .const `I [], induct := `I, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }}\n  \
         if TrustedBoundary.sameConstantShape (.ctorInfo cv) (.ctorInfo {{ cv with cidx := 1 }}) then throw <| IO.userError \"ctor\"\n  \
         let rv : Lean.RecursorVal := {{ name := `I.rec, levelParams := [], type := .const `True [], all := [`I], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1, rules := [], k := false, isUnsafe := false }}\n  \
         if TrustedBoundary.sameConstantShape (.recInfo rv) (.recInfo {{ rv with k := true }}) then throw <| IO.userError \"rec\"\n  \
         let req := Lean.Json.mkObj [(\"artifacts\", Lean.Json.arr #[])]\n  \
         let baseEnv ← TrustedBoundary.importEnv req #[`Init.Prelude]\n  \
         TrustedBoundary.checkExtraConstNoCheckedCollision baseEnv (({{}} : Lean.NameSet).insert `True) `True\n  \
         rejectInv \"extra-collision\" \"uninventoried kernel compiler helper True\" <| TrustedBoundary.checkExtraConstNoCheckedCollision baseEnv {{}} `True\n  \
         let v1 : Lean.Expr := .const `True.intro []\n  \
         let v2 : Lean.Expr := .letE `_h (.const `True []) (.const `True.intro []) (.const `True.intro []) false\n  \
         let mkThm (n : Lean.Name) (v : Lean.Expr) : Lean.ConstantInfo := .thmInfo {{ name := n, levelParams := [], type := .const `True [], value := v, all := [n] }}\n  \
         let mkAx (n : Lean.Name) : Lean.ConstantInfo := .axiomInfo {{ name := n, levelParams := [], type := .const `True [], isUnsafe := false }}\n  \
         let mdA : Lean.ModuleData := {{ isModule := false, imports := #[{{ module := `Init.Prelude }}], constNames := #[`RoleProbe.overwritten, `RoleProbe.erased, `RoleProbe.shapeSkip], constants := #[mkThm `RoleProbe.overwritten v1, mkThm `RoleProbe.erased v1, mkThm `RoleProbe.shapeSkip v1], extraConstNames := #[], entries := #[] }}\n  \
         let mdB : Lean.ModuleData := {{ isModule := false, imports := #[{{ module := `RoleModA }}], constNames := #[`RoleProbe.overwritten, `RoleProbe.shapeSkip], constants := #[mkThm `RoleProbe.overwritten v1, mkThm `RoleProbe.shapeSkip v2], extraConstNames := #[], entries := #[] }}\n  \
         let mdC : Lean.ModuleData := {{ isModule := false, imports := #[{{ module := `RoleModB }}], constNames := #[`RoleProbe.erased], constants := #[mkThm `RoleProbe.erased v1], extraConstNames := #[], entries := #[] }}\n  \
         let mdD : Lean.ModuleData := {{ isModule := false, imports := #[{{ module := `RoleModC }}], constNames := #[`RoleProbe.shapeSkip], constants := #[mkAx `RoleProbe.shapeSkip], extraConstNames := #[], entries := #[] }}\n  \
         Lean.saveModuleData (System.FilePath.mk {mod_a_lit}) `RoleModA mdA\n  \
         Lean.saveModuleData (System.FilePath.mk {mod_b_lit}) `RoleModB mdB\n  \
         Lean.saveModuleData (System.FilePath.mk {mod_c_lit}) `RoleModC mdC\n  \
         Lean.saveModuleData (System.FilePath.mk {mod_d_lit}) `RoleModD mdD\n  \
         let mkArt (m p : String) : Lean.Json := Lean.Json.arr #[Lean.Json.str m, Lean.Json.arr #[Lean.Json.arr #[Lean.Json.str p], Lean.Json.arr #[]]]\n  \
         let multiReq := Lean.Json.mkObj [(\"artifacts\", Lean.Json.arr #[mkArt \"RoleModA\" {mod_a_lit}, mkArt \"RoleModB\" {mod_b_lit}, mkArt \"RoleModC\" {mod_c_lit}, mkArt \"RoleModD\" {mod_d_lit}])]\n  \
         let multiEnv ← TrustedBoundary.importEnv multiReq #[`RoleModD]\n  \
         unless multiEnv.header.modules.size == 5 do throw <| IO.userError s!\"expected 5 modules, got {{multiEnv.header.modules.size}}\"\n  \
         let roles : Std.HashMap Lean.Name Nat := ({{}} : Std.HashMap Lean.Name Nat).insert `Init.Prelude 10 |>.insert `RoleModA 1 |>.insert `RoleModB 2 |>.insert `RoleModD 3\n  \
         let roleMap := TrustedBoundary.buildStoredRoleMap multiEnv roles\n  \
         unless roleMap.get? `True == some 10 do throw <| IO.userError \"buildStoredRoleMap missing Init.Prelude True\"\n  \
         unless roleMap.get? `RoleProbe.overwritten == some 2 do throw <| IO.userError \"buildStoredRoleMap failed forward overwrite\"\n  \
         unless roleMap.get? `RoleProbe.erased == none do throw <| IO.userError \"buildStoredRoleMap failed unmapped-module erase\"\n  \
         unless roleMap.get? `RoleProbe.shapeSkip == some 2 do throw <| IO.userError \"buildStoredRoleMap failed sameConstantShape skip\"\n"
    ));
    let probe = checker.stage().join("DirectInventoryShapeProbe.lean");
    fs::write(&probe, src).unwrap();
    checker.process("direct-inventory-shape", &[probe.to_string_lossy().into_owned()]).unwrap();
}
