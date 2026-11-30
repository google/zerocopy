// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Uninventoried libraries, extra source/foundation helpers, `sorry`-allowing
//! and cross-module alternate proofs, library source-edge leaks, universe
//! parameter forgeries, origin mismatches, and specification alternate escapes
//! during replay.

use super::*;

#[path = "uninventoried_and_alternate_replay/sorry_alternates.rs"]
mod sorry_alternates;
#[path = "uninventoried_and_alternate_replay/uninventoried_helpers.rs"]
mod uninventoried_helpers;

/// Verifies `targetAudit` admission guards on uninventoried library and
/// source `extraConstNames` declarations using never-reached theorems so
/// downstream reach-time checks cannot mask regressions.
#[test]
fn target_audit_rejects_uninventoried_library_and_source_extra_helpers() {
    uninventoried_helpers::rejects_source_uninventoried_library();
    uninventoried_helpers::rejects_proof_uninventoried_libraries();
    uninventoried_helpers::rejects_source_extra_const_helper();
    uninventoried_helpers::rejects_reversed_extra_name_collisions();
}

/// Under `--allow-sorry-in-proof`, a `.source .proof` alternate body
/// referencing `sorryAx`:
/// 1. still enqueues non-`sorryAx` dependencies into `phase2Roots` (rejecting
///    unapproved axioms and tampered helpers fail-closed);
/// 2. still undergoes fresh kernel typechecking via `checkAlternateProofs`
///    (and `phase2Roots` replay when `idx == 0` across two `Proof` modules),
///    rejecting ill-typed `sorryAx`-bearing alternate proof bodies fail-closed;
/// 3. passes when the `sorryAx`-bearing alternate proof body is well-typed,
///    recording the theorem in `sorryDeclarations`.
#[test]
fn target_audit_allow_sorry_alternate_keeps_non_sorry_deps_in_phase2() {
    sorry_alternates::rejects_unapproved_axiom_dependency();
    sorry_alternates::rejects_tampered_helper_dependency();
    sorry_alternates::rejects_ill_typed_alternate();
    sorry_alternates::rejects_ill_typed_first_proof_module_alternate();
    sorry_alternates::accepts_well_typed_alternate();
    sorry_alternates::rejects_alternate_over_sorry_free_phase1_constant();
}

/// Asserts that `TargetAudit` fails with policy exit code `1`, phase
/// `"target-audit"`, and a message containing `msg`.
fn rej(c: &mut Checker, f: &Fixture, msg: &str) {
    reject_inspected(c, f.request.clone(), msg);
}

/// Runs an inline Lean patch script against the checker's staged `lib/`
/// directory with `mkThm` and `mkMod` helpers in scope.
fn run_patch(c: &mut Checker, tag: &str, body: &str) {
    let lib = c.stage().join("lib");
    let src = format!(
        "import Lean\nopen Lean\n\
         def mkThm (n : Name) (v : Expr) : ConstantInfo := .thmInfo {{ name := n, levelParams := [], type := .const `True [], value := v, all := [n] }}\n\
         def mkMod (imps : Array Name) (cs : Array ConstantInfo) (ex : Array Name) : ModuleData := {{ isModule := false, imports := imps.map fun m => ({{ module := m }} : Import), constNames := cs.map ConstantInfo.name, constants := cs, extraConstNames := ex, entries := #[] }}\n\
         def main : IO Unit := do\n  let lib : System.FilePath := {:?}\n{body}\n",
        lib.to_string_lossy()
    );
    run_lean_script(c, tag, &c.stage().join(format!("{tag}.lean")), &src);
}

/// Registers a synthesized `.olean` module in `c`'s admitted artifact map and
/// import graph as either a foundation (`is_fnd == true`) or library module,
/// optionally wiring it as a dependency of `parent`.
fn register_mod(c: &mut Checker, parent: Option<&str>, name: &str, is_fnd: bool, deps: &[&str]) {
    use anneal_audit::{ImportEdge, ModuleArtifacts};
    let path = c.stage().join(format!("lib/{name}.olean")).to_string_lossy().into_owned();
    let arts =
        ModuleArtifacts::from_available(&BTreeMap::from([("olean", path)]), "fixture", String::new)
            .unwrap();
    let adm = c.admitted_mut().unwrap();
    adm.artifacts.insert(name.into(), arts);
    if !is_fnd {
        adm.library_modules.insert(name.into());
    }
    let edge = |m: &str| ImportEdge {
        module: m.into(),
        import_all: false,
        is_exported: true,
        is_meta: false,
    };
    let edges: Vec<_> = deps.iter().map(|d| edge(d)).collect();
    if is_fnd {
        adm.foundation_graph.insert(name.into(), edges.clone());
    }
    adm.graph.insert(name.into(), edges);
    if let Some(p) = parent {
        adm.graph.get_mut(p).unwrap().push(edge(name));
    }
}

/// Appends a forged `flip.eq_1` theorem body (`val_expr`) to `mod_name.olean`
/// while preserving `Init.Core`'s theorem header.
fn patch_flip_alt(c: &mut Checker, tag: &str, mod_name: &str, val_expr: &str) {
    let pre = c.admitted().unwrap().prefix.clone();
    run_patch(
        c,
        tag,
        &format!(
            "  initSearchPath (System.FilePath.mk {pre:?})\n  \
             let env ← importModules #[{{ module := `Init.Core }}] {{}} (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private)\n  \
             let some (.thmInfo tv) := env.checked.get.find? `flip.eq_1 | throw (IO.userError \"missing flip.eq_1\")\n  \
             let p := lib / \"{mod_name}.olean\"; let (d, _) ← readModuleData p\n  \
             let v : Expr := {val_expr}\n  \
             saveModuleData p `{mod_name} {{ d with constNames := d.constNames.push `flip.eq_1, constants := d.constants.push (.thmInfo {{ tv with value := v }}) }}",
            pre = pre.to_string_lossy(),
        ),
    );
}

/// Verifies rejection of `.proof` collisions against imported source IR
/// helpers, ill-typed second-module proof alternates behind valid stored
/// theorems, and synthetic `.foundation` `extraConstNames` collisions or
/// `.library` IR provenance mismatches.
#[test]
fn target_audit_rejects_proof_ir_and_cross_proof_forgeries() {
    use anneal_audit::InspectorRequest;

    // 1. `.proof` declaration colliding with `.source` `extraConstNames` IR
    //    helper.
    let f_ir = Fixture::new(PROOF);
    let mut c_ir = f_ir.accepted_checker();
    run_patch(
        &mut c_ir,
        "forge-proof-ir",
        "  let cp := lib / \"Captured.olean\"; let (cd, _) ← readModuleData cp\n  \
         saveModuleData cp `Captured { cd with extraConstNames := cd.extraConstNames.push `Ghost.irHelper }\n  \
         let pp := lib / \"Proof.olean\"; let (pd, _) ← readModuleData pp\n  \
         saveModuleData pp `Proof { pd with constNames := pd.constNames.push `Ghost.irHelper, constants := pd.constants.push (mkThm `Ghost.irHelper (.const `True.intro [])) }",
    );
    rej(&mut c_ir, &f_ir, "target declaration Ghost.irHelper collides with imported IR helper");

    // 2. Two `.proof` modules: ill-typed `ci` in second module behind valid
    //    `stored`.
    let mut f_dup = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\nimport ProofHelper\ntheorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    f_dup.set(
        "ProofHelper",
        TargetRole::Proof,
        "prelude\nimport Expected\ntheorem ProofHelper.shared : True := True.intro\n",
    );
    let mut c_dup = f_dup.accepted_checker();
    run_patch(
        &mut c_dup,
        "forge-dup",
        "  let pp := lib / \"Proof.olean\"; let (pd, _) ← readModuleData pp\n  \
         saveModuleData pp `Proof { pd with constNames := pd.constNames.push `ProofHelper.shared, constants := pd.constants.push (mkThm `ProofHelper.shared (.const `Bool.true [])) }",
    );
    let err = c_dup
        .inspect(InspectorRequest::TargetAudit { request: f_dup.request.clone() })
        .unwrap_err();
    assert_eq!(err.code, 2, "{err}");
    assert_eq!(err.phase, "target-audit", "{err}");
    assert!(
        err.message.contains("alternate pinned theorem proof check ProofHelper.shared"),
        "{err}"
    );

    // 3. Synthetic `.foundation` `extraConstNames` collision and `.library`
    //    IR-only provenance mismatch (`LibFExtra.h` lives strictly in
    //    `LibFExtra.extraConstNames` so `checkExtraConstNoCheckedCollision`
    //    cannot mask the foundation provenance guard).
    for (sym, is_lib, msg) in [
        ("True.intro", false, "uninventoried kernel compiler helper True.intro"),
        ("LibFExtra.h", true, "IR helper provenance mismatch LibFExtra.h"),
    ] {
        let f = Fixture::new(PROOF);
        let mut c = f.accepted_checker();
        run_patch(
            &mut c,
            &format!("forge-fnd-{is_lib}"),
            &format!(
                "  if {is_lib} then saveModuleData (lib / \"LibFExtra.olean\") `LibFExtra (mkMod #[`Init.Core] #[] #[`LibFExtra.h])\n  \
                 let imps := if {is_lib} then #[`Init.Core, `LibFExtra] else #[`Init.Core]\n  \
                 saveModuleData (lib / \"ZZZFExtra.olean\") `ZZZFExtra (mkMod imps #[] #[`{sym}])",
            ),
        );
        if is_lib {
            register_mod(&mut c, None, "LibFExtra", false, &["Init.Core"]);
        }
        let deps: &[&str] = if is_lib { &["Init.Core", "LibFExtra"] } else { &["Init.Core"] };
        register_mod(&mut c, None, "ZZZFExtra", true, deps);
        rej(&mut c, &f, msg);
    }
}

/// Verifies rejection of obscured `.library` alternate exports referencing
/// `.source` declarations, universe-polymorphic `Proof`/`Expected`/`Spec`
/// roots, and declaration origin mismatches across proof modules.
#[test]
fn target_audit_rejects_library_source_edges_and_universe_forgeries() {
    // 1. An obscured `.library` alternate export referencing a `.source`
    //    declaration fails closed via `libraryExports`: `Expected` (with role
    //    `.source .expected`) imports `LibEdge2` and overwrites `LibEdge1.thm`
    //    with the clean `True.intro` body via `subsumesInfo`, so `stored` is
    //    clean and `storedRoleMap[LibEdge1.thm] == .source .expected` (which
    //    allows `.source .capture`). Only the `libraryExports` alternate-export
    //    edge guard rejects `LibEdge2`'s `.library -> .source .capture` edge.
    let f_lib = Fixture::new(PROOF);
    let mut c_lib = f_lib.accepted_checker();
    run_patch(
        &mut c_lib,
        "forge-lib-src-alt",
        "  saveModuleData (lib / \"LibEdge1.olean\") `LibEdge1 (mkMod #[`Init.Core] #[mkThm `LibEdge1.thm (.const `True.intro [])] #[])\n  \
         let badVal := Expr.letE `_c (mkApp (.const `BitVec []) (mkNatLit 8)) (.const `Captured.program []) (.const `True.intro []) false\n  \
         saveModuleData (lib / \"LibEdge2.olean\") `LibEdge2 (mkMod #[`Init.Core, `Captured] #[mkThm `LibEdge1.thm badVal] #[])\n  \
         let cp := lib / \"Captured.olean\"; let (cd, _) ← readModuleData cp; saveModuleData cp `Captured { cd with imports := cd.imports.push { module := `LibEdge1 } }\n  \
         let ep := lib / \"Expected.olean\"; let (ed, _) ← readModuleData ep\n  \
         saveModuleData ep `Expected { ed with imports := ed.imports.push { module := `LibEdge2 }, constNames := ed.constNames.push `LibEdge1.thm, constants := ed.constants.push (mkThm `LibEdge1.thm (.const `True.intro [])) }\n  \
         let pp := lib / \"Proof.olean\"; let (pd, _) ← readModuleData pp\n  \
         let pc := pd.constants.map fun ci => match ci with | .thmInfo t => if t.name == `Proof.verify then .thmInfo { t with value := Expr.letE `_l (.const `True []) (.const `LibEdge1.thm []) t.value false } else ci | _ => ci\n  \
         saveModuleData pp `Proof { pd with constants := pc }",
    );
    register_mod(&mut c_lib, Some("Captured"), "LibEdge1", false, &["Init.Core"]);
    register_mod(&mut c_lib, Some("Expected"), "LibEdge2", false, &["Init.Core", "Captured"]);
    rej(
        &mut c_lib,
        &f_lib,
        "installed library LibEdge1.thm references target source Captured.program",
    );

    // 2. Universe-polymorphic `Proof.verify.{u}`, `Expected.claim.{u}`, and
    //    canonical `Spec.specs.{u}` fail closed.
    Fixture::new("prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\ntheorem Proof.verify.{u} : Expected.claim := let _ : PUnit.{u + 1} := PUnit.unit.{u + 1}; And.intro rfl BitVec.and_self\n")
        .reject_audit("target and Expected must have no universe parameters");

    let mut f_exp = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\ntheorem Proof.verify : Expected.claim.{0} := And.intro rfl BitVec.and_self\n",
    );
    f_exp.set("Expected", TargetRole::Expected, "prelude\nimport Captured\nimport Spec\ndef Expected.claim.{u} : Prop := let _ : PUnit.{u + 1} := PUnit.unit.{u + 1}; Trusted.MirSemantics.UnitTheorem (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n");
    f_exp.reject_audit("target and Expected must have no universe parameters");

    let mut f_spec = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\ntheorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    f_spec.set("Spec", TargetRole::Specification, "prelude\nimport Model\ndef Spec.specs.{u} (p : BitVec 8) : Prop := let _ : PUnit.{u + 1} := PUnit.unit.{u + 1}; BitVec.and p p = p\n");
    f_spec.set("Expected", TargetRole::Expected, "prelude\nimport Captured\nimport Spec\ndef Expected.claim : Prop := Trusted.MirSemantics.UnitTheorem (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs.{0})\n");
    f_spec.reject_audit("canonical input has universe parameters Spec.specs");

    // 3. `Proof.verify` originating from `ProofHelper` when `theorem_module`
    //    is `Proof` fails closed on origin mismatch.
    let mut f_orig = Fixture::new(
        "prelude\nimport Expected\nimport ProofHelper\ntheorem Proof.other : True := True.intro\n",
    );
    f_orig.set("ProofHelper", TargetRole::Proof, "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\ntheorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n");
    f_orig.reject_audit("incorrect target/expected declaration origin");
}

/// Verifies rejection of unreferenced `.source .specification` alternates
/// (`flip.eq_1`) referencing `autoParam`, `Lean.Syntax.missing`, or transitive
/// `dbgTrace` helpers.
#[test]
fn target_audit_rejects_spec_alternate_escapes() {
    // `.source .specification` unreferenced alternate (`flip.eq_1`) referencing
    // `autoParam`, `Lean.Syntax.missing`, or transitive `dbgTrace` fails.
    for (tag, expr, msg) in [
        (
            "autoparam",
            "Expr.letE `_a (mkApp2 (.const `autoParam [.zero]) (.const `True []) (.const `Lean.Name.anonymous [])) (.const `True.intro []) tv.value false",
            "specification declaration flip.eq_1 cannot reference autoParam",
        ),
        (
            "syntax",
            "Expr.letE `_s (.const `Lean.Syntax []) (.const `Lean.Syntax.missing []) tv.value false",
            "specification declaration flip.eq_1 cannot reference Lean.Syntax.missing",
        ),
        (
            "dbg",
            "Expr.letE `_d (.const `Nat []) (mkApp (.const `Model.dbgHelper []) (mkNatLit 0)) tv.value false",
            "specification transitively references disallowed constant dbgTrace",
        ),
    ] {
        let mut f = Fixture::new(PROOF);
        f.set(
            "Model",
            TargetRole::Model,
            "prelude\nimport Init.Data.BitVec.Basic\ndef Model.dbgHelper (n : Nat) : Nat := dbgTrace \"x\" (fun _ => n)\n\
             namespace Trusted.MirSemantics\nstructure Crate where\n  program : BitVec 8\n  specs : BitVec 8 → Prop\n\
             def UnitTheorem (c : Crate) : Prop := c.program.toNat = 7 ∧ c.specs c.program\n",
        );
        let mut c = f.accepted_checker();
        patch_flip_alt(&mut c, &format!("forge-spec-{tag}"), "Spec", expr);
        rej(&mut c, &f, msg);
    }
}
