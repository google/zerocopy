// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Target declarations that collide with `Init.Prelude` IR-helper names.

use super::*;

pub(super) fn rejects_model_ir_helper_collision() {
    // 8. A non-proof `.source` `.olean` (`Model`) injecting a `.thmInfo` under
    //    an `Init.Prelude` `extraConstNames` IR-helper name (`mixHash._boxed`)
    //    is rejected by `targetAudit`'s `.foundation` `extraConstNames` check.
    let f_extra_src = Fixture::new(PROOF);
    let mut c_extra_src = f_extra_src.accepted_checker();
    let model_extra_olean = c_extra_src.stage().join("lib/Model.olean");
    let extra_src_script = c_extra_src.stage().join("ForgeModelExtraCollide.lean");
    run_lean_script(
        &mut c_extra_src,
        "forge-model-extra-collide",
        &extra_src_script,
        &format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               let p := System.FilePath.mk {:?}\n  \
               let (data, _) ← readModuleData p\n  \
               let badThm : ConstantInfo := .thmInfo {{\n    \
                 name := `mixHash._boxed, levelParams := [],\n    \
                 type := .const `False [], value := .const `True.intro [],\n    \
                 all := [`mixHash._boxed] }}\n  \
               saveModuleData p `Model {{ data with\n    \
                 constNames := data.constNames.push `mixHash._boxed,\n    \
                 constants := data.constants.push badThm }}\n",
            model_extra_olean.to_string_lossy()
        ),
    );
    reject_inspected(
        &mut c_extra_src,
        f_extra_src.request.clone(),
        "uninventoried kernel compiler helper mixHash._boxed",
    );
}

pub(super) fn rejects_proof_ir_helper_collision() {
    // 9. An exported `Proof` module declaring a constant under an
    //    `Init.Prelude` `extraConstNames` IR-helper name (`mixHash._boxed`) is
    //    rejected before `originOf` can misclassify it as `.foundation`.
    let f_extra_prf = Fixture::new(PROOF);
    let mut c_extra_prf = f_extra_prf.accepted_checker();
    let proof_extra_olean = c_extra_prf.stage().join("lib/Proof.olean");
    let extra_prf_script = c_extra_prf.stage().join("ForgeProofExtraCollide.lean");
    run_lean_script(
        &mut c_extra_prf,
        "forge-proof-extra-collide",
        &extra_prf_script,
        &format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               let p := System.FilePath.mk {:?}\n  \
               let (data, _) ← readModuleData p\n  \
               let badThm : ConstantInfo := .thmInfo {{\n    \
                 name := `mixHash._boxed, levelParams := [],\n    \
                 type := .const `True [], value := .const `True.intro [],\n    \
                 all := [`mixHash._boxed] }}\n  \
               saveModuleData p `Proof {{ data with\n    \
                 constNames := data.constNames.push `mixHash._boxed,\n    \
                 constants := data.constants.push badThm }}\n",
            proof_extra_olean.to_string_lossy()
        ),
    );
    reject_inspected(
        &mut c_extra_prf,
        f_extra_prf.request.clone(),
        "target declaration mixHash._boxed collides with imported IR helper",
    );
}

use anneal_audit::{ImportEdge, InspectorRequest::TargetAudit, ModuleArtifacts};

fn set_art(c: &mut Checker, name: &str, olean: &Path) {
    let map = BTreeMap::from([("olean", olean.to_string_lossy().into_owned())]);
    let arts = ModuleArtifacts::from_available(&map, "fixture", String::new).unwrap();
    c.admitted_mut().unwrap().artifacts.insert(name.into(), arts);
}

fn reg_extra(
    c: &mut Checker,
    name: &str,
    olean: &Path,
    imps: &[&str],
    fnd: bool,
    add: Option<(&str, &Path)>,
) {
    let edge = |m: &str| ImportEdge {
        module: m.into(),
        import_all: false,
        is_exported: true,
        is_meta: false,
    };
    let edges: Vec<_> = imps.iter().map(|m| edge(m)).collect();
    set_art(c, name, olean);
    let adm = c.admitted_mut().unwrap();
    if fnd {
        adm.foundation_graph.insert(name.into(), edges.clone());
    } else {
        adm.library_modules.insert(name.into());
    }
    adm.graph.insert(name.into(), edges);
    if let Some((parent, src)) = add {
        adm.graph.get_mut(parent).unwrap().push(edge(name));
        set_art(c, parent, src);
    }
}

// Verifies self-inventoried `extraConstNames` and realized compiler helpers
// across target roles alongside provenance, collision, and visibility gates.
#[test]
fn target_audit_enforces_extra_const_provenance_and_self_inventory() {
    let mut f = Fixture::new(PROOF);
    f.set(
        "Captured",
        TargetRole::Capture,
        "prelude\nimport Model\n\
         def Captured.fn (b : Bool) : Nat := match b with | true => 1 | false => 0\n\
         def Captured.irSelf._boxed : Nat := 3\n\
         def Captured.program : BitVec 8 := BitVec.ofNat 8 7\n",
    );
    f.set(
        "Expected",
        TargetRole::Expected,
        "prelude\nimport Captured\nimport Spec\n\
         theorem Expected.usesEq : Captured.fn true = 1 := Captured.fn.eq_1\n\
         def Expected.claim : Prop := Trusted.MirSemantics.UnitTheorem \
           (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n",
    );
    let mut c = f.accepted_checker();
    let st = c.stage().to_path_buf();
    let art = |m: &str| c.admitted().unwrap().artifacts[m].olean_parts[0].clone();
    let (cap_in, exp_in) = (art("Captured"), art("Expected"));
    let p = |name: &str| st.join("lib").join(name);
    let body = format!(
        "import Lean\nopen Lean in def main : IO Unit := do\n\
         let d := System.FilePath.mk {:?}\n\
         let mkD (n : Name) : ConstantInfo := .defnInfo {{ name := n, levelParams := [], \
           type := .const `Nat [], value := .lit (.natVal 0), hints := .abbrev, safety := .safe, all := [n] }}\n\
         let (cD, _) ← readModuleData (System.FilePath.mk {:?})\n\
         let (eD, _) ← readModuleData (System.FilePath.mk {:?})\n\
         saveModuleData (d / \"cap_self.olean\") `Captured {{ cD with extraConstNames := cD.extraConstNames.push `Captured.irSelf._boxed }}\n\
         saveModuleData (d / \"ZFndP.olean\") `ZFndP {{ isModule := false, imports := #[{{ module := `Init.Core }}, {{ module := `Captured }}], constNames := #[], constants := #[], extraConstNames := #[`Captured.program], entries := #[] }}\n\
         saveModuleData (d / \"ZFndC.olean\") `ZFndC {{ isModule := false, imports := #[{{ module := `Init.Core }}], constNames := #[], constants := #[], extraConstNames := #[`True.intro], entries := #[] }}\n\
         saveModuleData (d / \"exp_fp.olean\") `Expected {{ eD with imports := eD.imports.push {{ module := `ZFndP }} }}\n\
         saveModuleData (d / \"exp_fc.olean\") `Expected {{ eD with imports := eD.imports.push {{ module := `ZFndC }} }}\n\
         saveModuleData (d / \"exp_col.olean\") `Expected {{ eD with extraConstNames := eD.extraConstNames.push `Captured.program }}\n\
         saveModuleData (d / \"exp_pub.olean\") `Expected {{ eD with constNames := eD.constNames.push `Captured.fn.match_1.splitter, constants := eD.constants.push (mkD `Captured.fn.match_1.splitter) }}\n",
        st.join("lib").to_string_lossy(),
        cap_in.as_str(),
        exp_in.as_str(),
    );
    run_lean_script(&mut c, "forge-ir-prov", &st.join("ForgeIrProv.lean"), &body);
    let adm0 = c.admitted().unwrap().clone();
    set_art(&mut c, "Captured", &p("cap_self.olean"));
    let ok = c.inspect(TargetAudit { request: f.request.clone() }).unwrap();
    assert_eq!(ok["replay"], true, "{ok}");

    for (name, imps, ef, msg) in [
        ("ZFndP", &["Init.Core", "Captured"][..], "exp_fp.olean", "IR helper provenance mismatch"),
        ("ZFndC", &["Init.Core"][..], "exp_fc.olean", "uninventoried kernel compiler helper"),
    ] {
        *c.admitted_mut().unwrap() = adm0.clone();
        reg_extra(
            &mut c,
            name,
            &p(&format!("{name}.olean")),
            imps,
            true,
            Some(("Expected", &p(ef))),
        );
        reject_inspected(&mut c, f.request.clone(), msg);
    }
    for (file, msg) in [
        ("exp_col.olean", "uninventoried kernel compiler helper Captured.program"),
        ("exp_pub.olean", "reserved kernel namespace Captured"),
    ] {
        *c.admitted_mut().unwrap() = adm0.clone();
        set_art(&mut c, "Expected", &p(file));
        reject_inspected(&mut c, f.request.clone(), msg);
    }
}

// Verifies `targetAudit` and `targetExport` reject IR-suffixed namespace
// spoofing, `.library` IR-helper collisions, and mismatched `Proof`
// inventories.
#[test]
fn target_audit_rejects_forged_ir_suffix_namespaces_and_proof_export_collisions() {
    let f = Fixture::new(PROOF);
    let mut c = f.accepted_checker();
    let st = c.stage().to_path_buf();
    let art = |m: &str| c.admitted().unwrap().artifacts[m].olean_parts[0].clone();
    let p = |name: &str| st.join("lib").join(format!("{name}.olean"));
    let specs: [(&str, &str, &str, &str); 9] = [
        ("cap_p", "Captured", "`Proof.spoof._cstage1", "reserved kernel namespace Proof"),
        ("exp_t", "Expected", "`Trusted.fake._elambda_1", "in Trusted namespace"),
        ("prf_c", "Proof", "`Captured.program._cstage1", "reserved kernel namespace Captured"),
        ("prf_e", "Proof", "`Expected.claim._closed_0", "reserved kernel namespace Expected"),
        ("prf_n", "Proof", "`Nat.fake._boxed", "reserved kernel namespace Nat"),
        ("prf_t", "Proof", "`Trusted.fake._elambda_1", "in Trusted namespace"),
        ("prf_l", "Proof", "`ZZZZLibIr.h._cstage2", "collides with imported IR helper"),
        ("exp_l", "Expected", "`ZZZZLibIr.h._cstage2", "uninventoried target library"),
        ("prf_i", "Proof", "`Proof.phantom", "invalid target inventory Proof"),
    ];
    let mut body = format!(
        "import Lean\nopen Lean in def main : IO Unit := do\n\
         let d := System.FilePath.mk {:?}\n\
         let mkD (n : Name) : ConstantInfo := .defnInfo {{ name := n, levelParams := [], \
           type := .const `Nat [], value := .lit (.natVal 0), hints := .abbrev, safety := .safe, all := [n] }}\n\
         let (cD, _) ← readModuleData (System.FilePath.mk {:?})\n\
         let (eD, _) ← readModuleData (System.FilePath.mk {:?})\n\
         let (pD, _) ← readModuleData (System.FilePath.mk {:?})\n\
         saveModuleData (d / \"ZZZZLibIr.olean\") `ZZZZLibIr {{ isModule := false, imports := #[{{ module := `Init.Core }}], constNames := #[], constants := #[], extraConstNames := #[`ZZZZLibIr.h._cstage2], entries := #[] }}\n",
        st.join("lib").to_string_lossy(),
        art("Captured").as_str(),
        art("Expected").as_str(),
        art("Proof").as_str(),
    );
    for (i, &(file, modn, sym, _)) in specs.iter().enumerate() {
        let b = match modn {
            "Captured" => "cD",
            "Expected" => "eD",
            _ => "pD",
        };
        let imp = if i == 6 || i == 7 {
            format!("imports := {b}.imports.push {{ module := `ZZZZLibIr }}, ")
        } else {
            "".into()
        };
        let cs = if i == 8 {
            "".into()
        } else {
            format!(", constants := {b}.constants.push (mkD {sym})")
        };
        body.push_str(&format!("saveModuleData (d / \"{file}.olean\") `{modn} {{ {b} with {imp}constNames := {b}.constNames.push {sym}{cs} }}\n"));
    }
    run_lean_script(&mut c, "forge-ir-ns", &st.join("ForgeIrNs.lean"), &body);
    let adm0 = c.admitted().unwrap().clone();
    let lib_p = p("ZZZZLibIr");
    for (i, &(file, modn, _, msg)) in specs.iter().enumerate() {
        *c.admitted_mut().unwrap() = adm0.clone();
        if i == 6 || i == 7 {
            reg_extra(&mut c, "ZZZZLibIr", &lib_p, &["Init.Core"], false, Some((modn, &p(file))));
        } else {
            set_art(&mut c, modn, &p(file));
        }
        reject_inspected(&mut c, f.request.clone(), msg);
    }
}
