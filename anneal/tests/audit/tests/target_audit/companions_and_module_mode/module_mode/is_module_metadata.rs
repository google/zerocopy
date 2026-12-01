// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Forged `isModule` artifact and missing expectation boundary checks.

use std::collections::BTreeMap;

use anneal_audit::ModuleArtifacts;

use super::*;

pub(super) fn check_is_module_expectations(mod_f: &Fixture, checker: &mut cargo_anneal::Checker) {
    // 6. Forged `isModule = false` `.olean` when `"isModule": true` is expected
    //    fails pre-import `"target-audit"` with
    //    `"non-module artifact mismatch"`.
    //    6a pairs the forged non-module `Spec.olean` with header-chained
    //    88-byte synthetic `.olean.server` & `.olean.private` companions so
    //    disabling the pre-import `expected && !actual` check in
    //    `validateTargetArtifactPreImport` either falls through to part-count
    //    rejection or aborts in `CompactedRegion.read` (exit code 2) rather
    //    than matching the post-import message; 6b also checks the 1-part case.
    let mut forged_checker = mod_f.cargo_checker();
    forged_checker.run_target(&mod_f.request).unwrap();
    let nonmod_spec_src = "prelude\nimport Model\n\
        def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n";
    let nonmod_spec_path = forged_checker.stage().join("NonModSpec.lean");
    fs::write(&nonmod_spec_path, nonmod_spec_src).unwrap();
    let hdr_json =
        forged_checker.inspect_headers(&[("Spec".into(), nonmod_spec_path.clone())]).unwrap();
    let hdrs: cargo_anneal::PreflightResult = serde_json::from_value(hdr_json).unwrap();
    forged_checker
        .compile_lean_module(
            "Spec",
            &nonmod_spec_path,
            hdrs.headers[0].imports.clone(),
            false,
            "lib",
            false,
            true,
        )
        .unwrap();
    let nonmod_olean = forged_checker
        .stage()
        .join("lib/Spec.olean")
        .to_string_lossy()
        .into_owned();
    let (forged_srv, forged_prv) =
        craft_chained_olean_companions(forged_checker.stage(), &nonmod_olean, "NonModSpec");
    let mut nonmod_chained = BTreeMap::new();
    nonmod_chained.insert("olean", nonmod_olean.clone());
    nonmod_chained.insert("olean.server", forged_srv);
    nonmod_chained.insert("olean.private", forged_prv);
    forged_checker.admitted_mut().unwrap().artifacts.insert(
        "Spec".into(),
        ModuleArtifacts::from_available(&nonmod_chained, "fixture", || "missing".into()).unwrap(),
    );
    let err = forged_checker.inspect_target(&mod_f.request).unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (1, "target-audit"), "{err}");
    assert!(err.message.contains("non-module artifact mismatch in Spec"), "{err}");

    let mut nonmod_avail = BTreeMap::new();
    nonmod_avail.insert("olean", nonmod_olean);
    forged_checker.admitted_mut().unwrap().artifacts.insert(
        "Spec".into(),
        ModuleArtifacts::from_available(&nonmod_avail, "fixture", || "missing".into()).unwrap(),
    );
    let err = forged_checker.inspect_target(&mod_f.request).unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (1, "target-audit"), "{err}");
    assert!(err.message.contains("non-module artifact mismatch in Spec"), "{err}");

    // 7. Missing `"isModule"` expectation on raw `"target-export"` request
    //    fails closed.
    let mut raw_modes = BTreeMap::new();
    for m in &mod_f.request.modules {
        if m.module != "Spec" {
            raw_modes.insert(m.module.clone(), true);
        }
    }
    let err = checker.inspect_target_with_modes(&mod_f.request, &raw_modes).unwrap_err();
    assert_eq!(err.phase, "target-audit", "{err}");
    assert!(err.message.contains("missing isModule expectation for Spec"), "{err}");
}

#[test]
fn pre_import_olean_header_layout_and_companion_part_checks() {
    let mut f = Fixture::new(
        "module\nprelude\npublic import Expected\nimport Init.Data.BitVec.Lemmas\n\
         public theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    f.set(
        "Model",
        TargetRole::Model,
        "module\nprelude\npublic import Init.Data.BitVec.Basic\n@[expose] public section\n\
         namespace Trusted.MirSemantics\nstructure Crate where\n  program : BitVec 8\n  \
         specs : BitVec 8 → Prop\ndef UnitTheorem (c : Crate) : Prop := c.program.toNat = 7 ∧ \
         c.specs c.program\nend Trusted.MirSemantics\nend\n",
    );
    f.set(
        "Captured",
        TargetRole::Capture,
        "module\nprelude\npublic import Model\n@[expose] public section\n\
         def Captured.program : BitVec 8 := BitVec.ofNat 8 7\nend\n",
    );
    f.set(
        "Spec",
        TargetRole::Specification,
        "module\nprelude\npublic import Model\n@[expose] public section\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\nend\n",
    );
    f.set(
        "Expected",
        TargetRole::Expected,
        "module\nprelude\npublic import Model\npublic import Captured\npublic import Spec\n\
         @[expose] public section\ndef Expected.claim : Prop :=\n  \
         Trusted.MirSemantics.UnitTheorem (Trusted.MirSemantics.Crate.mk Captured.program \
         Spec.specs)\nend\n",
    );

    let mut checker = f.cargo_checker();
    let base = checker.run_target(&f.request).unwrap();
    assert_eq!((&base["replay"], &base["exactType"]), (&Json::Bool(true), &Json::Bool(true)));

    let orig_arts = checker.admitted().unwrap().artifacts.clone();
    let stage = checker.stage().to_path_buf();
    let spec_parts = orig_arts["Spec"].olean_parts.clone();
    let proof_p0 = orig_arts["Proof"].olean_parts[0].clone();
    assert_eq!(spec_parts.len(), 3);
    let raw = fs::read(&spec_parts[0]).unwrap();
    let base0 = u64::from_le_bytes(raw[80..88].try_into().unwrap());
    let root_ptr = u64::from_le_bytes(raw[88..96].try_into().unwrap());
    let root_off = usize::try_from(root_ptr - base0).unwrap();
    let modes: BTreeMap<String, bool> =
        f.request.modules.iter().map(|m| (m.module.clone(), true)).collect();

    let assert_mod_err = |c: &mut cargo_anneal::Checker,
                          tgt: &str,
                          arts: ModuleArtifacts,
                          m: &BTreeMap<String, bool>,
                          code: i32,
                          needle: &str| {
        c.admitted_mut().unwrap().artifacts = orig_arts.clone();
        c.admitted_mut().unwrap().artifacts.insert(tgt.into(), arts);
        let err = c.inspect_target_with_modes(&f.request, m).unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (code, "target-audit"), "{err}");
        assert!(err.message.contains(needle), "expected {needle:?} in {err}");
    };
    let mk_arts = |ol: Vec<String>| ModuleArtifacts { olean_parts: ol, ir_parts: vec![] };
    let write_part = |name: &str, bytes: &[u8]| -> String {
        let p = stage.join(format!("lib/{name}"));
        fs::write(&p, bytes).unwrap();
        p.to_string_lossy().into_owned()
    };

    // 1. Part-count (0 `.olean` parts) and `.ir` attachment bounds on `module`.
    let ir_part = write_part("Spec.ir", b"");
    let missing = stage.join("lib/Missing.olean").to_string_lossy().into_owned();
    let ir_arts = ModuleArtifacts { olean_parts: spec_parts.clone(), ir_parts: vec![ir_part] };
    let bad_parts_msg = "companion artifact parts unsupported in Spec";
    assert_mod_err(&mut checker, "Spec", mk_arts(vec![]), &modes, 1, bad_parts_msg);
    assert_mod_err(&mut checker, "Spec", ir_arts, &modes, 1, bad_parts_msg);
    let miss_msg = "missing or unreadable artifact part";
    assert_mod_err(&mut checker, "Spec", mk_arts(vec![missing]), &modes, 2, miss_msg);

    // 2. Truncated, bad-magic, and malformed root `.olean` headers.
    let mut bad_magic = raw.clone();
    bad_magic[5] = 1;
    let mut bad_ptr = raw.clone();
    bad_ptr[88..96].copy_from_slice(&(base0 - 8).to_le_bytes());
    let mut oob_ptr = raw.clone();
    oob_ptr[88..96].copy_from_slice(&(base0 + raw.len() as u64).to_le_bytes());
    let mut low_ptr = raw.clone();
    low_ptr[88..96].copy_from_slice(&(base0 + 88).to_le_bytes());
    let mut bad_layout = raw.clone();
    bad_layout[root_off + 7] = 1;
    let mut bad_flag = raw.clone();
    bad_flag[root_off + 8 + 5 * 8] = 2;

    for (name, bytes, needle) in [
        ("Empty.olean", &[][..], "truncated olean header in Spec"),
        ("Short87.olean", &raw[..87], "truncated olean header in Spec"),
        ("BadMagic.olean", &bad_magic[..], "invalid olean v2 header in Spec"),
        ("HdrOnly88.olean", &raw[..88], "truncated olean root pointer in Spec"),
        ("BadRootPtr.olean", &bad_ptr[..], "invalid olean root pointer in Spec"),
        ("OobRootPtr.olean", &oob_ptr[..], "out-of-bounds olean root object in Spec"),
        ("LowRootPtr.olean", &low_ptr[..], "out-of-bounds olean root object in Spec"),
        ("BadLayout.olean", &bad_layout[..], "invalid olean ModuleData layout in Spec"),
        ("BadFlag.olean", &bad_flag[..], "invalid olean isModule flag in Spec"),
    ] {
        let p = write_part(name, bytes);
        assert_mod_err(&mut checker, "Spec", mk_arts(vec![p]), &modes, 1, needle);
    }
    let proof_short = write_part("ProofShort.olean", &raw[..87]);
    let p_msg = "truncated olean header in Proof";
    assert_mod_err(&mut checker, "Proof", mk_arts(vec![proof_short]), &modes, 1, p_msg);

    // 3. Companion header/base mismatches and `!expected && actual` checks.
    let mut bad_srv_hdr = fs::read(&spec_parts[1]).unwrap();
    bad_srv_hdr[10] ^= 0xff;
    let bad_hdr_p = write_part("Spec.bad_hdr.olean.server", &bad_srv_hdr);
    let bad_hdr_arts = mk_arts(vec![spec_parts[0].clone(), bad_hdr_p, spec_parts[2].clone()]);
    let hdr_msg = "mismatched olean companion header in Spec";
    assert_mod_err(&mut checker, "Spec", bad_hdr_arts, &modes, 1, hdr_msg);

    let mut bad_prv_hdr = fs::read(&spec_parts[2]).unwrap();
    bad_prv_hdr[10] ^= 0xff;
    let bad_prv_p = write_part("Spec.bad_hdr.olean.private", &bad_prv_hdr);
    let bad_prv_arts = mk_arts(vec![spec_parts[0].clone(), spec_parts[1].clone(), bad_prv_p]);
    assert_mod_err(&mut checker, "Spec", bad_prv_arts, &modes, 1, hdr_msg);

    let mut bad_srv_base = fs::read(&spec_parts[1]).unwrap();
    let srv_base = u64::from_le_bytes(bad_srv_base[80..88].try_into().unwrap());
    bad_srv_base[80..88].copy_from_slice(&(srv_base + 65536).to_le_bytes());
    let bad_base_p = write_part("Spec.bad_base.olean.server", &bad_srv_base);
    let bad_base_arts = mk_arts(vec![spec_parts[0].clone(), bad_base_p, spec_parts[2].clone()]);
    let base_msg = "mismatched olean companion base address in Spec";
    assert_mod_err(&mut checker, "Spec", bad_base_arts, &modes, 1, base_msg);

    for (role_mod, part0) in [("Spec", spec_parts[0].clone()), ("Proof", proof_p0)] {
        let mut wrong_modes = modes.clone();
        wrong_modes.insert(role_mod.into(), false);
        let msg = format!("module-system artifact unsupported in {role_mod}");
        assert_mod_err(&mut checker, role_mod, mk_arts(vec![part0]), &wrong_modes, 1, &msg);
    }

    // 4. Non-module target paired with 2-part `.olean` + `.olean.server`
    //    (without `.olean.private`) is rejected pre-import on part count.
    let mut nonmod_modes = modes;
    nonmod_modes.insert("Spec".into(), false);
    let nm_src = stage.join("NonModSpec2.lean");
    let nm_body =
        "prelude\nimport Model\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n";
    fs::write(&nm_src, nm_body).unwrap();
    let hdr_json = checker.inspect_headers(&[("Spec".into(), nm_src.clone())]).unwrap();
    let hdrs: cargo_anneal::PreflightResult = serde_json::from_value(hdr_json).unwrap();
    let imps = hdrs.headers[0].imports.clone();
    checker.compile_lean_module("Spec", &nm_src, imps, false, "lib", false, true).unwrap();
    let nm_olean = stage.join("lib/Spec.olean").to_string_lossy().into_owned();
    let (nm_srv, _) = super::super::craft_chained_olean_companions(&stage, &nm_olean, "NonMod2");
    let nm_arts = mk_arts(vec![nm_olean, nm_srv]);
    assert_mod_err(&mut checker, "Spec", nm_arts, &nonmod_modes, 1, bad_parts_msg);
}
