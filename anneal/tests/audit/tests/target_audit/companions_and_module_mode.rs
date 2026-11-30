// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `.olean` companion handling and `module`-mode targets.

use super::*;

/// Craft header-chained 88-byte synthetic `.olean.server` and `.olean.private`
/// companions for `primary_path` under `stage_dir/lib/{stem}.olean.*`. The
/// companions satisfy the v2 header prefix and 64 KiB base-address chaining
/// checks in `validateTargetArtifactPreImport`, but abort inside
/// `CompactedRegion.read` (exit code 2) if `importEnv` mmaps them without a
/// pre-import policy rejection.
fn craft_chained_olean_companions(
    stage_dir: &Path,
    primary_path: &str,
    stem: &str,
) -> (String, String) {
    let raw = fs::read(primary_path).unwrap();
    assert!(raw.len() >= 88);
    let base0 = u64::from_le_bytes(raw[80..88].try_into().unwrap());
    let align64k = |n: u64| (n + 0xffff) & !0xffff;
    let base1 = align64k(base0 + raw.len() as u64);
    let mut srv = Vec::with_capacity(88);
    srv.extend_from_slice(&raw[..80]);
    srv.extend_from_slice(&base1.to_le_bytes());
    let base2 = align64k(base1 + srv.len() as u64);
    let mut prv = Vec::with_capacity(88);
    prv.extend_from_slice(&raw[..80]);
    prv.extend_from_slice(&base2.to_le_bytes());
    let srv_path = stage_dir.join(format!("lib/{stem}.olean.server"));
    let prv_path = stage_dir.join(format!("lib/{stem}.olean.private"));
    fs::write(&srv_path, srv).unwrap();
    fs::write(&prv_path, prv).unwrap();
    (
        srv_path.to_string_lossy().into_owned(),
        prv_path.to_string_lossy().into_owned(),
    )
}

/// `"target-export"` and `"target-audit"` must validate `.olean*` companion
/// headers, 64 KiB base-address chaining, and primary-part `isModule` policy
/// *before* `importEnv` mmaps `.olean.server` / `.olean.private` regions:
/// - swapped `.olean.server` or `.olean.private` on `Trusted.*` (`Model`) or
///   `Anneal.*` (`Proof`) fails closed with a policy error (zero `SIGSEGV`);
/// - non-`module` `Trusted.*` or `Anneal.*` paired with companion parts (even
///   with matching header prefix and chained 64 KiB base addresses) fails
///   closed with `"companion artifact parts unsupported"` before `importEnv`.
#[test]
fn target_export_and_audit_reject_swapped_companions_and_non_module_bundled_companions() {
    use anneal_audit::ModuleArtifacts;
    use std::collections::BTreeMap;

    let mut f = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         import Anneal.HelperA\nimport Anneal.HelperB\nimport Anneal.NonMod\n\
         theorem Proof.verify : Expected.claim :=\n\
         (fun _ _ _ => And.intro rfl BitVec.and_self) Anneal.HelperA.ok Anneal.HelperB.ok Anneal.NonMod.ok\n",
    );
    f.request.modules.retain(|m| m.module != "Model");
    f.set(
        "Trusted.ModA",
        TargetRole::Model,
        "module\nprelude\npublic import Init.Data.BitVec.Basic\n\
         @[expose] public section\n\
         namespace Trusted.MirSemantics\n\
         structure Crate where\n  program : BitVec 8\n  specs : BitVec 8 → Prop\n\
         def UnitTheorem (c : Crate) : Prop := c.program.toNat = 7 ∧ c.specs c.program\n\
         end Trusted.MirSemantics\n\
         end\n",
    );
    f.set(
        "Trusted.ModB",
        TargetRole::Model,
        "module\nprelude\npublic import Init.Core\n\
         @[expose] public section\n\
         def Trusted.ModB.val : Nat := 99\n\
         end\n",
    );
    f.set(
        "Trusted.NonMod",
        TargetRole::Model,
        "prelude\nimport Init.Core\ndef Trusted.NonMod.val : Nat := 1\n",
    );
    f.set(
        "Anneal.HelperA",
        TargetRole::Proof,
        "module\nprelude\npublic import Init.Core\n\
         public section\ntheorem Anneal.HelperA.ok : True := True.intro\nend\n",
    );
    f.set(
        "Anneal.HelperB",
        TargetRole::Proof,
        "module\nprelude\npublic import Init.Core\n\
         public section\ntheorem Anneal.HelperB.ok : True := True.intro\nend\n",
    );
    f.set(
        "Anneal.NonMod",
        TargetRole::Proof,
        "prelude\nimport Init.Core\ntheorem Anneal.NonMod.ok : True := True.intro\n",
    );
    f.set(
        "Captured",
        TargetRole::Capture,
        "prelude\nimport Trusted.ModA\nimport Trusted.ModB\nimport Trusted.NonMod\n\
         def Captured.program : BitVec 8 := BitVec.ofNat 8 7\n",
    );
    f.set(
        "Spec",
        TargetRole::Specification,
        "prelude\nimport Trusted.ModA\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    );

    let mut checker = f.cargo_checker();
    let baseline = checker.run_target(&f.request).unwrap();
    assert_eq!(baseline["replay"], true);
    assert_eq!(baseline["exactType"], true);

    let orig_artifacts = checker.admitted().unwrap().artifacts.clone();
    let get_parts = |name: &str| -> Vec<String> {
        orig_artifacts
            .get(name)
            .unwrap_or_else(|| panic!("missing artifacts for {name}"))
            .olean_parts
            .clone()
    };

    let mod_a = get_parts("Trusted.ModA");
    let mod_b = get_parts("Trusted.ModB");
    let helper_a = get_parts("Anneal.HelperA");
    let helper_b = get_parts("Anneal.HelperB");
    assert_eq!(mod_a.len(), 3, "expected 3-part module for Trusted.ModA");
    assert_eq!(mod_b.len(), 3, "expected 3-part module for Trusted.ModB");
    assert_eq!(helper_a.len(), 3, "expected 3-part module for Anneal.HelperA");
    assert_eq!(helper_b.len(), 3, "expected 3-part module for Anneal.HelperB");

    let build_arts = |p0: &str, p1: &str, p2: &str| -> ModuleArtifacts {
        let mut avail = BTreeMap::new();
        avail.insert("olean", p0.to_owned());
        avail.insert("olean.server", p1.to_owned());
        avail.insert("olean.private", p2.to_owned());
        ModuleArtifacts::from_available(&avail, "fixture", || "missing".into()).unwrap()
    };

    // 1. Swapped `.olean.server` on `Trusted.ModA` (Model) fails closed before
    //    `importEnv` without SIGSEGV.
    checker.admitted_mut().unwrap().artifacts = orig_artifacts.clone();
    checker
        .admitted_mut()
        .unwrap()
        .artifacts
        .insert("Trusted.ModA".into(), build_arts(&mod_a[0], &mod_b[1], &mod_a[2]));
    let err = checker.inspect_target(&f.request).unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert!(
        err.message
            .contains("mismatched olean companion base address in Trusted.ModA"),
        "{err}"
    );

    // 2. Swapped `.olean.server` on `Anneal.HelperA` (Proof) fails closed in
    //    `"target-export"`.
    checker.admitted_mut().unwrap().artifacts = orig_artifacts.clone();
    checker.admitted_mut().unwrap().artifacts.insert(
        "Anneal.HelperA".into(),
        build_arts(&helper_a[0], &helper_b[1], &helper_a[2]),
    );
    let err = checker.inspect_target(&f.request).unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert_eq!(err.phase, "target-audit", "{err}");
    assert!(
        err.message
            .contains("mismatched olean companion base address in Anneal.HelperA"),
        "{err}"
    );

    // 3. Swapped `.olean.private` on `Anneal.HelperA` (Proof) fails closed in
    //    `"target-export"` without SIGSEGV.
    checker.admitted_mut().unwrap().artifacts = orig_artifacts.clone();
    checker.admitted_mut().unwrap().artifacts.insert(
        "Anneal.HelperA".into(),
        build_arts(&helper_a[0], &helper_a[1], &helper_b[2]),
    );
    let err = checker.inspect_target(&f.request).unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert_eq!(err.phase, "target-audit", "{err}");
    assert!(
        err.message
            .contains("mismatched olean companion base address in Anneal.HelperA"),
        "{err}"
    );

    let stage_dir = checker.stage().to_path_buf();

    // 4. Non-`module` `Trusted.NonMod` (`Model`, `expectedIsModule = false`)
    //    paired with header-chained 3-part companions fails closed pre-import
    //    on part count (`validateTargetArtifactParts`) before `importEnv`.
    let non_mod_model = get_parts("Trusted.NonMod");
    let (nm_srv, nm_prv) =
        craft_chained_olean_companions(&stage_dir, &non_mod_model[0], "Trusted/NonMod");
    checker.admitted_mut().unwrap().artifacts = orig_artifacts.clone();
    checker.admitted_mut().unwrap().artifacts.insert(
        "Trusted.NonMod".into(),
        build_arts(&non_mod_model[0], &nm_srv, &nm_prv),
    );
    let err = checker.inspect_target(&f.request).unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert!(
        err.message
            .contains("companion artifact parts unsupported in Trusted.NonMod"),
        "{err}"
    );

    // 5. Non-`module` `Anneal.NonMod` (`Proof`, `expectedIsModule = false`)
    //    paired with header-chained 3-part companions fails closed pre-import
    //    in `"target-export"` on part count before `importEnv`.
    let non_mod_proof = get_parts("Anneal.NonMod");
    let (ap_srv, ap_prv) =
        craft_chained_olean_companions(&stage_dir, &non_mod_proof[0], "Anneal/NonMod");
    checker.admitted_mut().unwrap().artifacts = orig_artifacts;
    checker.admitted_mut().unwrap().artifacts.insert(
        "Anneal.NonMod".into(),
        build_arts(&non_mod_proof[0], &ap_srv, &ap_prv),
    );
    let err = checker.inspect_target(&f.request).unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert_eq!(err.phase, "target-audit", "{err}");
    assert!(
        err.message
            .contains("companion artifact parts unsupported in Anneal.NonMod"),
        "{err}"
    );
}

#[path = "companions_and_module_mode/module_mode.rs"]
mod module_mode;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn craft_chained_olean_companions_aligns_copies_prefix_and_guards_len() {
        let dir = tempfile::tempdir().unwrap();
        let lib = dir.path().join("lib");
        fs::create_dir_all(&lib).unwrap();

        let check = |name: &str, len: usize, base0: u64, exp1: u64, exp2: u64| {
            let prim = dir.path().join(format!("{name}.olean"));
            let mut raw: Vec<u8> = (0..len).map(|i| (i * 7 + 3) as u8).collect();
            raw[80..88].copy_from_slice(&base0.to_le_bytes());
            fs::write(&prim, &raw).unwrap();
            let (sp, pp) = craft_chained_olean_companions(dir.path(), prim.to_str().unwrap(), name);
            assert_eq!(sp, format!("{}/{name}.olean.server", lib.display()));
            assert_eq!(pp, format!("{}/{name}.olean.private", lib.display()));
            let (sb, pb) = (fs::read(&sp).unwrap(), fs::read(&pp).unwrap());
            assert_eq!((sb.len(), pb.len()), (88, 88));
            assert_eq!((&sb[..80], &pb[..80]), (&raw[..80], &raw[..80]));
            assert_eq!(&sb[80..88], &exp1.to_le_bytes());
            assert_eq!(&pb[80..88], &exp2.to_le_bytes());
        };
        check("Exact88", 88, 0x30_0000, 0x31_0000, 0x32_0000);
        check("Unaligned", 89, 0x10_ffa8, 0x12_0000, 0x13_0000);
        check("Aligned", 0x1_0000, 0x20_0000, 0x21_0000, 0x22_0000);

        let short = dir.path().join("short.olean");
        fs::write(&short, [0u8; 87]).unwrap();
        let (d, p) = (dir.path(), short.to_str().unwrap());
        let bad = std::panic::catch_unwind(|| craft_chained_olean_companions(d, p, "S"));
        assert!(bad.is_err());
    }
}
