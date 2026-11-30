// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Module-level trust tiers and namespace hygiene.

use super::*;

#[path = "trust_tiers/audit_and_namespace.rs"]
mod audit_and_namespace;
#[path = "trust_tiers/preflight.rs"]
mod preflight;

/// Verifies module-level trust-tier non-contamination (both syntactic
/// `"preflight"` and compiled `.olean` `"audit"`) and `Trusted` namespace
/// hygiene:
/// - A `vetted` module importing a `candidate:<feature>` module—whether or not
///   it references any candidate constant—is rejected during `"preflight"`
///   before Lean compiles the file.
/// - Bypassing `"preflight"` to present a compiled `.olean` with a
///   declaration-free `vetted -> candidate` import is still rejected by
///   `RepoOrigin.importViolation?` in `"audit"`, and a forged `.olean` whose
///   header omits the import while referencing a candidate constant is still
///   rejected by `RepoOrigin.edgeViolation?`.
/// - A `vetted` umbrella importing only `vetted` submodules, with a
///   `candidate:<feature>` module importing a `vetted` submodule and
///   `theory/Anneal.lean` importing both directly, passes `"audit"`.
/// - A `theory/Anneal.lean` module attempting to declare a constant inside the
///   reserved `Trusted` namespace (or an `opaque` constant) is rejected during
///   `"audit"`.
#[test]
fn enforces_module_level_trust_tiers_and_namespace_hygiene() {
    preflight::check_preflight_tier_isolation();
    audit_and_namespace::check_audit_tiers_and_namespace_hygiene();
}

fn wf(dir: &Path, name: &str, body: impl AsRef<[u8]>) -> PathBuf {
    let p = dir.join(name);
    fs::write(&p, body).unwrap();
    p
}

/// Checks all six `CandidateFeature` tiers, `opaque` in `vetted`, and
/// preflight role/tier/collision gates across submodules and `theory/`.
#[test]
fn enforces_candidate_features_vetted_opaque_and_preflight_role_gates() {
    let fix = TempFixture::new(Some(&format!(
        "{HEADER}namespace Trusted\ndef baseVal : Nat := 1\nend Trusted\n"
    )));
    let (tr, th) = (fix.root.join("trusted/lean/Trusted"), fix.root.join("theory"));
    fs::create_dir_all(&tr).unwrap();
    fs::create_dir_all(&th).unwrap();
    let (t, h) = ("-- anneal-trust-tier:", "prelude\nimport Init.NotationExtra\n");
    for (f, body) in [
        (
            "VettedSub.lean",
            format!("{t} vetted\n{h}namespace Trusted\nopaque vettedOpq : Nat := 0\nend Trusted\n"),
        ),
        (
            "CandAst.lean",
            format!(
                "{t} candidate:mir_ast\n{h}import Trusted\nnamespace Trusted\ndef candAst : Nat := baseVal\nend Trusted\n"
            ),
        ),
        (
            "CandMem.lean",
            format!(
                "{t} candidate:memory\n{h}import Trusted.CandAst\nnamespace Trusted\ndef candMem : Nat := candAst\nend Trusted\n"
            ),
        ),
        (
            "CandMem2.lean",
            format!(
                "{t} candidate:memory\n{h}import Trusted.VettedSub\nnamespace Trusted\ndef candMem2 : Nat := 2\nend Trusted\n"
            ),
        ),
    ] {
        wf(&tr, f, body);
    }
    for s in [
        "CandStep:step_result",
        "CandRef:refinement",
        "CandCap:rustc_capture",
        "CandSem:mir_semantics",
    ] {
        let (stem, feat) = s.split_once(':').unwrap();
        wf(&tr, &format!("{stem}.lean"), format!("{t} candidate:{feat}\n{h}"));
    }
    wf(
        &th,
        "Anneal.lean",
        "prelude\nimport Trusted\nimport Trusted.CandMem2\nnamespace Anneal\ndef t : Nat := Trusted.candMem2\nend Anneal\n",
    );
    let mut checker = fix.checker();
    checker.set_require_mir_wp(false);
    let rep = checker.run().unwrap();
    assert_eq!(rep["vettedModules"], json!(["Trusted", "Trusted.VettedSub"]));
    assert_eq!(
        rep["candidateFeatures"],
        json!({
            "memory": ["Trusted.CandMem", "Trusted.CandMem2"],
            "mir_ast": ["Trusted.CandAst"],
            "mir_semantics": ["Trusted.CandSem"],
            "refinement": ["Trusted.CandRef"],
            "rustc_capture": ["Trusted.CandCap"],
            "step_result": ["Trusted.CandStep"],
        })
    );
    let decls = rep["declarations"].as_array().unwrap();
    assert!(decls.iter().any(|d| d["name"] == "Trusted.vettedOpq" && d["trustStatus"] == "vetted"));
    assert!(
        decls
            .iter()
            .any(|d| d["name"] == "Trusted.candAst" && d["trustStatus"] == "candidate:mir_ast")
    );

    let pf = fix.root.join("pf_extra");
    fs::create_dir_all(&pf).unwrap();
    let c = "prelude\nimport Init.Core\n";
    let pb = wf(&pf, "b.lean", format!("{t} vetted\n{c}"));
    let pc = wf(&pf, "c.lean", format!("{t} candidate:mir_ast\n{c}"));
    let pm = wf(&pf, "m.lean", format!("{t} vetted\n{c}import Trusted.CandAst\n"));
    let pt = wf(&pf, "t.lean", format!("  {t} vetted\n{c}"));
    let pmiss = wf(&pf, "miss.lean", c);
    let pbad = wf(&pf, "bad.lean", format!("{t} candidate:nope\n{c}"));
    let mut chk_pf = |srcs: &[(&str, &PathBuf)], base: &[(&str, &PathBuf)], msg: &str| {
        let e = checker
            .inspect(InspectorRequest::Preflight {
                sources: srcs.iter().map(|(m, p)| ((*m).to_string(), (*p).clone())).collect(),
                base_trusted_sources: base
                    .iter()
                    .map(|(m, p)| ((*m).to_string(), (*p).clone()))
                    .collect(),
                allow_local_semireducible: true,
            })
            .unwrap_err();
        assert_eq!((e.code, e.phase.as_str()), (1, "preflight"), "{e}");
        assert!(e.message.contains(msg), "expected {msg:?} in {e}");
    };
    chk_pf(&[("Anneal.BadTier", &pt)], &[], "only allowed in Trusted modules (Anneal.BadTier)");
    chk_pf(&[("Trusted.MissingTier", &pmiss)], &[], "missing `-- anneal-trust-tier: vetted`");
    chk_pf(&[("Trusted.BadTier", &pbad)], &[], "invalid trust tier candidate:nope");
    chk_pf(
        &[("Trusted.VettedMid", &pm), ("Trusted.CandAst", &pc)],
        &[],
        "cannot import candidate:mir_ast",
    );
    chk_pf(&[("Init.Core", &pmiss)], &[("Trusted.Base", &pb)], "Init.Core collides with base");
    fs::write(th.join("Anneal.lean"), fs::read(&pt).unwrap()).unwrap();
    let e_run = checker.run().unwrap_err();
    assert_eq!((e_run.code, e_run.phase.as_str()), (1, "preflight"));
    assert!(e_run.message.contains("trust tier directive is only allowed in Trusted modules"));
}

/// Checks Pass 1 `"audit"` tier map validation, `Trusted -> theory` header and
/// edge isolation, `_root_.Trusted` spoofing, `opaque` outside `Trusted`,
/// reserved target namespaces, and `unsafe` `Trusted` declarations.
#[test]
fn enforces_pass1_audit_tiers_theory_isolation_and_submodule_guards() {
    let fix = TempFixture::new(Some(&format!(
        "{HEADER}namespace Trusted\nopaque secret : Nat := 0\nend Trusted\n"
    )));
    fs::create_dir_all(fix.root.join("theory")).unwrap();
    fs::write(fix.root.join("theory/Anneal.lean"), b"prelude\nimport Trusted\n").unwrap();
    let mut c = fix.checker();
    c.set_require_mir_wp(false);
    c.run().unwrap();
    let st = c.stage().to_path_buf();
    let (src, lib, h) = (st.join("src/forged"), st.join("lib"), "prelude\nimport Init.Core\n");
    for (m, imps, body) in [
        (
            "Anneal.Helper",
            &[][..],
            &format!("{h}namespace Anneal.Helper\ndef val : Nat := 7\nend Anneal.Helper\n"),
        ),
        (
            "Anneal.Spoof",
            &[],
            &format!(
                "{h}namespace _root_.Trusted.Sub\ndef spoof : Nat := 0\nend _root_.Trusted.Sub\n"
            ),
        ),
        ("Anneal.Opq", &[], &format!("{h}opaque subOpq : Nat := 0\n")),
        ("Anneal.ExpOpq", &["Trusted"], &format!("{h}import Trusted\nexport Trusted (secret)\n")),
        ("Trusted.CandRef", &[], &h.to_owned()),
        ("Trusted.VetImp", &["Anneal.Helper"], &format!("{h}import Anneal.Helper\n")),
        ("Trusted.CandImp", &["Anneal.Helper"], &format!("{h}import Anneal.Helper\n")),
        ("Trusted.Spec", &[], &format!("{h}namespace Spec\ndef fakeSpec : Nat := 0\nend Spec\n")),
        ("Trusted.Unsafe", &[], &format!("{h}unsafe def bad : Nat := 0\n")),
    ] {
        compile_forged_module(&mut c, &src, &lib, imps, m, body);
    }
    let (ov, oc) = (lib.join("Trusted/ForgedV.olean"), lib.join("Trusted/ForgedC.olean"));
    let script = format!(
        "import Lean.Environment\nopen Lean\ndef main : IO Unit := do\n for (p, m, n) in [({:?}, `Trusted.ForgedV, `ForgedV.x), ({:?}, `Trusted.ForgedC, `ForgedC.x)] do\n  let ci : ConstantInfo := .defnInfo {{ name := n, levelParams := [], type := .const `Nat [], value := .const `Anneal.Helper.val [], hints := .abbrev, safety := .safe, all := [n] }}\n  saveModuleData (System.FilePath.mk p) m {{ isModule := false, imports := #[{{ module := `Init.Core }}], constNames := #[n], constants := #[ci], extraConstNames := #[], entries := #[] }}\n",
        ov.to_string_lossy(),
        oc.to_string_lossy()
    );
    run_lean_script(
        &mut c,
        "gen-forged-theory-edges",
        &st.join("gen_forged_theory_edges.lean"),
        &script,
    );
    let edge = ImportEdge {
        module: "Init.Core".into(),
        import_all: false,
        is_exported: true,
        is_meta: false,
    };
    for (m, out) in [("Trusted.ForgedV", &ov), ("Trusted.ForgedC", &oc)] {
        let arts = ModuleArtifacts::from_available(
            &BTreeMap::from([("olean", out.to_string_lossy().into_owned())]),
            "test",
            String::new,
        )
        .unwrap();
        let adm = c.admitted_mut().unwrap();
        adm.graph.insert(m.to_string(), vec![edge.clone()]);
        adm.artifacts.insert(m.to_string(), arts);
    }
    let (g, a) = {
        let adm = c.admitted().unwrap();
        (adm.graph.clone(), adm.artifacts.clone())
    };
    let mut chk = |tr: &[&str], th: &[&str], tiers: &[(&str, TrustTier)], msg: &str| {
        let adm = c.admitted_mut().unwrap();
        let keep = |x: &String| {
            adm.foundation_graph.contains_key(x)
                || tr.contains(&x.as_str())
                || th.contains(&x.as_str())
        };
        adm.graph = g.clone();
        adm.graph.retain(|m, _| keep(m));
        adm.artifacts = a.clone();
        adm.artifacts.retain(|m, _| keep(m));
        let e = c
            .inspect(InspectorRequest::Audit {
                trusted: tr.iter().map(|s| (*s).to_string()).collect(),
                theory: th.iter().map(|s| (*s).to_string()).collect(),
                module_tiers: tiers.iter().map(|(m, t)| ((*m).to_string(), *t)).collect(),
            })
            .unwrap_err();
        assert_eq!((e.code, e.phase.as_str()), (1, "audit"), "{e}");
        assert!(e.message.contains(msg), "expected {msg:?} in {e}");
    };
    let (v, ast, mem) = (
        TrustTier::Vetted,
        TrustTier::Candidate(CandidateFeature::MirAst),
        TrustTier::Candidate(CandidateFeature::Memory),
    );
    let th = &["Anneal", "Anneal.Helper"];
    chk(&["Trusted", "Trusted.CandRef"], &["Anneal"], &[("Trusted", v)], "missing trust tier");
    chk(
        &["Trusted"],
        &["Anneal"],
        &[("Trusted", v), ("Anneal", v)],
        "trust tier declared for non-Trusted module Anneal",
    );
    chk(
        &["Trusted"],
        &["Anneal", "Anneal.Spoof"],
        &[("Trusted", v)],
        "non-Trusted module Anneal.Spoof cannot declare constant _root_.Trusted.Sub.spoof in Trusted namespace",
    );
    chk(&["Trusted"], &["Anneal", "Anneal.Opq"], &[("Trusted", v)], "not allowed outside Trusted");
    chk(&["Trusted"], &["Anneal", "Anneal.ExpOpq"], &[("Trusted", v)], "opaque export target");
    let mut chk_tr = |m: &str, th_mods: &[&str], t: TrustTier, msg: &str| {
        chk(&["Trusted", m], th_mods, &[("Trusted", v), (m, t)], msg);
    };
    chk_tr("Trusted.VetImp", th, v, "cannot import non-Trusted module Anneal.Helper");
    chk_tr("Trusted.CandImp", th, ast, "cannot import non-Trusted module Anneal.Helper");
    chk_tr("Trusted.ForgedV", th, v, "ForgedV.x references Anneal.Helper.val from non-Trusted");
    chk_tr("Trusted.ForgedC", th, mem, "ForgedC.x references Anneal.Helper.val from non-Trusted");
    chk_tr("Trusted.Spec", &["Anneal"], ast, "Spec.fakeSpec in reserved kernel namespace Spec");
    chk_tr("Trusted.Unsafe", &["Anneal"], v, "unsafe/partial Trusted declaration bad");
}
