// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pass-1 replay, reachability, and vetted-isolation tests for C++ semantics.

use super::*;

pub(super) fn trusted_cpp_semantics_pass1_replay_reachability_and_vetted_isolation() {
    let checkout = repo_root();
    let mut fix = TempFixture::new(Some(HEADER));
    // `Anneal.PureLift.CppBridge` is left out: it imports `Trusted.MirModel`,
    // and loading any MIR module makes the checker require the whole MIR
    // weakest-precondition stack. The repository `anneal-audit` run replays
    // it.
    let copied = copy_import_closure(
        &checkout,
        &fix.root,
        &["Trusted.CppSemantics", "Anneal.CppEquiv", "Anneal.CppEquivCanaries"],
    );
    for module in CPP_TRUSTED_MODULES {
        assert!(copied.contains(module), "fixture closure is missing {module}: {copied:?}");
    }
    let mut checker = Checker::new(&fix.root, None).unwrap();
    checker.set_require_mir_wp(false);
    let report = checker.run().unwrap();
    assert_eq!(report["replay"], json!(true), "{report}");
    for ax in report["axioms"].as_array().unwrap() {
        let ax = ax.as_str().unwrap();
        assert!(
            ax != "sorryAx" && !ax.starts_with("Trusted.") && !ax.starts_with("Anneal."),
            "unexpected axiom {ax} in Trusted.CppSemantics closure: {report}"
        );
    }

    // Every declaration of the six modules carries the module's
    // `candidate:refinement` tier.
    let decls = report["declarations"].as_array().unwrap();
    let cpp_decls: BTreeSet<&str> = decls
        .iter()
        .filter(|d| CPP_TRUSTED_MODULES.iter().any(|m| d["module"] == json!(m)))
        .map(|d| {
            assert_eq!(d["trustStatus"], json!("candidate:refinement"), "{d}");
            d["name"].as_str().unwrap()
        })
        .collect();
    for expected in [
        "Trusted.CppAst.CppProgram",
        "Trusted.CppAst.CppProjElem.bitfield",
        "Trusted.CppAst.CppExpr.bitCast",
        "Trusted.CppAst.CppStmt.zeroInit",
        "Trusted.CppSemantics.evalStep",
        "Trusted.CppSemantics.CppProfileRung0",
        "Trusted.CppSemantics.CppEnvelopeTheorem",
    ] {
        assert!(cpp_decls.contains(expected), "missing {expected} in {cpp_decls:?}");
    }

    // Zero dead code: every `Trusted.Cpp*` declaration must be reachable over
    // `anneal-audit` inventory `dependencies` from the planned root. A
    // Lean-generated auxiliary (a constructor, or a name whose last component
    // is a generated suffix such as `rec`, `injEq`, or `_sunfold`) counts as
    // reachable when the declaration it was generated for is reachable.
    let deps: BTreeMap<&str, Vec<&str>> = decls
        .iter()
        .map(|d| {
            let ds = d["dependencies"].as_array().unwrap();
            (d["name"].as_str().unwrap(), ds.iter().map(|x| x.as_str().unwrap()).collect())
        })
        .collect();
    let kinds: BTreeMap<&str, &str> =
        decls.iter().map(|d| (d["name"].as_str().unwrap(), d["kind"].as_str().unwrap())).collect();
    let mut reachable = BTreeSet::new();
    let mut queue = VecDeque::from(["Trusted.CppSemantics.CppEnvelopeTheorem"]);
    while let Some(n) = queue.pop_front() {
        if reachable.insert(n) {
            queue.extend(deps.get(n).into_iter().flatten().copied());
        }
    }
    // Lean-reserved auxiliary suffixes. `elim`, `ctorElim`, `ctorElimType`, and
    // `eq` are not reserved names on their own, so they count only under the
    // declaration Lean generates them for: a constructor (`C.elim`), an
    // inductive (`T.ctorElim`, `T.ctorElimType`), or a `brecOn` auxiliary
    // (`T.brecOn.eq`).
    let has_numeric_suffix = |s: &str, prefix: &str| {
        s.strip_prefix(prefix)
            .is_some_and(|rest| !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()))
    };
    let is_generated = |parent: &str, last: &str| {
        let parent_kind = kinds.get(parent).copied();
        has_numeric_suffix(last, "match_")
            || has_numeric_suffix(last, "proof_")
            || has_numeric_suffix(last, "eq_")
            || has_numeric_suffix(last, "_cstage")
            || has_numeric_suffix(last, "_sizeOf_")
            || [
                "_default",
                "eq_def",
                "eq_unfold",
                "splitter",
                "_sunfold",
                "_unary",
                "_mutual",
                "_sizeOf_inst",
                "_flat_ctor",
                "rec",
                "recOn",
                "casesOn",
                "below",
                "brecOn",
                "binductionOn",
                "ibelow",
                "noConfusion",
                "noConfusionType",
                "ctorIdx",
                "inj",
                "injEq",
                "sizeOf_spec",
            ]
            .contains(&last)
            || (last == "elim" && parent_kind == Some("constructor"))
            || (["ctorElim", "ctorElimType"].contains(&last) && parent_kind == Some("inductive"))
            || (last == "eq" && parent.ends_with(".brecOn"))
    };
    // Constructors need no exemption: the inventory lists an inductive's
    // constructors among its dependencies. Only a constructor of a generated
    // auxiliary inductive (such as `CppReaches.below`) climbs with it.
    let unreachable: Vec<&&str> = cpp_decls
        .iter()
        .filter(|n| {
            let mut cur: &str = n;
            loop {
                if reachable.contains(cur) {
                    return false;
                }
                let Some((parent, last)) = cur.rsplit_once('.') else { return true };
                let generated_ctor = kinds.get(cur) == Some(&"constructor")
                    && parent.rsplit_once('.').is_some_and(|(pp, pl)| is_generated(pp, pl));
                if !(is_generated(parent, last) || generated_ctor) {
                    return true;
                }
                cur = parent;
            }
        })
        .collect();
    assert!(
        unreachable.is_empty(),
        "Trusted.Cpp* declarations unreachable from \
         Trusted.CppSemantics.CppEnvelopeTheorem: {unreachable:?}"
    );

    // Non-vacuously inspect the compiled `.olean` files: no trusted or theory
    // module emits a `partial` / `._unsafe_rec` constant, and the theory
    // module contains the determinism and C-ABI linking theorems.
    let stage = checker.stage().to_path_buf();
    let mut oleans: Vec<(String, Vec<&str>)> = CPP_TRUSTED_MODULES
        .iter()
        .map(|m| {
            let rel = m.replace('.', "/");
            (stage.join(format!("lib/{rel}.olean")).to_string_lossy().into_owned(), vec![])
        })
        .collect();
    oleans.push((
        stage.join("theory-lib/Anneal/CppEquiv.olean").to_string_lossy().into_owned(),
        vec![
            "Anneal.CppEquiv.cppTerminates_of_trace",
            "Anneal.CppEquiv.BiTotalEquiv",
            "Anneal.CppEquiv.mkCAbiSimConv",
            "Anneal.CppEquiv.mkCAbiSimConv_rejects_cxxItanium",
        ],
    ));
    oleans.push((
        stage.join("theory-lib/Anneal/CppEquivCanaries.olean").to_string_lossy().into_owned(),
        CPP_CANARIES.to_vec(),
    ));
    let check_script = stage.join("CheckCppOleans.lean");
    run_lean_script(&mut checker, "check-cpp-oleans", &check_script, &olean_check_script(&oleans));

    // Negative: a `vetted` module attempting to import `Trusted.CppSemantics`
    // (`candidate:refinement`) fails closed in `"preflight"`.
    fs::write(
        fix.root.join("trusted/lean/Trusted/VettedImportsCppSemantics.lean"),
        "-- anneal-trust-tier: vetted\n\
         module\n\
         prelude\n\
         public import Init.NotationExtra\n\
         public import Trusted.CppSemantics\n",
    )
    .unwrap();
    let err = fix.check_expected(Some(1), Some("preflight"), Some(false)).unwrap_err();
    assert!(
        err.message.contains(
            "vetted module Trusted.VettedImportsCppSemantics cannot import \
             candidate:refinement module Trusted.CppSemantics"
        ),
        "{err}"
    );
}
