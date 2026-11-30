// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Receipt parsing, tiers, conditions, and text output.

use super::*;

#[test]
fn tiers_are_ordered_and_named_round_trip() {
    for pair in Tier::ALL.windows(2) {
        assert!(pair[0] < pair[1]);
    }
    for tier in Tier::ALL {
        assert_eq!(Tier::from_name(tier.name()), Some(tier));
    }
    assert_eq!(Tier::from_name("proven"), None);
    let proven: Vec<Tier> = Tier::ALL.into_iter().filter(|t| t.is_proven()).collect();
    assert_eq!(proven, [Tier::ProvenConditional, Tier::ProvenClosed]);
}

#[test]
fn receipt_tracks_only_functions_with_bodies() {
    let r = parse(&receipt_json(&["a"]));
    assert_eq!(r.crate_name.as_deref(), Some("demo"));
    assert_eq!(r.functions.iter().map(String::as_str).collect::<Vec<_>>(), ["a", "b", "c"]);
    assert_eq!(r.selected.iter().map(String::as_str).collect::<Vec<_>>(), ["a"]);
    assert_eq!(conditions(&r), ["selected_unit_scope"]);
}

#[test]
fn whole_crate_profile_v1_receipt_discloses_no_condition() {
    assert!(conditions(&parse(&crate_receipt_json())).is_empty());
}

#[test]
fn receipt_conditions_follow_disclosed_signals() {
    let mut r = crate_receipt_json();
    r["experimental"] = json!(true);
    assert_eq!(conditions(&parse(&r)), ["candidate_tier_model"]);

    let mut r = crate_receipt_json();
    r["audit"]["canonicalRoot"] = json!("Trusted.MirSemantics.CrateTheoremV2");
    assert_eq!(conditions(&parse(&r)), ["caller_memory_thread_isolation", "unbridged_semantics"]);

    // Profile v1 that leaves correspondence to a repository check discloses
    // it; Profile v2 already discloses unbridged semantics instead.
    let decoupled = json!({"applicable": false, "reason": "checked elsewhere"});
    let mut r = crate_receipt_json();
    r["correspondence_provenance"] = decoupled.clone();
    assert_eq!(conditions(&parse(&r)), ["correspondence_not_bound"]);
    r["audit"]["canonicalRoot"] = json!("Trusted.MirSemantics.CrateTheoremV2");
    assert_eq!(conditions(&parse(&r)), ["caller_memory_thread_isolation", "unbridged_semantics"]);

    let mut r = crate_receipt_json();
    r["status"] = json!("tainted_crate_verified");
    r["taint_reasons"] = json!(["unpinned_lean", "unsandboxed_elaboration"]);
    assert_eq!(conditions(&parse(&r)), ["taint:unpinned_lean", "taint:unsandboxed_elaboration"]);

    let mut r = crate_receipt_json();
    r["horizon"] = json!({"kind": "bounded", "k": 8});
    r["model_system_relation"] = json!({"kind": "none", "direction": "forward"});
    r["correspondence_provenance"] = json!({
        "tcb_shims": [
            {"id": "pin", "status": "proved"},
            {"id": "seam", "status": "assumed"},
        ],
        "taint_reasons": ["assumed_seams_present"],
    });
    assert_eq!(
        conditions(&parse(&r)),
        [
            "bounded_horizon:8",
            "correspondence_taint:assumed_seams_present",
            "correspondence_tcb_shim:assumed:seam",
            "model_system_relation:none",
        ]
    );
    r["horizon"] = json!({"kind": "unbounded"});
    r["model_system_relation"] = json!({"kind": "simulation", "direction": "forward"});
    r["correspondence_provenance"] = json!({});
    assert!(conditions(&parse(&r)).is_empty());

    let mut r = crate_receipt_json();
    r["tcb_shims"] = json!([
        {"id": "capture", "kind": "capture_driver", "status": "proved"},
        {"id": "seam", "kind": "assumed_seam", "status": "assumed"},
        {"id": "patch", "kind": "upstream_bugfix_patch", "status": "tested"},
    ]);
    assert_eq!(conditions(&parse(&r)), ["tcb_shim:assumed:seam", "tcb_shim:tested:patch"]);
}

#[test]
fn sorry_and_nonfoundation_axioms_make_a_proof_incomplete() {
    let mut r = crate_receipt_json();
    r["status"] = json!("tainted_crate_verified");
    r["taint_reasons"] = json!(["sorry_in_proof"]);
    let incomplete = |r: &Value| match parse(r).discharge {
        Some(Discharge::Incomplete(reasons)) => reasons.into_iter().collect::<Vec<_>>(),
        other => panic!("expected an incomplete discharge, got {other:?}"),
    };
    assert_eq!(incomplete(&r), ["sorry_in_proof"]);

    // A `sorryDeclarations` entry counts even without the taint.
    let mut r = crate_receipt_json();
    r["audit"]["sorryDeclarations"] = json!(["Proof.verify"]);
    assert_eq!(incomplete(&r), ["sorry_in_proof"]);

    let mut r = crate_receipt_json();
    r["sorry_declarations"] = json!(["Proof.helper"]);
    assert_eq!(incomplete(&r), ["sorry_in_proof"]);

    let mut r = crate_receipt_json();
    r["audit"]["axioms"] = json!(["propext", "sorryAx"]);
    assert_eq!(incomplete(&r), ["sorry_in_proof"]);

    let mut r = crate_receipt_json();
    r["audit"]["axioms"] = json!(["propext", "Proof.cheat"]);
    assert_eq!(incomplete(&r), ["nonfoundation_axiom:Proof.cheat"]);

    let mut r = crate_receipt_json();
    r["audit"]["replay"] = json!(false);
    r["audit"]["exactType"] = json!(false);
    assert_eq!(incomplete(&r), ["inexact_theorem_type", "no_kernel_replay"]);

    // A theorem the ledger does not know proves nothing it can interpret.
    let mut r = crate_receipt_json();
    r["audit"]["canonicalRoot"] = json!("Trusted.MirSemantics.SomethingElse");
    assert_eq!(incomplete(&r), ["unrecognized_canonical_root"]);
    let ledger = build(&[input("r.json", Input::Receipt(parse(&r)))], None, false).unwrap();
    assert_eq!(ledger.items["rust-path-v1::a"].tier, Tier::Deferred);
    assert_eq!(ledger.count(Tier::ProvenClosed), 0);
}

#[test]
fn canonical_root_must_match_scope() {
    for (mut r, root) in [
        (crate_receipt_json(), "Trusted.MirSemantics.UnitTheorem"),
        (crate_receipt_json(), "Trusted.MirSemantics.UnitTheoremV2"),
        (crate_receipt_json(), "Trusted.Framework.UnitMirEnvelopeTheorem"),
        (receipt_json(&["a"]), "Trusted.MirSemantics.CrateTheorem"),
        (receipt_json(&["a"]), "Trusted.MirSemantics.CrateTheoremV2"),
        (receipt_json(&["a"]), "Trusted.Framework.CrateMirEnvelopeTheorem"),
    ] {
        r["audit"]["canonicalRoot"] = json!(root);
        let err = Receipt::from_json(&r).unwrap_err();
        assert!(err.contains("disagrees with scope kind"), "{err}");
    }
    let mut r = receipt_json(&["a"]);
    r["audit"]["canonicalRoot"] = json!("Trusted.MirSemantics.UnitTheoremV2");
    assert_eq!(
        conditions(&parse(&r)),
        ["caller_memory_thread_isolation", "selected_unit_scope", "unbridged_semantics"]
    );

    // Envelope canonical roots require `spec_closure_sha256`,
    // `audit.specificationEnvelope`, and `audit.mirProfileVersion` in {1, 2}.
    let clean_env = json!({
        "entries": [{
            "identity": "rust-path-v1::a",
            "is_unsafe": false,
            "terminates": true,
            "no_unwind": true,
            "no_abort": true,
            "require_inhabited": true
        }],
        "stubs": [],
        "refutations": [],
        "claim_shapes": ["forallSafety", "termination"],
        "gaps": ["unverifiedDownstream(rustc_mir_opt)"],
        "law_heads": [],
        "has_step_bounds": false
    });
    let mut env_v1 = crate_receipt_json();
    env_v1["audit"]["canonicalRoot"] = json!("Trusted.Framework.CrateMirEnvelopeTheorem");
    assert!(Receipt::from_json(&env_v1).unwrap_err().contains("spec_closure_sha256"));
    env_v1["spec_closure_sha256"] = json!(SHA_1);
    assert!(Receipt::from_json(&env_v1).unwrap_err().contains("specificationEnvelope"));
    env_v1["audit"]["specificationEnvelope"] = clean_env.clone();
    assert!(Receipt::from_json(&env_v1).unwrap_err().contains("mirProfileVersion"));
    env_v1["audit"]["mirProfileVersion"] = json!(1);
    assert!(conditions(&parse(&env_v1)).is_empty());

    // Non-empty `refutations` fails closed.
    let mut env_refut = env_v1.clone();
    env_refut["audit"]["specificationEnvelope"]["refutations"] = json!(["rust-path-v1::bad"]);
    assert!(Receipt::from_json(&env_refut).unwrap_err().contains("refutations"));

    // `waivedInhabitation(...)` in gaps or `require_inhabited: false` on an
    // entry surfaces as a condition visible to tier classification and ratchet.
    let clean_ledger =
        build(&[input("clean.json", Input::Receipt(parse(&env_v1)))], None, false).unwrap();
    let baseline = Baseline::from_json(&clean_ledger.to_json()).unwrap();
    assert_eq!(clean_ledger.items["rust-path-v1::a"].tier, Tier::ProvenClosed);

    let mut waived_gap = env_v1.clone();
    waived_gap["audit"]["specificationEnvelope"]["gaps"] =
        json!(["waivedInhabitation(rust-path-v1::a)", "unverifiedDownstream(rustc_mir_opt)"]);
    assert_eq!(conditions(&parse(&waived_gap)), ["waived_inhabitation:rust-path-v1::a"]);
    let waived_ledger =
        build(&[input("waived.json", Input::Receipt(parse(&waived_gap)))], None, false).unwrap();
    assert_eq!(waived_ledger.items["rust-path-v1::a"].tier, Tier::ProvenConditional);
    assert!(ratchet(&baseline, &waived_ledger)
        .unwrap()
        .iter()
        .any(|f| f.contains("proven_closed -> proven_conditional")));

    // Even if `gaps` omits `waivedInhabitation`, `require_inhabited: false` on
    // an entry still forces the condition.
    let mut waived_entry = env_v1.clone();
    waived_entry["audit"]["specificationEnvelope"]["entries"][0]["require_inhabited"] =
        json!(false);
    assert_eq!(conditions(&parse(&waived_entry)), ["waived_inhabitation:rust-path-v1::a"]);

    // `stubs` and `assumedExternalCallee` / `configuredReferenceScope` gaps
    // also surface as conditions.
    let mut env_gaps = env_v1.clone();
    env_gaps["audit"]["specificationEnvelope"]["stubs"] = json!(["rust-path-v1::ext"]);
    env_gaps["audit"]["specificationEnvelope"]["gaps"] = json!(["configuredReferenceScope(core)"]);
    assert_eq!(
        conditions(&parse(&env_gaps)),
        ["assumed_external_callee:rust-path-v1::ext", "configured_reference_scope:core"]
    );

    let mut env_v2 = receipt_json(&["a"]);
    env_v2["audit"]["canonicalRoot"] = json!("Trusted.Framework.UnitMirEnvelopeTheorem");
    env_v2["spec_closure_sha256"] = json!(SHA_1);
    env_v2["audit"]["specificationEnvelope"] = clean_env;
    env_v2["audit"]["specificationEnvelope"]["gaps"] = json!([
        "selectedUnitScope",
        "unbridgedSemantics(mir_profile_v2)",
        "callerMemoryThreadIsolation(mir_profile_v2)",
        "unverifiedDownstream(rustc_mir_opt)"
    ]);
    env_v2["audit"]["mirProfileVersion"] = json!(2);
    assert_eq!(
        conditions(&parse(&env_v2)),
        ["caller_memory_thread_isolation", "selected_unit_scope", "unbridged_semantics"]
    );
    // Upgrading a legacy `UnitTheoremV2` baseline to `UnitMirEnvelopeTheorem`
    // with `selectedUnitScope` must not trigger a ratchet regression.
    let mut legacy_v2 = receipt_json(&["a"]);
    legacy_v2["audit"]["canonicalRoot"] = json!("Trusted.MirSemantics.UnitTheoremV2");
    let legacy_ledger =
        build(&[input("legacy.json", Input::Receipt(parse(&legacy_v2)))], None, false).unwrap();
    let legacy_base = Baseline::from_json(&legacy_ledger.to_json()).unwrap();
    let env_v2_ledger =
        build(&[input("env.json", Input::Receipt(parse(&env_v2)))], None, false).unwrap();
    assert!(
        ratchet(&legacy_base, &env_v2_ledger).unwrap().is_empty(),
        "unexpected ratchet diff: {:?}",
        ratchet(&legacy_base, &env_v2_ledger)
    );

    // `callerRawPtrAliasing(...)` normalizes to `caller_raw_ptr_aliasing`.
    let mut env_v2_raw = env_v2.clone();
    env_v2_raw["audit"]["specificationEnvelope"]["gaps"] = json!([
        "selectedUnitScope",
        "unbridgedSemantics(mir_profile_v2)",
        "callerMemoryThreadIsolation(mir_profile_v2)",
        "callerRawPtrAliasing(mir_profile_v2)"
    ]);
    assert_eq!(
        conditions(&parse(&env_v2_raw)),
        [
            "caller_memory_thread_isolation",
            "caller_raw_ptr_aliasing",
            "selected_unit_scope",
            "unbridged_semantics"
        ]
    );
}

#[test]
fn correspondence_qualifiers_claim_and_relation_are_conditions() {
    // The shape of Pass 2 provenance (correspondence provenance schema v3).
    // A partial gate leaves `taint_reasons` empty.
    let provenance = |scope_kind: &str| {
        json!({
            "schema_version": 3,
            "claim_kind": "exact_refines",
            "model_system_relation": {
                "kind": "simulation",
                "qualifier": "lock_step",
                "direction": "bidirectional",
                "licensed_claim_shapes": ["forall_safety"],
            },
            "tcb_shims": [],
            "taint_reasons": [],
            "qualifiers": {"choice_total": true, "assumed_seams": [], "scope_kind": scope_kind},
        })
    };
    let with = |p: Value| {
        let mut r = crate_receipt_json();
        r["correspondence_provenance"] = p;
        r
    };
    let full = with(provenance("full_gate"));
    assert!(conditions(&parse(&full)).is_empty());
    let full = [input("full.json", Input::Receipt(parse(&full)))];
    let baseline = Baseline::from_json(&build(&full, None, false).unwrap().to_json()).unwrap();
    let closed_to_conditional =
        "regressed: rust-path-v1::a: proven_closed -> proven_conditional".to_owned();

    let partial = with(provenance("partial_gate"));
    assert_eq!(conditions(&parse(&partial)), ["correspondence_scope:partial_gate"]);
    let inputs = [input("partial.json", Input::Receipt(parse(&partial)))];
    let ledger = build(&inputs, None, false).unwrap();
    assert_eq!(ledger.items["rust-path-v1::a"].tier, Tier::ProvenConditional);
    assert_eq!(build(&inputs, None, true).unwrap().items["rust-path-v1::a"].tier, Tier::Assumed);
    assert!(ratchet(&baseline, &ledger).unwrap().contains(&closed_to_conditional));

    // Only `exact_refines` is unconditional.
    let mut p = provenance("full_gate");
    p["claim_kind"] = json!("sound_refines");
    p["model_system_relation"]["direction"] = json!("forward");
    let sound = with(p);
    assert_eq!(conditions(&parse(&sound)), ["correspondence_claim:sound_refines"]);
    let inputs = [input("sound.json", Input::Receipt(parse(&sound)))];
    let ledger = build(&inputs, None, false).unwrap();
    assert!(ratchet(&baseline, &ledger).unwrap().contains(&closed_to_conditional));

    // Qualifiers imply their taint atoms even if `taint_reasons` omits them.
    let mut p = provenance("full_gate");
    p["qualifiers"]["choice_total"] = json!(false);
    p["qualifiers"]["assumed_seams"] = json!(["seam"]);
    assert_eq!(
        conditions(&parse(&with(p))),
        ["correspondence_taint:assumed_seams_present", "correspondence_taint:choice_total_false"]
    );

    let mut p = provenance("full_gate");
    p["model_system_relation"] =
        json!({"kind": "none", "direction": "forward", "licensed_claim_shapes": []});
    assert_eq!(conditions(&parse(&with(p))), ["correspondence_model_system_relation:none"]);

    let mut p = provenance("full_gate");
    p["qualifiers"] = json!({"choice_total": true});
    let err = Receipt::from_json(&with(p)).unwrap_err();
    assert!(err.contains("/correspondence_provenance/qualifiers/scope_kind"), "{err}");
    let mut p = provenance("full_gate");
    p["claim_kind"] = json!(3);
    let err = Receipt::from_json(&with(p)).unwrap_err();
    assert!(err.contains("claim_kind must be a string"), "{err}");
}

#[test]
fn text_output_escapes_control_characters() {
    let hostile = "evil\nproven_closed       rust-path-v1::forged\u{1b}[2J\u{202e}\u{2028}\u{2029}";
    let ledger = build(&[input("s.rs", spec(&[hostile]))], None, false).unwrap();
    let text = ledger.to_text();
    assert!(
        !text.contains('\u{1b}')
            && !text.contains('\u{202e}')
            && !text.contains('\u{2028}')
            && !text.contains('\u{2029}'),
        "{text:?}"
    );
    assert!(text.starts_with(
        "deferred            rust-path-v1::evil\\nproven_closed       \
         rust-path-v1::forged\\u{1b}[2J\\u{202e}\\u{2028}\\u{2029}\n"
    ));
    // The JSON ledger keeps the string as is.
    let value = ledger.to_json();
    assert_eq!(value["items"][0]["id"], json!(format!("{ID_PREFIX}{hostile}")));

    let baseline = Baseline::from_json(&value).unwrap();
    let empty = build(&[input("s.rs", spec(&[]))], None, false).unwrap();
    let findings = ratchet(&baseline, &empty).unwrap();
    assert!(findings[0].starts_with("missing: rust-path-v1::evil\\nproven_closed"), "{findings:?}");

    let mut r = receipt_json(&["a"]);
    r["status"] = json!("bad\nstatus");
    let err = Receipt::from_json(&r).unwrap_err();
    assert!(err.contains("bad\\nstatus") && !err.contains('\n'), "{err}");

    let bad_spec = Source {
        label: "bad\u{1b}[31m\nname.rs".into(),
        text: "#[anneal::spec(unknown_clause(\"\u{1b}[2J\u{202e}\u{2028}\r\"))]\npub fn f() {}\n"
            .into(),
        module: vec![],
    };
    let diag = spec_inputs(&[bad_spec]).unwrap_err();
    assert!(
        !diag.contains('\u{1b}')
            && !diag.contains('\r')
            && !diag.contains('\u{202e}')
            && !diag.contains('\u{2028}')
            && !diag.contains('\u{2029}'),
        "{diag:?}"
    );
    assert!(diag.contains("\\u{1b}[2J") && diag.contains("bad\\u{1b}[31m\\nname.rs"), "{diag}");
}

#[test]
fn instances_are_separate_items() {
    let r = parse(&instantiated_receipt_json());
    assert_eq!(
        r.selected.iter().map(String::as_str).collect::<Vec<_>>(),
        ["a", "g::<u16>", "g::<u8>"]
    );
    let ledger = build(&[input("r.json", Input::Receipt(r))], None, false).unwrap();
    let tier = |id: &str| ledger.items[id].tier;
    assert_eq!(tier("rust-path-v1::g::<u8>"), Tier::ProvenConditional);
    assert_eq!(tier("rust-path-v1::g::<u16>"), Tier::ProvenConditional);
    assert_eq!(tier("rust-path-v1::g"), Tier::Uncontracted);

    // An instance is admitted only through `scope.instantiations`, and only
    // for a census function with a body.
    let mut r = instantiated_receipt_json();
    r["scope"].as_object_mut().unwrap().remove("instantiations");
    let err = Receipt::from_json(&r).unwrap_err();
    assert!(err.contains("neither a selected census function nor an instantiation"), "{err}");
    let mut r = crate_receipt_json();
    r["scope"]["instantiations"] = json!([]);
    let err = Receipt::from_json(&r).unwrap_err();
    assert!(err.contains("not allowed on a crate receipt"), "{err}");
    let mut r = instantiated_receipt_json();
    r["selected"][1]["def_id"] = json!(5);
    let err = Receipt::from_json(&r).unwrap_err();
    assert!(err.contains("def_id 5, which is not a census function"), "{err}");
}
