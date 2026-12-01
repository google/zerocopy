// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Seam 4b `--allow-unstable-feature` and hard-ban floor tests.

use super::*;

/// Seam 4b: `--allow-unstable-feature` admits exactly the named unstable
/// features (recording what the operator allowed, what the crate enabled, and
/// which enabled features `rustc` marks incomplete), never the hard-ban floor,
/// and keeps `-Zallow-features` enforcing the allowlist under active
/// `cfg_attr`.
pub(super) fn seam_4b_operator_allowed_unstable_features() {
    let selected = "pub fn selected(x: u64) -> u64 { x }\n";

    // Allowed and enabled: recorded as allowed and observed.
    let doc_cfg = Capture::new(format!("#![feature(doc_cfg)]\n{selected}").as_bytes());
    let out = doc_cfg
        .selected_command()
        .arg("--allow-unstable-feature=doc_cfg")
        .output()
        .expect("capture allowed doc_cfg");
    assert!(out.status.success(), "{out:?}");
    let configuration = &doc_cfg.manifest()["configuration"];
    assert_eq!(configuration["allowed_unstable_features"], json!(["doc_cfg"]));
    assert_eq!(configuration["observed_unstable_features"], json!(["doc_cfg"]));
    assert!(configuration.get("incomplete_observed_unstable_features").is_none());
    assert!(configuration.get("stabilized_features_present").is_none());

    // Allowed but unused: recorded as allowed only. Repeated and
    // comma-separated flags normalize to one sorted list.
    let unused = Capture::new(selected.as_bytes());
    let out = unused
        .selected_command()
        .arg("--allow-unstable-feature=doc_cfg,allocator_api")
        .arg("--allow-unstable-feature")
        .arg("doc_cfg")
        .output()
        .expect("capture unused allowlist");
    assert!(out.status.success(), "{out:?}");
    let configuration = &unused.manifest()["configuration"];
    assert_eq!(configuration["allowed_unstable_features"], json!(["allocator_api", "doc_cfg"]));
    assert!(configuration.get("observed_unstable_features").is_none());

    // Incomplete features stay admissible but are flagged.
    let incomplete = Capture::new(format!("#![feature(specialization)]\n{selected}").as_bytes());
    let out = incomplete
        .selected_command()
        .arg("--allow-unstable-feature=specialization")
        .output()
        .expect("capture allowed specialization");
    assert!(out.status.success(), "{out:?}");
    let configuration = &incomplete.manifest()["configuration"];
    assert_eq!(configuration["observed_unstable_features"], json!(["specialization"]));
    assert_eq!(configuration["incomplete_observed_unstable_features"], json!(["specialization"]));

    // Naming an already-stabilized feature is harmless: it is allowed but
    // never observed, and the attribute is recorded as stabilized.
    let stabilized = Capture::new(format!("#![feature(doc_alias)]\n{selected}").as_bytes());
    let out = stabilized
        .selected_command()
        .arg("--allow-unstable-feature=doc_alias")
        .output()
        .expect("capture allowed stabilized feature");
    assert!(out.status.success(), "{out:?}");
    let configuration = &stabilized.manifest()["configuration"];
    assert_eq!(configuration["allowed_unstable_features"], json!(["doc_alias"]));
    assert!(configuration.get("observed_unstable_features").is_none());
    assert_eq!(configuration["stabilized_features_present"], json!(["doc_alias"]));

    // Features outside the operator's list still fail closed, including under
    // an active `cfg_attr` and for library features.
    for (label, src) in [
        ("cfg_attr allocator_api", "#![cfg_attr(all(), feature(allocator_api))]\n"),
        ("lib ptr_metadata", "#![feature(doc_cfg, ptr_metadata)]\n"),
    ] {
        let fixture = Capture::new(format!("{src}{selected}").as_bytes());
        let out = fixture
            .selected_command()
            .arg("--allow-unstable-feature=doc_cfg")
            .output()
            .expect("capture feature outside allowlist");
        let needle = if label.starts_with("lib") { "ptr_metadata" } else { "allocator_api" };
        assert_refused(label, &fixture, &out, "unsupported", needle);
    }

    // The hard-ban floor cannot be allowed, whether or not the crate enables
    // the feature.
    for banned in
        ["rustc_attrs", "rustc_private", "ergonomic_clones", "custom_mir", "core_intrinsics"]
    {
        for src in [selected.to_owned(), format!("#![feature({banned})]\n{selected}")] {
            let fixture = Capture::new(src.as_bytes());
            let out = fixture
                .selected_command()
                .arg(format!("--allow-unstable-feature=doc_cfg,{banned}"))
                .output()
                .expect("capture hard-banned feature");
            assert_refused(banned, &fixture, &out, "unsupported", "cannot be allowed");
        }
    }

    // Malformed names and `--stdlib-crate` conflicts are usage errors.
    for args in [
        vec!["--allow-unstable-feature=*"],
        vec!["--allow-unstable-feature=Doc_cfg"],
        vec!["--allow-unstable-feature=doc_cfg,"],
        vec!["--allow-unstable-feature=doc-cfg"],
        vec!["--allow-unstable-feature=doc_cfg", "--stdlib-crate=core"],
    ] {
        let fixture = Capture::new(selected.as_bytes());
        let out = fixture.selected_command().args(&args).output().expect("capture bad usage");
        assert_eq!(out.status.code(), Some(2), "{args:?}: {out:?}");
        assert_eq!(status(&out)["status"], "tool_failed", "{args:?}");
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn operator_unstable_rejects_empty_digit_leading_and_missing_flag_values() {
    let fixture_src = b"pub fn id(x: u32) -> u32 { x }\n";

    // Reject empty, whitespace, leading-digit, leading-underscore, and
    // empty-segment `--allow-unstable-feature` values at CLI parsing.
    for raw in ["", " ", "0doc", "_doc", ",doc_cfg", "doc_cfg, ", "doc_cfg,,f16"] {
        let fixture = Capture::new(fixture_src);
        let arg = format!("--allow-unstable-feature={raw}");
        let out = fixture.selected_command().arg(&arg).output().expect("capture bad usage");
        assert_eq!(out.status.code(), Some(2), "{arg}: {out:?}");
        assert_eq!(status(&out)["status"], "tool_failed", "{arg}");
        fixture.assert_no_capture_artifacts();
    }

    // Missing value after trailing `--allow-unstable-feature` is a usage error.
    let fixture = Capture::new(fixture_src);
    let out = fixture
        .selected_command()
        .arg("--allow-unstable-feature")
        .output()
        .expect("capture missing value");
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    fixture.assert_no_capture_artifacts();
}

#[test]
fn operator_unstable_records_digits_stabilized_and_cfg_attr_gates() {
    // Digit names (`f16`), multiple incomplete gates, unused entries, and
    // stabilized gates (`doc_alias`) are sorted and recorded cleanly.
    let multi = concat!(
        "#![feature(doc_cfg, specialization, generic_const_exprs, f16, doc_alias)]\n",
        "pub fn selected(x: u32) -> u32 { x }\n",
    );
    let fixture = Capture::new(multi.as_bytes());
    let out = fixture
        .selected_command()
        .arg(
            "--allow-unstable-feature=specialization,f16,allocator_api,doc_cfg,generic_const_exprs",
        )
        .output()
        .expect("capture multi feature");
    assert!(out.status.success(), "{out:?}");
    let manifest = fixture.manifest();
    let cfg = &manifest["configuration"];
    assert_eq!(
        cfg["allowed_unstable_features"],
        serde_json::json!([
            "allocator_api",
            "doc_cfg",
            "f16",
            "generic_const_exprs",
            "specialization"
        ]),
    );
    assert_eq!(
        cfg["observed_unstable_features"],
        serde_json::json!(["doc_cfg", "f16", "generic_const_exprs", "specialization"]),
    );
    assert_eq!(
        cfg["incomplete_observed_unstable_features"],
        serde_json::json!(["generic_const_exprs", "specialization"]),
    );
    assert_eq!(cfg["stabilized_features_present"], serde_json::json!(["doc_alias"]));

    // Only active `#![cfg_attr(..., feature(...))]` arms need admission.
    let cfg_gated = concat!(
        "#![cfg_attr(opt_spec, feature(specialization))]\n",
        "#![cfg_attr(not(opt_spec), feature(doc_cfg))]\n",
        "pub fn selected(x: u32) -> u32 { x }\n",
    );
    let inactive = Capture::new(cfg_gated.as_bytes());
    let ok_out = inactive
        .selected_command()
        .arg("--allow-unstable-feature=doc_cfg")
        .output()
        .expect("capture inactive cfg_attr");
    assert!(ok_out.status.success(), "{ok_out:?}");
    let m_inactive = inactive.manifest();
    assert_eq!(
        m_inactive["configuration"]["observed_unstable_features"],
        serde_json::json!(["doc_cfg"]),
    );
    assert!(m_inactive["configuration"]["incomplete_observed_unstable_features"].is_null());

    let active = Capture::new(cfg_gated.as_bytes());
    let fail_out = active
        .selected_command()
        .args(["--cfg=opt_spec", "--allow-unstable-feature=doc_cfg"])
        .output()
        .expect("capture active cfg_attr");
    assert_refused(
        "active cfg_attr unallowed",
        &active,
        &fail_out,
        "unsupported",
        "specialization",
    );
}

#[test]
fn operator_unstable_reports_sorted_banned_and_plural_disallowed() {
    let clean = Capture::new(b"pub fn selected(x: u32) -> u32 { x }\n");
    let banned_out = clean
        .selected_command()
        .arg("--allow-unstable-feature=doc_cfg,rustc_private,ergonomic_clones,custom_mir")
        .output()
        .expect("capture multiple banned");
    assert_refused(
        "multiple banned",
        &clean,
        &banned_out,
        "unsupported",
        "custom_mir, ergonomic_clones, rustc_private",
    );

    // Multiple unallowed features trigger the plural refusal diagnostic.
    let plural =
        Capture::new(b"#![feature(doc_cfg, ptr_metadata)]\npub fn selected(x: u32) -> u32 { x }\n");
    let plural_out = plural.selected_command().output().expect("capture plural disallowed");
    assert_refused(
        "plural disallowed",
        &plural,
        &plural_out,
        "unsupported",
        "#![feature(doc_cfg, ptr_metadata)] are unsupported",
    );

    // Unadmitted `ergonomic_clones` includes the `optimize_use_clone` note.
    let erg =
        Capture::new(b"#![feature(ergonomic_clones)]\npub fn selected(x: u32) -> u32 { x }\n");
    let erg_out = erg.selected_command().output().expect("capture ergonomic_clones");
    assert_refused("ergonomic_clones note", &erg, &erg_out, "unsupported", "optimize_use_clone");
}
