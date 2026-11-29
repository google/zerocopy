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
