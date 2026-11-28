// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Ledgers over the real `zerocopy` requests and inline specifications,
//! and receipt binding for overlapping units.

use super::*;

/// The ledger over every `zerocopy/proofs` request and every inline
/// specification in `zerocopy/src`, without receipts: each stated
/// specification is `deferred`, and the IDs that inline specifications and
/// request roots give the same function must coincide, or the ledger would
/// list one function twice.
#[test]
fn zerocopy_requests_and_inline_specs_share_item_ids() {
    let root = zerocopy();
    let mut args = vec!["--format".to_owned(), "json".to_owned()];
    let mut roots_by_claim: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut source_files = BTreeSet::new();
    let mut all_roots = BTreeSet::new();
    let mut units: Vec<PathBuf> =
        fs::read_dir(root.join("proofs")).unwrap().map(|e| e.unwrap().path()).collect();
    units.sort();
    for unit in units.iter().filter(|u| u.join("request.json").is_file()) {
        let request = unit.join("request.json");
        let value: Value = serde_json::from_str(&fs::read_to_string(&request).unwrap()).unwrap();
        let roots: BTreeSet<String> = value["scope"]["roots"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| r.as_str().unwrap().to_owned())
            .collect();
        all_roots.extend(roots.iter().cloned());
        for file in value["compilation"]["source_files"].as_array().unwrap() {
            source_files.insert(file.as_str().unwrap().to_owned());
        }
        if let Ok(text) = fs::read_to_string(unit.join("spec_sources.json")) {
            let sources: Value = serde_json::from_str(&text).unwrap();
            let claim = sources["claim"].as_str().unwrap().to_owned();
            roots_by_claim.entry(claim).or_default().extend(roots);
        }
        args.extend(["--request".to_owned(), request.to_str().unwrap().to_owned()]);
    }
    assert!(!roots_by_claim.is_empty(), "no claim-bound units under {}", root.display());
    let src = root.join("src");
    args.extend(["--spec-src-root".to_owned(), src.to_str().unwrap().to_owned()]);
    // The files the units compile, which omit `doctests.rs`.
    for file in &source_files {
        args.extend(["--spec".to_owned(), file.clone()]);
    }

    let out = run(&args);
    assert!(out.status.success(), "{}", stderr(&out));
    let ledger: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(ledger["crate"], json!("zerocopy"));
    let items = ledger["items"].as_array().unwrap();
    let ids: BTreeSet<&str> = items.iter().map(|i| i["id"].as_str().unwrap()).collect();
    assert!(items.iter().all(|i| i["tier"] == json!("deferred")), "{ledger}");
    for path in &all_roots {
        assert!(ids.contains(format!("rust-path-v1::{path}").as_str()), "{path}");
    }

    // Each claim-bound unit's roots are exactly the inline targets of its
    // claim, and each such function is contracted by both its request and its
    // source file.
    let lower = anneal_spec_lower_targets(&src, &source_files);
    for (claim, roots) in &roots_by_claim {
        let targets: BTreeSet<String> =
            lower.iter().filter(|(c, _)| c == claim).map(|(_, t)| t.clone()).collect();
        assert_eq!(&targets, roots, "claim {claim}");
        for path in roots {
            let id = format!("rust-path-v1::{path}");
            let item = items.iter().find(|i| i["id"] == json!(id)).unwrap();
            let contracts: Vec<&str> =
                item["contracts"].as_array().unwrap().iter().map(|c| c.as_str().unwrap()).collect();
            assert!(contracts.iter().any(|c| c.starts_with("request:")), "{id}: {contracts:?}");
            assert!(contracts.iter().any(|c| c.starts_with("spec:")), "{id}: {contracts:?}");
        }
    }
}

/// `(claim, target)` for every inline specification in `files` under `src`.
fn anneal_spec_lower_targets(src: &Path, files: &BTreeSet<String>) -> Vec<(String, String)> {
    let sources: Vec<anneal_spec_lower::Source> = files
        .iter()
        .map(|file| anneal_spec_lower::Source {
            text: fs::read_to_string(src.join(file)).unwrap(),
            module: anneal_spec_lower::module_path(file),
            label: file.clone(),
        })
        .collect();
    let targets = match anneal_spec_lower::list_targets(&sources) {
        Ok(targets) => targets,
        Err(errors) => panic!("{}", errors.iter().map(|e| e.render(&sources)).collect::<String>()),
    };
    targets.into_iter().map(|t| (t.claim, t.target)).collect()
}

/// Real `zerocopy` overlap (`util::macros::__unsafe` shared between claim-bound
/// unit `03_macros_unsafe` and hand-written unit
/// `04_substantive_and_frombytes_markers`): losing unit `03`'s receipt cannot
/// be masked by unit `04`'s receipt.
#[test]
fn zerocopy_overlapping_units_bind_receipts_to_their_own_contracts() {
    let dir = Scratch::new("zc-overlap");
    let root = zerocopy();
    let req03_path = root.join("proofs/03_macros_unsafe/request.json");
    let req04_path = root.join("proofs/04_substantive_and_frombytes_markers/request.json");
    let req03_val: Value = serde_json::from_str(&fs::read_to_string(&req03_path).unwrap()).unwrap();
    let req04_val: Value = serde_json::from_str(&fs::read_to_string(&req04_path).unwrap()).unwrap();
    let parsed_req03 = anneal_obligations::Request::from_json(&req03_val).unwrap();
    let parsed_req04 = anneal_obligations::Request::from_json(&req04_val).unwrap();

    // Unit 03's checked-in generated Lean module must hash to the exact
    // `specification_manifest_sha256` that `--spec util/macros.rs` expects.
    let spec03_lean =
        fs::read(root.join("proofs/03_macros_unsafe/Specs/zerocopy/zc03_macros_unsafe.lean"))
            .unwrap();
    let sha256_cmd = |bytes: &[u8]| -> String {
        use std::io::Write as _;
        let mut child = std::process::Command::new("sha256sum")
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.as_mut().unwrap().write_all(bytes).unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(out.status.success());
        String::from_utf8(out.stdout).unwrap().split_whitespace().next().unwrap().to_owned()
    };
    let spec03_lean_sha = sha256_cmd(&spec03_lean);
    let spec03_manifest =
        serde_json::to_vec_pretty(&json!([["Specs.zerocopy.zc03_macros_unsafe", spec03_lean_sha]]))
            .unwrap();
    let spec03_manifest_sha = sha256_cmd(&spec03_manifest);
    let spec04_lean_sha = sha256_cmd(
        &fs::read(root.join("proofs/04_substantive_and_frombytes_markers/Spec.lean")).unwrap(),
    );
    let spec04_manifest_sha =
        sha256_cmd(&serde_json::to_vec_pretty(&json!([["Spec", spec04_lean_sha]])).unwrap());

    let make_unit_receipt = |roots: &[String], req_sha: &str, spec_sha: &str| -> Value {
        let mut census = Vec::new();
        let mut selected = Vec::new();
        for (i, p) in roots.iter().enumerate() {
            census.push(json!({
                "def_id": i + 1,
                "path": p,
                "kind": "Fn",
                "has_body": true,
                "selected": true,
                "required": true,
            }));
            selected.push(json!({"def_id": i + 1, "path": p, "body_index": i}));
        }
        json!({
            "schema_version": 3,
            "status": "selected_unit_verified",
            "taint_reasons": [],
            "experimental": false,
            "spec_warnings": [],
            "request_sha256": req_sha,
            "specification_manifest_sha256": spec_sha,
            "scope": {"kind": "selected_unit", "roots": roots},
            "configuration": {"crate_name": "zerocopy"},
            "correspondence_provenance": {"schema_version": 1},
            "census": census,
            "selected": selected,
            "audit": {
                "canonicalRoot": "Trusted.MirSemantics.UnitTheorem",
                "axioms": ["propext"],
                "sorryDeclarations": [],
                "replay": true,
                "exactType": true,
            },
        })
    };

    let r03 = dir.write(
        "r03.json",
        &make_unit_receipt(
            &parsed_req03.roots,
            parsed_req03.request_sha256.as_deref().unwrap(),
            &spec03_manifest_sha,
        ),
    );
    let r04 = dir.write(
        "r04.json",
        &make_unit_receipt(
            &parsed_req04.roots,
            parsed_req04.request_sha256.as_deref().unwrap(),
            &spec04_manifest_sha,
        ),
    );
    let src_root = root.join("src");

    let base_out = run([
        Path::new("--format"),
        Path::new("json"),
        Path::new("--receipt"),
        &r03,
        Path::new("--receipt"),
        &r04,
        Path::new("--request"),
        &req03_path,
        Path::new("--request"),
        &req04_path,
        Path::new("--spec-src-root"),
        &src_root,
        Path::new("--spec"),
        Path::new("util/macros.rs"),
    ]);
    assert!(base_out.status.success(), "{}", stderr(&base_out));
    let base_json: Value = serde_json::from_slice(&base_out.stdout).unwrap();
    let mac_item = base_json["items"]
        .as_array()
        .unwrap()
        .iter()
        .find(|i| i["id"] == json!("rust-path-v1::util::macros::__unsafe"))
        .unwrap();
    assert_eq!(mac_item["tier"], json!("proven_conditional"), "{mac_item}");
    let baseline = dir.0.join("baseline.json");
    fs::write(&baseline, &base_out.stdout).unwrap();

    // Omitting `r03` while `r04` still verifies must regress
    // `util::macros::__unsafe`.
    let dropped = run([
        Path::new("--receipt"),
        &r04,
        Path::new("--request"),
        &req03_path,
        Path::new("--request"),
        &req04_path,
        Path::new("--spec-src-root"),
        &src_root,
        Path::new("--spec"),
        Path::new("util/macros.rs"),
        Path::new("--ratchet"),
        &baseline,
    ]);
    assert_eq!(dropped.status.code(), Some(1), "{}", stderr(&dropped));
    assert!(
        stderr(&dropped).contains(
            "regressed: rust-path-v1::util::macros::__unsafe: proven_conditional -> deferred"
        ),
        "{}",
        stderr(&dropped)
    );
}
