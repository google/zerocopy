// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Contract isolation across the real `zerocopy` `must_use` and byte-order
//! units.

use super::*;

/// Real `zerocopy` units `15_generic_wrapper_and_array_markers` (4 `must_use`
/// scalars), `18_must_use_profile_v2_identities` (12 `must_use` types including
/// `Ordering`, `Range<usize>`, `Option<u32>`, and shared/mutable references),
/// `19_must_use_profile_v2_aggregates` (16 `must_use` types including
/// `RangeFrom<usize>`, `RangeTo<usize>`, `Option<&u8>`, `Option<bool>`, arrays,
/// and tuples), and `10_byteorder_endian_wrappers` (`BigEndian` vs
/// `LittleEndian` ADT arguments) must all reach `proven_conditional` together
/// without cross-unit contract contamination, and losing one unit's receipt
/// must affect only that unit's own instances.
#[test]
fn zerocopy_must_use_and_byteorder_units_isolate_disjoint_instantiations() {
    let dir = Scratch::new("zc-must-use-15-18-19-10");
    let proofs = zerocopy().join("proofs");
    let expand_reexports = |s: String| -> String {
        s.replace("core::mem::ManuallyDrop<", "core::mem::manually_drop::ManuallyDrop<")
            .replace("core::mem::MaybeUninit<", "core::mem::maybe_uninit::MaybeUninit<")
            .replace("core::num::Wrapping<", "core::num::wrapping::Wrapping<")
            .replace("core::num::NonZero<", "core::num::nonzero::NonZero<")
            .replace("core::ptr::NonNull<", "core::ptr::non_null::NonNull<")
            .replace("core::ops::Range<", "core::ops::range::Range<")
            .replace("core::ops::RangeFrom<", "core::ops::range::RangeFrom<")
            .replace("core::ops::RangeTo<", "core::ops::range::RangeTo<")
    };
    let instantiate_zc = |path: &str, args: &[String]| -> String {
        if args.is_empty() {
            return expand_reexports(path.to_owned());
        }
        if path == "util::macro_util::must_use" {
            return expand_reexports(format!("{path}::<{}>", args[0]));
        }
        if args.len() == 2 && path.contains("[T; N]") {
            let len = args[1].strip_suffix("usize").unwrap_or(&args[1]);
            return expand_reexports(path.replace("[T; N]", &format!("[{}; {}]", args[0], len)));
        }
        expand_reexports(
            path.replace("<O>", &format!("<{}>", args[0]))
                .replace("<T>", &format!("<{}>", args[0]))
                .replace("*const T>", &format!("*const {}>", args[0]))
                .replace("*mut T>", &format!("*mut {}>", args[0]))
                .replace("<&T>", &format!("<&{}>", args[0])),
        )
    };

    let build_unit_receipt = |unit_dir: &Path, profile_v2: bool| -> (PathBuf, Vec<String>) {
        let req_path = unit_dir.join("request.json");
        let req_val: Value = serde_json::from_str(&fs::read_to_string(&req_path).unwrap()).unwrap();
        let parsed = anneal_obligations::Request::from_json(&req_val).unwrap();
        let raw_roots: Vec<String> = req_val["scope"]["roots"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| r.as_str().unwrap().to_owned())
            .collect();
        let raw_insts = req_val["scope"]
            .get("instantiations")
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default();

        let mut census = Vec::new();
        let mut selected = Vec::new();
        let mut def_ids: BTreeMap<String, u64> = BTreeMap::new();
        let mut expected_items = Vec::new();
        for root_p in &raw_roots {
            let next_id = (def_ids.len() + 1) as u64;
            let did = *def_ids.entry(root_p.clone()).or_insert_with(|| {
                census.push(json!({
                    "def_id": next_id,
                    "path": root_p,
                    "kind": if root_p.contains('<') { "AssocFn" } else { "Fn" },
                    "has_body": true,
                    "selected": true,
                    "required": true,
                }));
                next_id
            });
            selected.push(json!({"def_id": did, "path": root_p, "body_index": selected.len()}));
            expected_items.push(root_p.clone());
        }
        for inst_obj in &raw_insts {
            let ip = inst_obj["path"].as_str().unwrap();
            let args: Vec<String> = inst_obj["args"]
                .as_array()
                .unwrap()
                .iter()
                .map(|a| a.as_str().unwrap().to_owned())
                .collect();
            let next_id = (def_ids.len() + 1) as u64;
            let did = *def_ids.entry(ip.to_owned()).or_insert_with(|| {
                census.push(json!({
                    "def_id": next_id,
                    "path": ip,
                    "kind": if ip.contains('<') { "AssocFn" } else { "Fn" },
                    "has_body": true,
                    "selected": raw_roots.iter().any(|r| r == ip),
                    "required": true,
                }));
                next_id
            });
            let sel_path = instantiate_zc(ip, &args);
            selected.push(json!({"def_id": did, "path": sel_path, "body_index": selected.len()}));
            expected_items.push(if args.is_empty() { ip.to_owned() } else { sel_path });
        }
        let name = unit_dir.file_name().unwrap().to_str().unwrap();
        let rec_path = dir.write(
            &format!("{name}.receipt.json"),
            &json!({
                "schema_version": 3,
                "status": "selected_unit_verified",
                "taint_reasons": [],
                "experimental": false,
                "spec_warnings": [],
                "request_sha256": parsed.request_sha256.as_deref().unwrap(),
                "scope": req_val["scope"],
                "configuration": {"crate_name": "zerocopy"},
                "correspondence_provenance": {"schema_version": 1},
                "census": census,
                "selected": selected,
                "audit": {
                    "canonicalRoot": if profile_v2 {
                        "Trusted.MirSemantics.UnitTheoremV2"
                    } else {
                        "Trusted.MirSemantics.UnitTheorem"
                    },
                    "axioms": ["propext"],
                    "sorryDeclarations": [],
                    "replay": true,
                    "exactType": true,
                },
            }),
        );
        (rec_path, expected_items)
    };

    let u10 = proofs.join("10_byteorder_endian_wrappers");
    let u15 = proofs.join("15_generic_wrapper_and_array_markers");
    let u18 = proofs.join("18_must_use_profile_v2_identities");
    let u19 = proofs.join("19_must_use_profile_v2_aggregates");
    let (r10, items10) = build_unit_receipt(&u10, false);
    let (r15, items15) = build_unit_receipt(&u15, false);
    let (r18, items18) = build_unit_receipt(&u18, true);
    let (r19, items19) = build_unit_receipt(&u19, true);
    assert_eq!(items18.len(), 12);
    assert_eq!(items19.len(), 16);

    // Cross-check unit 10's synthesized paths against its real `Spec.lean`.
    let spec10 = fs::read_to_string(u10.join("Spec.lean")).unwrap();
    for item in &items10 {
        let needle = format!("\"rust-path-v1::{item}\"");
        assert!(spec10.contains(&needle), "unit 10 Spec.lean missing {needle}");
    }
    // Cross-check unit 18 and 19's `must_use` type suffixes against their
    // checked-in `Spec.lean` `mustUseTypes` lists.
    for (unit_dir, items) in [(&u18, &items18), (&u19, &items19)] {
        let spec_text = fs::read_to_string(unit_dir.join("Spec.lean")).unwrap();
        for item in items {
            let ty_suffix = item
                .strip_prefix("util::macro_util::must_use::<")
                .and_then(|s| s.strip_suffix('>'))
                .unwrap();
            assert!(
                spec_text.contains(&format!("\"{ty_suffix}\"")),
                "{} Spec.lean missing {ty_suffix}",
                unit_dir.display()
            );
        }
    }

    let req10 = u10.join("request.json");
    let req15 = u15.join("request.json");
    let req18 = u18.join("request.json");
    let req19 = u19.join("request.json");
    let all_out = run([
        Path::new("--format"),
        Path::new("json"),
        Path::new("--receipt"),
        &r10,
        Path::new("--receipt"),
        &r15,
        Path::new("--receipt"),
        &r18,
        Path::new("--receipt"),
        &r19,
        Path::new("--request"),
        &req10,
        Path::new("--request"),
        &req15,
        Path::new("--request"),
        &req18,
        Path::new("--request"),
        &req19,
    ]);
    assert!(all_out.status.success(), "{}", stderr(&all_out));
    let all_json: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    let by_id: BTreeMap<&str, &Value> = all_json["items"]
        .as_array()
        .unwrap()
        .iter()
        .map(|i| (i["id"].as_str().unwrap(), i))
        .collect();
    // All 32 `must_use` instances across units 15, 18, and 19 plus all 175
    // unit-10 `byteorder` items reach `proven_conditional`.
    let must_use_proven = by_id
        .iter()
        .filter(|(id, _)| id.starts_with("rust-path-v1::util::macro_util::must_use::<"))
        .count();
    assert_eq!(must_use_proven, 32);
    for item in items10.iter().chain(&items15).chain(&items18).chain(&items19) {
        let entry = by_id[format!("rust-path-v1::{item}").as_str()];
        assert_eq!(entry["tier"], json!("proven_conditional"), "{item}: {entry}");
    }
    assert_eq!(by_id["rust-path-v1::util::macro_util::must_use"]["tier"], json!("deferred"));

    // Dropping unit 18's receipt leaves unit 15's 4 and unit 19's 16 `must_use`
    // instances `proven_conditional`, with zero cross-unit contamination.
    let without_18 = run([
        Path::new("--format"),
        Path::new("json"),
        Path::new("--receipt"),
        &r15,
        Path::new("--receipt"),
        &r19,
        Path::new("--request"),
        &req15,
        Path::new("--request"),
        &req18,
        Path::new("--request"),
        &req19,
    ]);
    assert!(without_18.status.success(), "{}", stderr(&without_18));
    let w18_json: Value = serde_json::from_slice(&without_18.stdout).unwrap();
    let w18_by_id: BTreeMap<&str, &Value> = w18_json["items"]
        .as_array()
        .unwrap()
        .iter()
        .map(|i| (i["id"].as_str().unwrap(), i))
        .collect();
    for item in items15.iter().chain(&items19) {
        let entry = w18_by_id[format!("rust-path-v1::{item}").as_str()];
        assert_eq!(entry["tier"], json!("proven_conditional"), "{item}: {entry}");
    }
    for item in &items18 {
        assert!(!w18_by_id.contains_key(format!("rust-path-v1::{item}").as_str()), "{item}");
    }

    // Adding an unproven request for `byteorder::BigEndian` on `U16<O>` makes
    // only `U16<BigEndian>` deferred while `U16<LittleEndian>` stays proven.
    let extra_be = dir.write(
        "extra_be.request.json",
        &json!({
            "schema_version": 1,
            "compilation": {"crate_name": "zerocopy"},
            "scope": {
                "kind": "selected_unit",
                "roots": [],
                "instantiations": [{
                    "path": "byteorder::_::<impl KnownLayout for byteorder::U16<O>>::only_derive_is_allowed_to_implement_this_trait",
                    "args": ["byteorder::BigEndian"],
                }],
            },
        }),
    );
    let endian_out = run([
        Path::new("--format"),
        Path::new("json"),
        Path::new("--receipt"),
        &r10,
        Path::new("--request"),
        &req10,
        Path::new("--request"),
        &extra_be,
    ]);
    assert!(endian_out.status.success(), "{}", stderr(&endian_out));
    let endian_json: Value = serde_json::from_slice(&endian_out.stdout).unwrap();
    let endian_by_id: BTreeMap<&str, &Value> = endian_json["items"]
        .as_array()
        .unwrap()
        .iter()
        .map(|i| (i["id"].as_str().unwrap(), i))
        .collect();
    assert_eq!(
        endian_by_id["rust-path-v1::byteorder::_::<impl KnownLayout for byteorder::U16<byteorder::BigEndian>>::only_derive_is_allowed_to_implement_this_trait"]["tier"],
        json!("deferred")
    );
    assert_eq!(
        endian_by_id["rust-path-v1::byteorder::_::<impl KnownLayout for byteorder::U16<byteorder::LittleEndian>>::only_derive_is_allowed_to_implement_this_trait"]["tier"],
        json!("proven_conditional")
    );
}
