// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use super::super::*;

#[test]
fn checked_arg_isolates_concrete_adt_and_compound_instantiations() {
    // A receipt declaring `must_use` at `core::cmp::Ordering` must reject a
    // `selected` entry for `must_use::<u8>` or another ADT.
    for bad_sel in [
        "util::macro_util::must_use::<u8>",
        "util::macro_util::must_use::<core::option::Option<u8>>",
    ] {
        let mut bad = receipt_json(&["a"]);
        bad["census"].as_array_mut().unwrap().push(json!({
            "def_id": 7,
            "path": "util::macro_util::must_use",
            "kind": "Fn",
            "has_body": true,
            "selected": false,
            "required": true,
        }));
        bad["scope"]["instantiations"] = json!([{
            "path": "util::macro_util::must_use",
            "args": ["core::cmp::Ordering"],
        }]);
        bad["selected"].as_array_mut().unwrap().push(json!({"def_id": 7, "path": bad_sel}));
        let err = Receipt::from_json(&bad).unwrap_err();
        assert!(err.contains("neither a selected census function nor an instantiation"), "{err}");
    }

    // Disjoint ADT, reference, slice, array, tuple, unit, and literal arguments
    // never cross-match one another.
    let f = "util::macro_util::must_use";
    for (sel, non_matching_arg) in [
        ("util::macro_util::must_use::<u8>", "core::cmp::Ordering"),
        ("util::macro_util::must_use::<&u8>", "u8"),
        ("util::macro_util::must_use::<&mut u8>", "&u8"),
        ("util::macro_util::must_use::<&[u8; 4]>", "&mut [u8; 4]"),
        ("util::macro_util::must_use::<&mut [u8; 4]>", "&[u8; 4]"),
        ("util::macro_util::must_use::<&mut [u8; 4]>", "&[u8]"),
        ("util::macro_util::must_use::<&[u8; 4]>", "[u8; 4]"),
        ("util::macro_util::must_use::<(char, ())>", "()"),
        ("util::macro_util::must_use::<(u8, u32)>", "u8"),
        ("util::macro_util::must_use::<core::option::Option<u32>>", "core::option::Option<bool>"),
        ("util::macro_util::must_use::<core::option::Option<&u8>>", "&u8"),
        (
            "util::macro_util::must_use::<core::ops::range::RangeFrom<usize>>",
            "core::ops::Range<usize>",
        ),
    ] {
        assert!(
            !matches_instantiation(f, sel, &[(f.into(), vec![non_matching_arg.into()])]),
            "{sel} should not match {non_matching_arg}"
        );
    }

    // Multi-parameter impl headers reject duplicate-slot and wrong-const args.
    let tup_impl = "impls::tuples::_::<impl FromBytes for (A, B)>::only_derive";
    assert!(matches_instantiation(
        tup_impl,
        "impls::tuples::_::<impl FromBytes for (u8, u32)>::only_derive",
        &[(tup_impl.into(), vec!["u8".into(), "u32".into()])],
    ));
    assert!(!matches_instantiation(
        tup_impl,
        "impls::tuples::_::<impl FromBytes for (u8, u32)>::only_derive",
        &[(tup_impl.into(), vec!["u8".into(), "u8".into()])],
    ));
    let arr_impl = "_::<impl KnownLayout for [T; N]>::pointer_to_metadata";
    assert!(!matches_instantiation(
        arr_impl,
        "_::<impl KnownLayout for [u8; 4]>::pointer_to_metadata",
        &[(arr_impl.into(), vec!["u8".into(), "0usize".into()])],
    ));

    // Re-exported stdlib ADTs, `NonZero*` stdlib aliases, `crate::` prefixes,
    // elided default type parameters (`WithDefault<u32, u8>` ->
    // `WithDefault<u32>`), and `0x..i8` integer suffixes match cleanly.
    assert!(matches_instantiation(
        f,
        "util::macro_util::must_use::<core::ops::range::Range<usize>>",
        &[(f.into(), vec!["core::ops::Range<usize>".into()])],
    ));
    assert!(matches_instantiation(
        f,
        "util::macro_util::must_use::<core::num::nonzero::NonZero<u8>>",
        &[(f.into(), vec!["core::num::NonZeroU8".into()])],
    ));
    assert!(!matches_instantiation(
        f,
        "util::macro_util::must_use::<core::num::nonzero::NonZero<u16>>",
        &[(f.into(), vec!["core::num::NonZeroU8".into()])],
    ));
    assert!(matches_instantiation(
        f,
        "util::macro_util::must_use::<WithDefault<u32>>",
        &[(f.into(), vec!["WithDefault<u32, u8>".into()])],
    ));
    assert!(!matches_instantiation(
        f,
        "util::macro_util::must_use::<WithDefault<u32>>",
        &[(f.into(), vec!["WithDefault<u16, u8>".into()])],
    ));
    assert!(matches_instantiation(
        f,
        "util::macro_util::must_use::<wrappers::Unalign<u32>>",
        &[(f.into(), vec!["crate::wrappers::Unalign<u32>".into()])],
    ));
    assert_eq!(binding::normalize_uint_word("0x10i8"), "16");
    assert!(matches_instantiation("c", "c::<16>", &[("c".into(), vec!["0x10i8".into()])]));
    assert!(matches_instantiation("c", "c::<-16>", &[("c".into(), vec!["-0x10i8".into()])]));
    assert!(!matches_instantiation("c", "c::<17>", &[("c".into(), vec!["0x10i8".into()])]));

    // A local `type` alias recorded with `kind: "TyAlias"` in `census` matches
    // its normalized target in `selected` and binds overlapping alias requests.
    let mut alias_rec = receipt_json(&["a"]);
    alias_rec["request_sha256"] = json!(SHA_1);
    alias_rec["census"].as_array_mut().unwrap().extend([
        json!({
            "def_id": 7, "path": "take_def", "kind": "Fn", "has_body": true,
            "selected": false, "required": true,
        }),
        json!({
            "def_id": 8, "path": "LocalAlias", "kind": "TyAlias", "has_body": false,
            "selected": false, "required": false,
        }),
    ]);
    alias_rec["scope"]["instantiations"] = json!([{"path": "take_def", "args": ["LocalAlias"]}]);
    alias_rec["selected"]
        .as_array_mut()
        .unwrap()
        .push(json!({"def_id": 7, "path": "take_def::<u16>"}));
    let parsed_alias = parse(&alias_rec);
    assert!(parsed_alias.selected.contains("take_def::<u16>"));
    let q_alias = Request {
        crate_name: Some("demo".into()),
        scope_kind: ScopeKind::SelectedUnit,
        request_sha256: Some(SHA_2.into()),
        roots: vec!["a".into()],
        instantiated: vec![("take_def".into(), vec!["LocalAlias".into()])],
    };
    let alias_ledger = build(
        &[input("r.json", Input::Receipt(parsed_alias)), input("q.json", Input::Request(q_alias))],
        None,
        false,
    )
    .unwrap();
    assert_eq!(alias_ledger.items["rust-path-v1::take_def::<u16>"].tier, Tier::Deferred);
}
