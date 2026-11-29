// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Matching instantiated selected paths against `scope.instantiations`.

use super::*;

/// Generic arguments that contain `::` do not hide the callable's name.
#[test]
fn instance_paths_with_qualified_generic_arguments_match() {
    let census = "m::<impl Foo for T>::bar";
    for (selected, arg) in [
        ("m::<impl Foo for T>::bar::<core::cmp::Ordering>", "core::cmp::Ordering"),
        ("m::<impl Foo for T>::bar::<core::option::Option<u32>>", "core::option::Option<u32>"),
        ("m::<impl Foo for core::cmp::Ordering>::bar", "core::cmp::Ordering"),
    ] {
        let insts = [(census.to_owned(), vec![arg.to_owned()])];
        assert!(matches_instantiation(census, selected, &insts), "{selected}");
        // An entry for another callable does not produce it.
        let other = [("m::<impl Foo for T>::baz".to_owned(), vec![arg.to_owned()])];
        assert!(!matches_instantiation(census, selected, &other), "{selected}");
    }
    let insts = [(census.to_owned(), vec!["u8".to_owned()])];
    assert!(!matches_instantiation(census, "m::<impl Foo for T>", &insts));
    assert!(!matches_instantiation(census, "m::<impl Foo for T>::bar::<u8", &insts));
    // Non-empty generic arguments never match an uninstantiated selected path
    // (`selected_path == census_path`) on the same `def_id`.
    assert!(!matches_instantiation("g", "g", &[("g".into(), vec!["u8".into()])]));
    assert!(!matches_instantiation(census, census, &insts));
    // Cross-trait and cross-module `impl` paths sharing a method leaf never
    // match one another or an unrelated free function.
    assert!(!matches_instantiation(
        "mod_b::<impl TraitB for u8>::bar",
        "mod_b::<impl TraitB for u8>::bar",
        &[("other_mod::bar".into(), vec!["u8".into()])],
    ));
    assert!(!matches_instantiation(
        "mod_b::<impl TraitB for u8>::bar",
        "mod_b::<impl TraitB for u8>::bar::<u8>",
        &[("mod_a::<impl TraitA for T>::bar".into(), vec!["u8".into()])],
    ));
    assert!(!matches_instantiation(
        "m::<impl TraitA for T>::bar",
        "m::<impl TraitB for u8>::bar",
        &[("m::<impl TraitA for T>::bar".into(), vec!["u8".into()])],
    ));
    assert!(!matches_instantiation(
        "TraitB::<impl Foo>::bar",
        "TraitB::<impl Foo>::bar",
        &[("TraitB::bar".into(), vec!["Foo".into()])],
    ));
    assert!(!matches_instantiation(
        "mod_b::<impl mod_c::TraitA for u8>::bar",
        "mod_b::<impl mod_c::TraitA for u8>::bar",
        &[("mod_a::TraitA::bar".into(), vec!["u8".into()])],
    ));
    // Const `char` angle brackets, function-pointer arrows (both inside nested
    // `<...>` and at depth 0 of `<fn() -> ... as Trait>`), and re-exported
    // traits (`core::ops::Deref` -> `core::ops::deref::Deref`,
    // `core::iter::Iterator` -> `core::iter::traits::iterator::Iterator`) keep
    // segment parsing and matching aligned with `rustc`.
    assert!(matches_instantiation("ch", "ch::<'<'>", &[("ch".into(), vec!["'<'".into()])]));
    assert!(matches_instantiation("ch", "ch::<'>'>", &[("ch".into(), vec!["'>'".into()])]));
    assert!(!matches_instantiation("ch", "ch::<'<'>", &[("ch".into(), vec!["'>'".into()])]));
    assert!(matches_instantiation(
        "m::<impl KnownLayout for fn() -> T>::f",
        "m::<impl KnownLayout for fn() -> u8>::f",
        &[("m::<impl KnownLayout for fn() -> T>::f".into(), vec!["u8".into()])],
    ));
    for (cen_fn, sel_fn, impl_arg, self_arg) in [
        ("<fn() -> T as Trait>::f", "<fn() -> () as Trait>::f", "()", "fn() -> ()"),
        (
            "<for<'a> fn(&'a T) -> &'a T as Trait>::f",
            "<for<'a> fn(&'a u8) -> &'a u8 as Trait>::f",
            "u8",
            "for<'a> fn(&'a u8) -> &'a u8",
        ),
        ("m::<fn() -> T as Trait>::f", "m::<fn() -> u8 as Trait>::f", "u8", "fn() -> u8"),
    ] {
        assert!(
            matches_instantiation(cen_fn, sel_fn, &[(cen_fn.into(), vec![impl_arg.into()])]),
            "{cen_fn}"
        );
        assert!(
            matches_instantiation(cen_fn, sel_fn, &[("Trait::f".into(), vec![self_arg.into()])]),
            "{cen_fn}"
        );
        assert!(
            !matches_instantiation(cen_fn, sel_fn, &[("Trait::f".into(), vec![impl_arg.into()])]),
            "{cen_fn}"
        );
    }
    for (cen_tr, sel_tr) in [
        (
            "m::<impl core::ops::Deref for Wrap<T>>::deref",
            "m::<impl core::ops::deref::Deref for Wrap<u8>>::deref",
        ),
        (
            "m::<impl core::ops::Index<usize> for Wrap<T>>::index",
            "m::<impl core::ops::index::Index<usize> for Wrap<u8>>::index",
        ),
        (
            "m::<impl core::iter::Iterator for Wrap<T>>::next",
            "m::<impl core::iter::traits::iterator::Iterator for Wrap<u8>>::next",
        ),
        ("<Wrap<T> as std::ops::Deref>::deref", "<Wrap<u8> as core::ops::deref::Deref>::deref"),
        (
            "m::<impl dep::api::MyTrait for Wrap<T>>::run",
            "m::<impl dep::imp::MyTrait for Wrap<u8>>::run",
        ),
    ] {
        assert!(
            matches_instantiation(cen_tr, sel_tr, &[(cen_tr.into(), vec!["u8".into()])]),
            "{cen_tr} vs {sel_tr}"
        );
    }
    // Default trait methods (`mod_a::Trait::m` -> `<u8 as mod_a::Trait>::m`).
    assert!(matches_instantiation(
        "mod_a::Trait::m",
        "<u8 as mod_a::Trait>::m",
        &[("mod_a::Trait::m".into(), vec!["u8".into()])],
    ));
}
