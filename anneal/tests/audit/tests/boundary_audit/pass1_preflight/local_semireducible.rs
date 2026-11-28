// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The one admitted `local semireducible` attribute shape in `theory/`.

use super::*;

/// Verifies the one admitted `local` attribute in `theory/` modules,
/// `attribute [local semireducible] _root_.<c> in <theorem or def>` with `<c>`
/// in `TrustedBoundary.localSemireducibleAllowlist` (`Nat.bitwise`), and that
/// every nearby shape stays rejected by `"preflight"`: other attributes and
/// kinds, unlisted or unqualified constants, chained `in`, other declaration
/// kinds, attributes on the declaration, `mutual` blocks, shadowing
/// declarations, constructors, fields, and parent projections, `Trusted`
/// modules, and requests without `allow_local_semireducible` (as Pass 2
/// `correspondence/` sends).
#[test]
fn admits_only_scoped_local_semireducible_in_theory_modules() {
    let base_fix = TempFixture::new(None);
    let mut checker = base_fix.checker();
    checker.tool_admission().unwrap();
    let theory_header = "prelude\nimport Init.NotationExtra\n";
    let pattern = "attribute [local semireducible] _root_.Nat.bitwise in\n";
    let preflight = |checker: &mut Checker, module: &str, path: PathBuf, allow: bool| {
        checker.inspect(InspectorRequest::Preflight {
            sources: vec![(module.to_string(), path)],
            base_trusted_sources: Vec::new(),
            allow_local_semireducible: allow,
        })
    };

    let positives: Vec<(&str, String)> = vec![
        (
            "private theorem in a namespace",
            format!(
                "{theory_header}namespace Anneal.X\n{pattern}private theorem t : True := True.intro\nend Anneal.X\n"
            ),
        ),
        ("def", format!("{theory_header}{pattern}def d : Nat := 0\n")),
    ];
    for (idx, (label, src)) in positives.iter().enumerate() {
        let path = checker.stage().join(format!("ls-pos-{idx}.lean"));
        fs::write(&path, src.as_bytes()).unwrap();
        preflight(&mut checker, "Anneal", path, true)
            .unwrap_or_else(|err| panic!("expected preflight to admit {label}: {err}"));
    }

    // Each negative must reach a specific rejection: shadowing sources fail
    // the shadow check, and every other source falls through the exception
    // matcher to the ordinary `in` rule, which shows the exception declined it.
    let in_lhs = "only `open` and `variable` commands are permitted on the LHS of `in`";
    let shadow = "declares a constant whose name could shadow one in `localSemireducibleAllowlist`";
    let theorem = "theorem t : True := True.intro\n";
    let theory_negatives: Vec<(&str, String)> = vec![
        (
            "local simp",
            format!("{theory_header}attribute [local simp] _root_.Nat.bitwise in\n{theorem}"),
        ),
        (
            "local instance",
            format!("{theory_header}attribute [local instance] _root_.Nat.bitwise in\n{theorem}"),
        ),
        (
            "local reducible",
            format!("{theory_header}attribute [local reducible] _root_.Nat.bitwise in\n{theorem}"),
        ),
        (
            "local irreducible",
            format!(
                "{theory_header}attribute [local irreducible] _root_.Nat.bitwise in\n{theorem}"
            ),
        ),
        (
            "local semireducible with an argument",
            format!(
                "{theory_header}attribute [local semireducible 1] _root_.Nat.bitwise in\n{theorem}"
            ),
        ),
        (
            "scoped semireducible",
            format!(
                "{theory_header}attribute [scoped semireducible] _root_.Nat.bitwise in\n{theorem}"
            ),
        ),
        (
            "global semireducible",
            format!("{theory_header}attribute [semireducible] _root_.Nat.bitwise in\n{theorem}"),
        ),
        (
            "constant not allowlisted",
            format!(
                "{theory_header}attribute [local semireducible] _root_.Nat.land in\n{theorem}"
            ),
        ),
        (
            "two attributes",
            format!(
                "{theory_header}attribute [local semireducible, local reducible] _root_.Nat.bitwise in\n{theorem}"
            ),
        ),
        (
            "two constants",
            format!(
                "{theory_header}attribute [local semireducible] _root_.Nat.bitwise _root_.Nat.land in\n{theorem}"
            ),
        ),
        (
            "unqualified constant inside a namespace",
            format!(
                "{theory_header}namespace Foo\nattribute [local semireducible] Nat.bitwise in\n{theorem}end Foo\n"
            ),
        ),
        (
            "chained set_option",
            format!("{theory_header}{pattern}set_option pp.all true in\n{theorem}"),
        ),
        ("chained open on the outside", format!("{theory_header}open Nat in\n{pattern}{theorem}")),
        ("chained open on the inside", format!("{theory_header}{pattern}open Nat in\n{theorem}")),
        (
            "instance declaration",
            format!("{theory_header}{pattern}instance : Inhabited Nat := ⟨0⟩\n"),
        ),
        ("inside mutual", format!("{theory_header}mutual\n{pattern}{theorem}end\n")),
        (
            "shadowing declaration",
            format!(
                "{theory_header}namespace Foo\ndef Nat.bitwise : Nat := 0\nend Foo\n{pattern}{theorem}"
            ),
        ),
        (
            "shadowing declaration through a namespace",
            format!(
                "{theory_header}namespace Foo.Nat\ndef bitwise : Nat := 0\nend Foo.Nat\n{pattern}{theorem}"
            ),
        ),
        (
            "shadowing inductive constructor",
            format!(
                "{theory_header}namespace Foo\ninductive Nat where\n  | bitwise : Nat\nend Foo\n{pattern}{theorem}"
            ),
        ),
        (
            "shadowing structure field",
            format!(
                "{theory_header}namespace Foo\nstructure Nat where\n  bitwise : Bool\nend Foo\n{pattern}{theorem}"
            ),
        ),
        (
            "shadowing structure constructor",
            format!(
                "{theory_header}namespace Foo\nstructure Nat where\n  bitwise ::\n  val : Bool\nend Foo\n{pattern}{theorem}"
            ),
        ),
        (
            "shadowing structure parent projection",
            format!(
                "{theory_header}namespace Foo\nstructure Q where\n  x : Bool\nstructure Nat extends bitwise : Q where\n  y : Bool\nend Foo\n{pattern}{theorem}"
            ),
        ),
        (
            "instance attribute on the declaration",
            format!("{theory_header}{pattern}@[instance] def i : Inhabited Nat := ⟨0⟩\n"),
        ),
        ("simp attribute on the declaration", format!("{theory_header}{pattern}@[simp] {theorem}")),
    ];
    for (idx, (label, src)) in theory_negatives.iter().enumerate() {
        let path = checker.stage().join(format!("ls-neg-{idx}.lean"));
        fs::write(&path, src.as_bytes()).unwrap();
        let err = preflight(&mut checker, "Anneal", path, true)
            .expect_err(&format!("expected preflight rejection for {label}"));
        assert_eq!(err.code, 1, "unexpected code for {label}: {err}");
        let expected = if label.starts_with("shadowing") { shadow } else { in_lhs };
        assert!(err.message.contains(expected), "expected `{expected}` for {label}, got: {err}");
    }

    // `Trusted` modules never get the exception.
    let trusted_path = checker.stage().join("ls-trusted.lean");
    fs::write(&trusted_path, format!("{HEADER}{pattern}def d : Nat := 0\n").as_bytes()).unwrap();
    let err = preflight(&mut checker, "Trusted", trusted_path, true)
        .expect_err("expected preflight rejection for a Trusted module");
    assert_eq!(err.code, 1, "unexpected code for a Trusted module: {err}");
    assert!(err.message.contains(in_lhs), "unexpected error for a Trusted module: {err}");

    // Requests without the flag, as Pass 2 sends for `correspondence/`
    // sources, never get the exception, even for a theory-role source that the
    // flagged request admits.
    let unflagged_path = checker.stage().join("ls-unflagged.lean");
    fs::write(&unflagged_path, format!("{theory_header}{pattern}def d : Nat := 0\n").as_bytes())
        .unwrap();
    preflight(&mut checker, "Anneal", unflagged_path.clone(), true)
        .expect("expected the flagged request to admit the pattern");
    let err = preflight(&mut checker, "Anneal", unflagged_path, false)
        .expect_err("expected preflight rejection without allow_local_semireducible");
    assert_eq!(err.code, 1, "unexpected code without allow_local_semireducible: {err}");
    assert!(
        err.message.contains(in_lhs),
        "unexpected error without allow_local_semireducible: {err}"
    );
}
