// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Wire-protocol `inspect_spec_preflight` and `SpecPreflight.lean` guards.

use std::fs;

use anneal_audit::TargetRole;

use super::super::{Fixture, with_spec_preflight};

pub(super) fn run(spec_base: &str, vectors: &[(&str, &str, &str)]) {
    // 2. End-to-end `run_target` and sandboxed wire-protocol
    //    `inspect_spec_preflight` checks proving `"spec-preflight"` halts with
    //    exit code 1 inside `ExecSeal` BEFORE any target compilation.
    for (label, snippet, expected) in [
        ("e2e-eval", "#eval 1\n", "unsupported command"),
        (
            "e2e-include-str",
            "def s := include_str \"foo\"\n",
            "disallowed syntax Lean.includeStr",
        ),
    ] {
        let mut e2e_f = Fixture::new(
            "import Expected\n\
             theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
        );
        e2e_f.set(
            "Spec",
            TargetRole::Specification,
            &format!("import Model\n{snippet}{spec_base}"),
        );
        let mut c = e2e_f.cargo_checker();
        c.set_allow_unpinned_lean(true);
        let err = c.run_target(&e2e_f.request).unwrap_err();
        assert_eq!(err.code, 1, "{label}: {err}");
        assert_eq!(err.phase, "spec-preflight", "{label}: {err}");
        assert!(err.message.contains(expected), "{label}: {err}");
    }

    let mut base_fixture = Fixture::new(
        "import Expected\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    let mut unpinned = base_fixture.cargo_checker();
    unpinned.set_allow_unpinned_lean(true);
    base_fixture.set(
        "Spec",
        TargetRole::Specification,
        &format!("import Model\n{spec_base}"),
    );
    unpinned.run_target(&base_fixture.request).unwrap();

    let wire_samples = [
        "ns-init",
        "ns-internal-uv",
        "decl-bare-nat",
        "axiom-decl",
        "partial-def",
        "unsafe-rec-ident",
        "open-platform-target",
        "attr-impl-by",
        "deriving-unknown",
        "tactic-decide-native",
        "term-quot",
        "auto-param-exploit",
        "scoped-instance",
        "cmd-in-opt-auto-implicit-true",
        "term-get-elem-bang",
        "ident-list-head-bang",
        "ident-option-get-bang",
        "do-while",
        "term-default-or-of-nonempty",
        "term-value-of",
        "open-only-uv",
        "open-renaming-uv",
        "export-uv",
        "export-alias-expected",
        "export-alias-io",
        "export-alias-opt-param",
        "open-renaming-chained-uv",
        "open-renaming-alias-expected",
        "open-renaming-alias-trusted",
        "open-renaming-alias-opt-param",
        "open-renaming-alias-lean",
        "open-std-async",
        "ns-expected",
        "ns-captured",
        "ns-spec-preflight",
        "ns-trusted-boundary",
    ];
    for (idx, (label, snippet, expected)) in vectors
        .iter()
        .filter(|(label, _, _)| wire_samples.contains(label))
        .enumerate()
    {
        let path = base_fixture.root.join(format!("neg_spec_{idx:03}.lean"));
        fs::write(&path, format!("import Model\n{snippet}{spec_base}")).unwrap();
        let err = unpinned
            .inspect_spec_preflight(&[("Spec".to_owned(), path)])
            .unwrap_err();
        assert_eq!(err.code, 1, "{label}: {err}");
        assert_eq!(err.phase, "spec-preflight", "{label}: {err}");
        assert!(
            err.message.contains(expected),
            "{label}: expected {expected:?} in {err}"
        );
    }

    // 3. `SpecPreflight.lean`'s `"spec-preflight"`, which serves the NDJSON
    //    comparator route, admits the base specification during `run_target`
    //    and rejects every wire sample with the same reason on the pinned
    //    toolchain.
    with_spec_preflight(&base_fixture);
    let mut via_sp = base_fixture.cargo_checker();
    via_sp.set_allow_unpinned_lean(true);
    via_sp.set_spec_preflight_mode_via_spec_preflight(true);
    via_sp.run_target(&base_fixture.request).unwrap();
    assert!(
        via_sp.stage().join("control/SpecPreflight.olean").is_file(),
        "`\"spec-preflight\"` did not run SpecPreflight.lean"
    );
    for (idx, (label, snippet, expected)) in
        vectors.iter().filter(|(label, _, _)| wire_samples.contains(label)).enumerate()
    {
        let path = base_fixture.root.join(format!("neg_spec_sp_{idx:03}.lean"));
        fs::write(&path, format!("import Model\n{snippet}{spec_base}")).unwrap();
        let err = via_sp.inspect_spec_preflight(&[("Spec".to_owned(), path)]).unwrap_err();
        assert_eq!(err.code, 1, "SpecPreflight {label}: {err}");
        assert_eq!(err.phase, "spec-preflight", "SpecPreflight {label}: {err}");
        assert!(
            err.message.contains(expected),
            "SpecPreflight {label}: expected {expected:?} in {err}"
        );
    }
}
