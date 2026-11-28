// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The `theory/` domain umbrellas and bundle manifest, and their exclusion
//! of canary modules.

use super::*;

fn parse_lean_header_imports_for_test(source: &str) -> Vec<String> {
    let bytes = source.as_bytes();
    let mut pos = 0usize;
    let mut imports = Vec::new();
    let mut expecting_import_target = false;
    while pos < bytes.len() {
        while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
            pos += 1;
        }
        if pos >= bytes.len() {
            break;
        }
        if bytes[pos..].starts_with(b"--") {
            while pos < bytes.len() && bytes[pos] != b'\n' {
                pos += 1;
            }
            continue;
        }
        if bytes[pos..].starts_with(b"/-") {
            pos += 2;
            let mut depth = 1usize;
            while pos < bytes.len() && depth > 0 {
                if bytes[pos..].starts_with(b"/-") {
                    depth += 1;
                    pos += 2;
                } else if bytes[pos..].starts_with(b"-/") {
                    depth -= 1;
                    pos += 2;
                } else {
                    pos += 1;
                }
            }
            continue;
        }
        let start = pos;
        while pos < bytes.len()
            && !bytes[pos].is_ascii_whitespace()
            && !bytes[pos..].starts_with(b"--")
            && !bytes[pos..].starts_with(b"/-")
        {
            pos += 1;
        }
        let token = &source[start..pos];
        if expecting_import_target {
            if token == "all" {
                continue;
            }
            imports.push(token.to_string());
            expecting_import_target = false;
        } else if token == "import" {
            expecting_import_target = true;
        } else if !matches!(token, "module" | "prelude" | "public" | "meta") {
            break;
        }
    }
    imports
}

/// Ensures `theory/Anneal.lean` is absent, all four domain umbrellas
/// (`Anneal.{Scalar,Wp,PureLift,Simd}`) exist in `theory/`,
/// `theory/bundle-manifest.json` includes `Scalar` and `Wp`, excludes
/// `*Canaries*`, and is transitively closed under `Anneal.*` header imports,
/// `Anneal.Scalar`'s closure stays free of `Trusted.*`, `MirWp*`, `LoopInv`,
/// `ClassicalEm`, and `BitTrieLrat`, zero non-canary `theory/` modules import
/// `*Canaries*`, and `scan_lean_tree` still discovers all decoupled
/// `*Canaries*.lean` files for Pass-1 repository `anneal-audit`.
#[test]
fn theory_umbrella_and_manifest_exclude_canaries_and_match() {
    let checkout = repo_root();
    assert!(
        !checkout.join("theory/Anneal.lean").exists(),
        "monolithic theory/Anneal.lean must stay retired in favor of domain umbrellas"
    );
    let (_, manifest) =
        bundle::load_theory_bundle_manifest(&checkout).expect("load theory/bundle-manifest.json");
    let manifest_paths: BTreeSet<String> =
        manifest.modules.iter().map(|m| m.path.clone()).collect();
    assert!(
        !manifest_paths.iter().any(|p| p.contains("Canaries")),
        "bundle-manifest.json must exclude *Canaries* modules: {manifest_paths:?}"
    );
    assert!(
        manifest_paths.contains("theory/Anneal/Scalar.lean"),
        "bundle-manifest.json must bundle theory/Anneal/Scalar.lean"
    );
    assert!(
        manifest_paths.contains("theory/Anneal/Wp.lean"),
        "bundle-manifest.json must bundle theory/Anneal/Wp.lean"
    );
    assert!(
        manifest_paths.contains("theory/Anneal/Framework.lean"),
        "bundle-manifest.json must bundle theory/Anneal/Framework.lean"
    );

    let theory_modules =
        scan_lean_tree(&checkout.join("theory"), "Anneal").expect("scan_lean_tree on theory/");
    assert!(!theory_modules.contains_key("Anneal"));
    for domain_umbrella in ["Anneal.Scalar", "Anneal.Wp", "Anneal.PureLift", "Anneal.Simd"] {
        assert!(
            theory_modules.contains_key(domain_umbrella),
            "expected domain umbrella {domain_umbrella} in theory/"
        );
    }

    let canary_modules: BTreeSet<String> =
        theory_modules.keys().filter(|m| m.contains("Canaries")).cloned().collect();
    assert!(
        canary_modules.contains("Anneal.MirWp.Canaries"),
        "scan_lean_tree must still discover decoupled Anneal.MirWp.Canaries for Pass-1 audit"
    );
    assert!(
        canary_modules.contains("Anneal.F2Simd.Canaries"),
        "scan_lean_tree must still discover decoupled Anneal.F2Simd.Canaries for Pass-1 audit"
    );
    assert!(
        canary_modules.contains("Anneal.ByteRun.Canaries"),
        "scan_lean_tree must still discover decoupled Anneal.ByteRun.Canaries for Pass-1 audit"
    );
    assert!(
        canary_modules.contains("Anneal.OverflowCastJoin.Canaries"),
        "scan_lean_tree must still discover decoupled Anneal.OverflowCastJoin.Canaries for Pass-1 audit"
    );
    assert!(
        canary_modules.contains("Anneal.RefFrame.Canaries"),
        "scan_lean_tree must still discover decoupled Anneal.RefFrame.Canaries for Pass-1 audit"
    );
    assert!(
        canary_modules.contains("Anneal.CallStackUnwind.Canaries"),
        "scan_lean_tree must still discover decoupled Anneal.CallStackUnwind.Canaries for Pass-1 audit"
    );
    assert!(
        canary_modules.contains("Anneal.Framework.Canaries"),
        "scan_lean_tree must still discover decoupled Anneal.Framework.Canaries for Pass-1 audit"
    );
    assert!(
        canary_modules.len() >= 17,
        "expected scan_lean_tree to discover all decoupled *Canaries*.lean modules dynamically, got {canary_modules:?}"
    );

    // Every non-canary module under `theory/` (including bundled and unbundled
    // domain umbrellas) must not import any `*Canaries*` module or monolithic
    // `Anneal`.
    for (module, path) in &theory_modules {
        if canary_modules.contains(module) {
            continue;
        }
        let src = fs::read_to_string(path).unwrap();
        let imps = parse_lean_header_imports_for_test(&src);
        assert!(
            !imps.iter().any(|dep| dep.contains("Canaries")),
            "non-canary theory module {module} must not import any *Canaries* module: {imps:?}"
        );
        assert!(
            !imps.iter().any(|dep| dep == "Anneal"),
            "theory module {module} must not import retired Anneal umbrella: {imps:?}"
        );
    }

    // `theory/bundle-manifest.json` must be transitively closed under
    // `Anneal.*` header imports so every bundled module's theory dependencies
    // are also bundled.
    for rel_path in &manifest_paths {
        let src = fs::read_to_string(checkout.join(rel_path)).unwrap();
        for dep in parse_lean_header_imports_for_test(&src) {
            if dep == "Anneal" || dep.starts_with("Anneal.") {
                let dep_rel = format!("theory/{}.lean", dep.replace('.', "/"));
                assert!(
                    manifest_paths.contains(&dep_rel),
                    "bundled module {rel_path} imports unbundled theory module {dep} ({dep_rel})"
                );
            }
        }
    }

    // Verify `Anneal.Scalar`'s transitive header import closure stays purely
    // constructive and model-independent (excluding `Trusted.*`, `MirWp*`,
    // `LoopInv`, `ClassicalEm`, and `BitTrieLrat`).
    let mut scalar_theory_visited = BTreeSet::new();
    let mut scalar_all_imports = BTreeSet::new();
    let mut queue = VecDeque::from([String::from("Anneal.Scalar")]);
    while let Some(module) = queue.pop_front() {
        if !scalar_theory_visited.insert(module.clone()) {
            continue;
        }
        let path = theory_modules
            .get(&module)
            .unwrap_or_else(|| panic!("missing theory source for {module}"));
        let src = fs::read_to_string(path).unwrap();
        for dep in parse_lean_header_imports_for_test(&src) {
            scalar_all_imports.insert(dep.clone());
            if dep.starts_with("Anneal.") && !scalar_theory_visited.contains(&dep) {
                queue.push_back(dep);
            }
        }
    }
    for imp in &scalar_all_imports {
        assert!(
            imp != "Trusted"
                && !imp.starts_with("Trusted.")
                && imp != "Anneal.MirWp"
                && !imp.starts_with("Anneal.MirWp.")
                && imp != "Anneal.LoopInv"
                && imp != "Anneal.ClassicalEm"
                && imp != "Anneal.BitTrieLrat"
                && !imp.contains("Canaries"),
            "Anneal.Scalar transitive closure must exclude {imp} (closure={scalar_all_imports:?})"
        );
    }
}
