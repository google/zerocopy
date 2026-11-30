// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Bundled `Anneal.AiPcc` regression on verbatim `zerocopy/src/`.

use super::*;

const ZEROCOPY_SOURCE_FILES: &[&str] = &[
    "byte_slice.rs",
    "byteorder.rs",
    "deprecated.rs",
    "error.rs",
    "impls.rs",
    "layout.rs",
    "lib.rs",
    "macros.rs",
    "pointer/inner.rs",
    "pointer/invariant.rs",
    "pointer/mod.rs",
    "pointer/ptr.rs",
    "pointer/transmute.rs",
    "ref.rs",
    "split_at.rs",
    "util/macro_util.rs",
    "util/macros.rs",
    "util/mod.rs",
    "wrappers.rs",
];

/// Proves verbatim `zerocopy/src/` `<usize as PointerMetadata>` elem-count
/// helpers via bundled `Anneal.AiPcc.MirPcc` with zero manual WP stepping.
#[test]
fn verifies_verbatim_zerocopy_usize_metadata_via_bundled_aipcc() {
    let tools = Tools::discover();
    let dir = TempDir::new().unwrap();
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&lean_dir).unwrap();
    fs::write(lean_dir.join("Spec.lean"), AIPCC_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), AIPCC_TWO_BODY_PROOF).unwrap();

    let zc_src =
        fs::canonicalize(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../zerocopy/src"))
            .expect("locate unmodified zerocopy/src");
    let request = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": zc_src.to_str().unwrap(),
            "crate_root": "lib.rs",
            "crate_name": "zerocopy",
            "edition": "2021",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": ["no_zerocopy_allocator_api_1_100_0"],
            "env": {"CARGO_PKG_VERSION": "0.8.64"},
            "source_files": ZEROCOPY_SOURCE_FILES
        },
        "scope": {
            "kind": "selected_unit",
            "roots": [
                "<usize as PointerMetadata>::from_elem_count",
                "<usize as PointerMetadata>::to_elem_count"
            ]
        },
        "proof": {
            "source_root": lean_dir.to_str().unwrap(),
            "specification": "Spec.specs",
            "theorem": "Proof.verify",
            "sources": [
                {"module": "Spec", "path": "Spec.lean", "role": "specification"},
                {"module": "Proof", "path": "Proof.lean", "role": "proof"}
            ]
        }
    });

    let (value, output) = run_request(&tools, dir.path(), "zerocopy-aipcc-ok", &request);
    assert_untainted_receipt("zerocopy-aipcc-ok", &value, &output, "selected_unit_verified");
}
fn base_req(zc: &Path, ld: &Path) -> Value {
    json!({
        "schema_version": 1,
        "compilation": {
            "source_root": zc.to_str().unwrap(),
            "crate_root": "lib.rs",
            "crate_name": "zerocopy",
            "edition": "2021",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": ["no_zerocopy_allocator_api_1_100_0"],
            "env": {"CARGO_PKG_VERSION": "0.8.64"},
            "source_files": ZEROCOPY_SOURCE_FILES
        },
        "scope": {
            "kind": "selected_unit",
            "roots": [
                "<usize as PointerMetadata>::from_elem_count",
                "<usize as PointerMetadata>::to_elem_count"
            ]
        },
        "proof": {
            "source_root": ld.to_str().unwrap(),
            "specification": "Spec.specs",
            "theorem": "Proof.verify",
            "sources": [
                {"module": "Spec", "path": "Spec.lean", "role": "specification"},
                {"module": "Proof", "path": "Proof.lean", "role": "proof"}
            ]
        }
    })
}

struct ExpectedFailure<'a> {
    status: &'a str,
    phase: &'a str,
    detail: &'a [&'a str],
    stderr: Option<&'a str>,
}

fn expect_fail(tools: &Tools, dir: &Path, name: &str, req: &Value, expected: ExpectedFailure<'_>) {
    let (v, o) = run_request(tools, dir, name, req);
    let code = if matches!(expected.status, "unsupported" | "proof_failed") { 1 } else { 2 };
    assert_eq!(o.status.code(), Some(code), "{name}: {v}");
    assert_eq!(v["status"], expected.status, "{name}: {v}");
    assert_eq!(v["phase"], expected.phase, "{name}: {v}");
    let detail = v["detail"].as_str().unwrap_or_else(|| panic!("{name}: missing detail: {v}"));
    let stderr = String::from_utf8_lossy(&o.stderr);
    for needle in expected.detail {
        assert!(
            detail.contains(needle),
            "{name}: expected detail containing {needle:?}, got {detail:?}\nstderr:\n{stderr}"
        );
    }
    if let Some(needle) = expected.stderr {
        assert!(
            stderr.contains(needle),
            "{name}: expected stderr containing {needle:?}, got:\n{stderr}\ndetail:\n{detail}"
        );
    }
}

#[test]
fn rejects_invalid_zerocopy_request_scope_cfg_env_and_sources() {
    let tools = Tools::discover();
    let dir = TempDir::new().unwrap();
    let ld = dir.path().join("lean");
    fs::create_dir_all(&ld).unwrap();
    fs::write(ld.join("Spec.lean"), AIPCC_SPEC).unwrap();
    fs::write(ld.join("Proof.lean"), AIPCC_TWO_BODY_PROOF).unwrap();
    let zc = fs::canonicalize(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../zerocopy/src"))
        .unwrap();
    let base = base_req(&zc, &ld);
    let chk = |name: &str, expected: ExpectedFailure<'_>, f: &dyn Fn(&mut Value)| {
        let mut r = base.clone();
        f(&mut r);
        expect_fail(&tools, dir.path(), name, &r, expected);
    };
    fn req_fail<'a>(detail: &'a [&'a str]) -> ExpectedFailure<'a> {
        ExpectedFailure { status: "unsupported", phase: "request", detail, stderr: None }
    }
    fn inp_fail<'a>(detail: &'a [&'a str]) -> ExpectedFailure<'a> {
        ExpectedFailure { status: "unsupported", phase: "inputs", detail, stderr: None }
    }
    fn prf_fail<'a>(detail: &'a [&'a str]) -> ExpectedFailure<'a> {
        ExpectedFailure { status: "unsupported", phase: "proof", detail, stderr: None }
    }
    fn cmp_fail(stderr: &str) -> ExpectedFailure<'_> {
        ExpectedFailure {
            status: "compiler_failed",
            phase: "capture",
            detail: &["rustc rejected the compilation"],
            stderr: Some(stderr),
        }
    }

    chk("bad-ver", req_fail(&["unsupported or empty compilation request"]), &|r| {
        r["schema_version"] = json!(2);
    });
    chk("empty-srcs", req_fail(&["unsupported or empty compilation request"]), &|r| {
        r["compilation"]["source_files"] = json!([]);
    });
    chk("empty-roots", req_fail(&["empty selected scope"]), &|r| {
        r["scope"]["roots"] = json!([]);
    });
    chk("bad-spec", req_fail(&["invalid Lean declaration identifier"]), &|r| {
        r["proof"]["specification"] = json!("Spec.bad ident");
        r["proof"]["specification_module"] = json!("Spec");
    });
    chk("bad-spec-mod", req_fail(&["invalid specification module"]), &|r| {
        r["proof"]["specification_module"] = json!("bad mod");
    });
    chk("bad-thm-mod", req_fail(&["invalid theorem module"]), &|r| {
        r["proof"]["theorem_module"] = json!("bad mod");
    });
    for (k, v, tag, expected) in [
        ("", "1", "e1", "environment variable name must not be empty"),
        ("A=B", "C", "e2", "environment variable name must not contain '='"),
        ("A\0B", "C", "e3", "environment binding must not contain NUL bytes"),
        ("A", "B\0C", "e4", "environment binding must not contain NUL bytes"),
    ] {
        chk(tag, req_fail(&[expected]), &|r| r["compilation"]["env"] = json!({k: v}));
    }
    chk("dup-src", inp_fail(&["duplicate source input"]), &|r| {
        r["compilation"]["source_files"] = json!(["lib.rs", "lib.rs"]);
    });
    chk("no-crate-root", inp_fail(&["crate_root is not a declared source"]), &|r| {
        let xs: Vec<_> = ZEROCOPY_SOURCE_FILES.iter().copied().filter(|p| *p != "lib.rs").collect();
        r["compilation"]["source_files"] = json!(xs);
    });
    chk("abs-src", inp_fail(&["input paths must be clean relative paths"]), &|r| {
        r["compilation"]["source_files"] = json!(["lib.rs", zc.join("error.rs")]);
    });
    chk("missing-root-dir", inp_fail(&["source_root is not an existing directory"]), &|r| {
        r["compilation"]["source_root"] = json!(dir.path().join("nope"));
    });
    chk("reserved-mod", prf_fail(&["invalid, duplicate or reserved proof module"]), &|r| {
        r["proof"]["sources"].as_array_mut().unwrap().push(json!({
            "module": "Init", "path": "Proof.lean", "role": "proof"
        }));
    });
    chk(
        "missing-spec-role",
        prf_fail(&["specification and theorem must have their declared source roles"]),
        &|r| r["proof"]["sources"][0]["role"] = json!("proof"),
    );
    chk(
        "missing-proof-role",
        prf_fail(&["specification and theorem must have their declared source roles"]),
        &|r| r["proof"]["sources"][1]["role"] = json!("specification"),
    );

    chk(
        "unknown-root",
        ExpectedFailure {
            status: "unsupported",
            phase: "capture",
            detail: &["selected definitions not found", "zerocopy::no_such_item"],
            stderr: None,
        },
        &|r| {
            r["scope"]["roots"] =
                json!(["<usize as PointerMetadata>::from_elem_count", "zerocopy::no_such_item"]);
        },
    );
    chk(
        "missing-env",
        cmp_fail("environment variable `CARGO_PKG_VERSION` not defined at compile time"),
        &|r| r["compilation"]["env"] = json!({}),
    );
    chk("bad-cfg", cmp_fail("invalid `--cfg` argument: `bad cfg`"), &|r| {
        r["compilation"]["cfg"] = json!(["bad cfg"]);
    });
    chk("missing-ptr-mod", cmp_fail("file not found for module `pointer`"), &|r| {
        let xs: Vec<_> =
            ZEROCOPY_SOURCE_FILES.iter().copied().filter(|p| *p != "pointer/mod.rs").collect();
        r["compilation"]["source_files"] = json!(xs);
    });

    let sl = dir.path().join("lean_sym");
    fs::create_dir_all(&sl).unwrap();
    fs::write(sl.join("Spec.lean"), AIPCC_SPEC).unwrap();
    std::os::unix::fs::symlink(ld.join("Proof.lean"), sl.join("Proof.lean")).unwrap();
    let mut rs = base.clone();
    rs["proof"]["source_root"] = json!(sl.to_str().unwrap());
    expect_fail(
        &tools,
        dir.path(),
        "sym-proof",
        &rs,
        inp_fail(&["not a declared regular file", "Proof.lean"]),
    );
}

#[test]
fn rejects_tampered_spec_and_incomplete_proof_on_zerocopy_selected_unit() {
    let tools = Tools::discover();
    let dir = TempDir::new().unwrap();
    let ld = dir.path().join("lean");
    fs::create_dir_all(&ld).unwrap();
    let zc = fs::canonicalize(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../zerocopy/src"))
        .unwrap();
    let req = base_req(&zc, &ld);

    fs::write(
        ld.join("Spec.lean"),
        AIPCC_SPEC
            .replace("property := fun _ => True", "property := fun p => p.bodies.length = 99"),
    )
    .unwrap();
    fs::write(ld.join("Proof.lean"), AIPCC_TWO_BODY_PROOF).unwrap();
    expect_fail(
        &tools,
        dir.path(),
        "bad-spec-prop",
        &req,
        ExpectedFailure {
            status: "proof_failed",
            phase: "audit",
            detail: &["Proof.lean", "specs.property"],
            stderr: None,
        },
    );

    fs::write(ld.join("Spec.lean"), AIPCC_SPEC).unwrap();
    fs::write(
        ld.join("Proof.lean"),
        AIPCC_TWO_BODY_PROOF.replace(
            "⟨body0_verified, body1_verified, True.intro⟩",
            "⟨body0_verified, True.intro⟩",
        ),
    )
    .unwrap();
    expect_fail(
        &tools,
        dir.path(),
        "incomplete-proof",
        &req,
        ExpectedFailure {
            status: "proof_failed",
            phase: "audit",
            detail: &["Proof.lean", "Captured.body_1", "⟨body0_verified, True.intro⟩"],
            stderr: None,
        },
    );
}
