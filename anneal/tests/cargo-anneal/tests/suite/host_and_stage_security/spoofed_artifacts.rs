// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tampered or spoofed files in `.anneal` and proof `.olean` directories,
//! and the retained-artifact digests that show verification ignores them.

use super::*;

fn copy_compiled_module_artifacts(src_dir: &Path, dst_dir: &Path, stems: &[&str]) -> Vec<String> {
    fs::create_dir_all(dst_dir).unwrap();
    let mut copied = Vec::new();
    for entry in fs::read_dir(src_dir).expect("read lean-lib dir") {
        let entry = entry.unwrap();
        if !entry.file_type().unwrap().is_file() {
            continue;
        }
        let name = entry.file_name().to_string_lossy().into_owned();
        if stems.iter().any(|stem| name.starts_with(&format!("{stem}."))) {
            let dst = dst_dir.join(&name);
            fs::copy(entry.path(), &dst).unwrap();
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                fs::set_permissions(&dst, fs::Permissions::from_mode(0o644)).unwrap();
            }
            copied.push(name);
        }
    }
    copied.sort();
    assert!(
        copied.iter().any(|n| n == "Proof.olean") && copied.iter().any(|n| n == "Captured.olean"),
        "expected Proof.olean and Captured.olean in copied artifacts, got {copied:?}"
    );
    copied
}

fn capture_json_semantic_fingerprint(artifacts_dir: &Path) -> Value {
    let raw = fs::read_to_string(artifacts_dir.join("capture/capture.json")).unwrap();
    let manifest: Value = serde_json::from_str(&raw).unwrap();
    let source_hashes: Vec<String> = manifest["source_files"]
        .as_array()
        .unwrap()
        .iter()
        .map(|s| s["sha256"].as_str().unwrap().to_owned())
        .collect();
    json!({
        "program": manifest["program"],
        "census": manifest["census"],
        "selected": manifest["selected"],
        "source_hashes": source_hashes,
    })
}

fn retained_module_sha256(artifacts_dir: &Path, module: &str) -> String {
    let req: Value =
        serde_json::from_slice(&fs::read(artifacts_dir.join("audit-request.json")).unwrap())
            .unwrap();
    req["modules"]
        .as_array()
        .unwrap()
        .iter()
        .find(|m| m["module"] == module)
        .and_then(|m| m["expectedSha256"].as_str())
        .unwrap()
        .to_owned()
}

fn retained_capture_sha256(artifacts_dir: &Path) -> String {
    let req: Value =
        serde_json::from_slice(&fs::read(artifacts_dir.join("audit-request.json")).unwrap())
            .unwrap();
    req["bindings"]["captureSha256"].as_str().unwrap().to_owned()
}

#[test]
fn ignores_tampered_or_spoofed_files_in_dot_anneal_and_proof_olean() {
    let staged = new_workspace("anneal-spoof-").stage().unwrap();
    let work = staged.work_dir();
    let good_dir = corpus_path("scalar_specs/annotated_id");
    let bad_dir = corpus_path("scalar_specs/wrong_id_returns_zero");

    let good_rs = fs::read(good_dir.join("lib.rs")).unwrap();
    let spec_lean = fs::read(good_dir.join("Spec.lean")).unwrap();
    let proof_lean = fs::read(good_dir.join("Proof.lean")).unwrap();
    let bad_rs = fs::read(bad_dir.join("lib.rs")).unwrap();

    // 1. Unspoofed verifying baseline.
    let rust_base = work.join("rust-base");
    let lean_base = work.join("lean-base");
    fs::create_dir_all(&rust_base).unwrap();
    fs::create_dir_all(&lean_base).unwrap();
    fs::write(rust_base.join("lib.rs"), &good_rs).unwrap();
    fs::write(lean_base.join("Spec.lean"), &spec_lean).unwrap();
    fs::write(lean_base.join("Proof.lean"), &proof_lean).unwrap();
    let base_req = subcrate_request_json(&rust_base, "lib.rs", "annotated_id", &lean_base);
    let base_req_path = write_json_file(&work.join("base-req.json"), &base_req);
    let base_art = work.join("art-good-baseline");
    let base_run = run_verify_strs(
        &staged,
        &[
            "--request",
            base_req_path.to_str().unwrap(),
            "--artifacts",
            base_art.to_str().unwrap(),
            "--export-lean-lib",
        ],
    );
    let base_ok = expect_verified(&base_run, "crate_verified", true);
    assert_verified_untainted(&base_run.output).unwrap();
    assert!(cargo_anneal::is_sha256_hex(&base_ok.capture_sha256));
    assert_eq!(base_ok.capture_sha256, retained_capture_sha256(&base_art));

    let good_cap_sha = base_ok.capture_sha256.clone();
    let good_capture_json = fs::read(base_art.join("capture/capture.json")).unwrap();
    assert_eq!(good_cap_sha, sha256_hex(&good_capture_json));
    let good_captured_lean = fs::read(base_art.join("capture/Captured.lean")).unwrap();
    let good_expected_lean = fs::read(base_art.join("generated/Expected.lean")).unwrap();
    let good_mod_sha = retained_module_sha256(&base_art, "Captured");
    assert_eq!(good_mod_sha, sha256_hex(&good_captured_lean));
    let good_fingerprint = capture_json_semantic_fingerprint(&base_art);
    let good_lean_lib = base_art.join("lean-lib");

    // 2. Unspoofed failing baseline establishes distinct capture digests.
    let rust_bad_base = work.join("rust-bad-base");
    fs::create_dir_all(&rust_bad_base).unwrap();
    fs::write(rust_bad_base.join("lib.rs"), &bad_rs).unwrap();
    let bad_base_req =
        subcrate_request_json(&rust_bad_base, "lib.rs", "annotated_id", &lean_base);
    let bad_base_req_path = write_json_file(&work.join("bad-base-req.json"), &bad_base_req);
    let bad_base_art = work.join("art-bad-baseline");
    let bad_base_run = run_verify_strs(
        &staged,
        &[
            "--request",
            bad_base_req_path.to_str().unwrap(),
            "--artifacts",
            bad_base_art.to_str().unwrap(),
        ],
    );
    expect_failed(&bad_base_run, 1, "proof_failed", Some("audit"), "Proof.lean");
    let bad_cap_sha = retained_capture_sha256(&bad_base_art);
    let bad_mod_sha = retained_module_sha256(&bad_base_art, "Captured");
    let bad_fingerprint = capture_json_semantic_fingerprint(&bad_base_art);
    let bad_captured_lean = fs::read(bad_base_art.join("capture/Captured.lean")).unwrap();
    assert_ne!(bad_cap_sha, good_cap_sha);
    assert_ne!(bad_mod_sha, good_mod_sha);
    assert_ne!(bad_fingerprint, good_fingerprint);
    assert_ne!(bad_captured_lean, good_captured_lean);

    // 3. Direction (a): good crate with breaking spoofs and corrupt `.olean`s.
    let rust_a = work.join("rust-good-spoofed");
    let lean_a = work.join("lean-good-spoofed");
    fs::create_dir_all(&rust_a).unwrap();
    fs::create_dir_all(&lean_a).unwrap();
    fs::write(rust_a.join("lib.rs"), &good_rs).unwrap();
    fs::write(lean_a.join("Spec.lean"), &spec_lean).unwrap();
    fs::write(lean_a.join("Proof.lean"), &proof_lean).unwrap();

    let stems = ["Captured", "Spec", "Expected", "Proof"];
    let copied_names = copy_compiled_module_artifacts(&good_lean_lib, &lean_a, &stems);
    fs::create_dir_all(lean_a.join(".anneal")).unwrap();
    for name in &copied_names {
        fs::write(lean_a.join(name), b"corrupt olean bytes").unwrap();
        fs::write(lean_a.join(".anneal").join(name), b"corrupt olean bytes").unwrap();
    }
    let breaking_captured = "prelude\nimport Trusted.MirAst\nnamespace Captured\n\
                             def program : Trusted.MirAst.Program := { bodies := [] }\n\
                             end Captured\n";
    let invalid_lean = "this is intentionally invalid Lean syntax !!!\n";
    fs::write(lean_a.join(".anneal/Captured.lean"), breaking_captured).unwrap();
    fs::write(lean_a.join(".anneal/Proof.lean"), invalid_lean).unwrap();
    fs::write(lean_a.join(".anneal/Spec.lean"), invalid_lean).unwrap();
    fs::write(lean_a.join(".anneal/capture.json"), b"{not json").unwrap();

    fs::create_dir_all(rust_a.join(".anneal")).unwrap();
    fs::write(rust_a.join(".anneal/Captured.lean"), breaking_captured).unwrap();
    fs::write(rust_a.join(".anneal/Proof.lean"), invalid_lean).unwrap();
    fs::write(rust_a.join(".anneal/capture.json"), b"{not json").unwrap();
    fs::write(rust_a.join(".anneal/poison.rs"), b"this is invalid Rust !!!\n").unwrap();

    let req_a = subcrate_request_json(&rust_a, "lib.rs", "annotated_id", &lean_a);
    let req_a_path = write_json_file(&work.join("req-a.json"), &req_a);
    let art_a = work.join("art-good-spoofed");
    let run_a = run_verify_strs(
        &staged,
        &["--request", req_a_path.to_str().unwrap(), "--artifacts", art_a.to_str().unwrap()],
    );
    let ok_a = expect_verified(&run_a, "crate_verified", true);
    assert_eq!(ok_a.capture_sha256, retained_capture_sha256(&art_a));
    assert_ne!(ok_a.capture_sha256, sha256_hex(b"{not json"));
    assert_eq!(
        ok_a.audit["moduleIdentities"]["Captured"]["sourceSha256"].as_str(),
        Some(good_mod_sha.as_str())
    );
    assert_eq!(retained_module_sha256(&art_a, "Captured"), good_mod_sha);
    assert_eq!(capture_json_semantic_fingerprint(&art_a), good_fingerprint);
    assert_eq!(fs::read(art_a.join("capture/Captured.lean")).unwrap(), good_captured_lean);

    // 4. Direction (b): failing program with GENUINE enabling spoofs and
    //    precompiled `.olean` artifacts copied from `base_art`.
    let rust_b = work.join("rust-bad-spoofed");
    let lean_b = work.join("lean-bad-spoofed");
    fs::create_dir_all(&rust_b).unwrap();
    fs::create_dir_all(&lean_b).unwrap();
    fs::write(rust_b.join("lib.rs"), &bad_rs).unwrap();
    fs::write(lean_b.join("Spec.lean"), &spec_lean).unwrap();
    fs::write(lean_b.join("Proof.lean"), &proof_lean).unwrap();

    copy_compiled_module_artifacts(&good_lean_lib, &lean_b, &stems);
    copy_compiled_module_artifacts(&good_lean_lib, &lean_b.join(".anneal"), &stems);
    copy_compiled_module_artifacts(&good_lean_lib, &rust_b.join(".anneal"), &stems);
    for dot_anneal in [lean_b.join(".anneal"), rust_b.join(".anneal")] {
        fs::write(dot_anneal.join("Captured.lean"), &good_captured_lean).unwrap();
        fs::write(dot_anneal.join("capture.json"), &good_capture_json).unwrap();
        fs::write(dot_anneal.join("Spec.lean"), &spec_lean).unwrap();
        fs::write(dot_anneal.join("Proof.lean"), &proof_lean).unwrap();
        fs::write(dot_anneal.join("Expected.lean"), &good_expected_lean).unwrap();
    }
    fs::write(rust_b.join(".anneal/lib.rs"), &good_rs).unwrap();

    let req_b = subcrate_request_json(&rust_b, "lib.rs", "annotated_id", &lean_b);
    let req_b_path = write_json_file(&work.join("req-b.json"), &req_b);
    let art_b = work.join("art-bad-spoofed");
    let run_b = run_verify_strs(
        &staged,
        &["--request", req_b_path.to_str().unwrap(), "--artifacts", art_b.to_str().unwrap()],
    );
    expect_failed(&run_b, 1, "proof_failed", Some("audit"), "Proof.lean");
    assert_ne!(retained_capture_sha256(&art_b), good_cap_sha);
    assert_eq!(retained_module_sha256(&art_b, "Captured"), bad_mod_sha);
    assert_eq!(capture_json_semantic_fingerprint(&art_b), bad_fingerprint);
    assert_eq!(fs::read(art_b.join("capture/Captured.lean")).unwrap(), bad_captured_lean);
}

#[cfg(test)]
mod tests {
    #[cfg(unix)]
    use std::os::unix::fs::PermissionsExt;

    use super::*;

    #[test]
    fn copy_compiled_module_artifacts_filters_perms_and_guards_required() {
        let (t, po, stems) = (tempfile::tempdir().unwrap(), "Proof.olean", ["Proof", "Captured"]);
        let (s, d, cp) = (t.path().join("s"), t.path().join("d"), copy_compiled_module_artifacts);
        fs::create_dir_all(s.join("Proof.dir")).unwrap();
        for f in [po, "Captured.olean", "Proof.ir", "ProofExtra.olean", "Other.olean"] {
            fs::write(s.join(f), b"x").unwrap();
        }
        #[cfg(unix)]
        fs::set_permissions(s.join(po), fs::Permissions::from_mode(0o444)).unwrap();
        assert_eq!(cp(&s, &d, &stems), ["Captured.olean", "Proof.ir", po]);
        assert!("ProofExtra.olean,Other.olean,Proof.dir".split(',').all(|f| !d.join(f).exists()));
        #[cfg(unix)]
        assert_eq!(fs::metadata(d.join(po)).unwrap().permissions().mode() & 0o777, 0o644);
        fs::remove_file(s.join(po)).unwrap();
        assert!(std::panic::catch_unwind(|| cp(&s, &t.path().join("d2"), &stems)).is_err());
        fs::write(s.join(po), b"x").unwrap();
        fs::remove_file(s.join("Captured.olean")).unwrap();
        assert!(std::panic::catch_unwind(|| cp(&s, &t.path().join("d3"), &stems)).is_err());
    }

    #[test]
    fn semantic_fingerprint_and_retained_digests_read_manifest_and_request() {
        let tmp = tempfile::tempdir().unwrap();
        let (d, r, c) = (tmp.path(), retained_module_sha256, retained_capture_sha256);
        fs::create_dir_all(d.join("capture")).unwrap();
        fs::write(d.join("capture/capture.json"), r#"{"timestamp":99,"program":1,"census":[1],"selected":["f"],"source_files":[{"path":"a.rs","sha256":"h1"},{"path":"b.rs","sha256":"h2"}]}"#).unwrap();
        fs::write(d.join("audit-request.json"), r#"{"modules":[{"module":"Captured","expectedSha256":"c"},{"module":"Proof","expectedSha256":"p"}],"bindings":{"captureSha256":"k"}}"#).unwrap();
        let w = r#"{"census":[1],"program":1,"selected":["f"],"source_hashes":["h1","h2"]}"#;
        assert_eq!(capture_json_semantic_fingerprint(d), serde_json::from_str::<Value>(w).unwrap());
        assert!(r(d, "Proof") == "p" && r(d, "Captured") == "c" && c(d) == "k");
    }
}
