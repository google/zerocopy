// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests for `LeanSession::prepare` staging against post-prepare tamper.

use super::*;

pub(super) fn lean_session_prepare_stages_non_store_lean_and_capture_against_post_prepare_tamper() {
    use std::os::unix::fs::{MetadataExt as _, PermissionsExt as _};

    let tmp = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();
    let anneal_root = base.join("anneal");
    let tc = base.join("writable-lean-tc");
    let rust_sys = base.join("rust-sys");
    for d in [tc.join("bin"), tc.join("lib/lean"), rust_sys.join("bin"), rust_sys.join("lib")] {
        fs::create_dir_all(d).unwrap();
    }
    for spec in MIR_TOTAL_DAG {
        let rel_mod = spec.module.replace('.', "/");
        let lean_src = anneal_root.join(spec.rel_tree).join(format!("{rel_mod}.lean"));
        fs::create_dir_all(lean_src.parent().unwrap()).unwrap();
        fs::write(&lean_src, "-- stub\n").unwrap();
    }
    fs::write(rust_sys.join("bin/rustc"), "#!/bin/sh\nexit 0\n").unwrap();
    fs::set_permissions(rust_sys.join("bin/rustc"), fs::Permissions::from_mode(0o755)).unwrap();
    fs::write(tc.join("lib/lean/Init.olean"), b"init").unwrap();
    fs::write(tc.join("lib/libleanshared.so"), b"lean-so").unwrap();

    let cap_bin = base.join("writable-capture");
    let cap_script = "#!/bin/sh\nset -eu\n\
         outdir=\"\"\nwhile [ \"$#\" -gt 0 ]; do\n\
           case \"$1\" in --out-dir) outdir=\"$2\"; shift 2 ;; *) shift ;; esac\n\
         done\n\
         mkdir -p \"$outdir\"\n\
         echo '-- stub' > \"$outdir/Captured.lean\"\n\
         echo '{\"program\":{\"bodies\":[{\"identity\":\"rust-path-v1::fuzz_ok\",\"arg_count\":0,\"local_tys\":[\"u32\"],\"blocks\":[{\"statements\":[],\"terminator\":{\"kind\":\"return\"}}]}]}}' > \"$outdir/capture.json\"\n\
         printf '{\"status\":\"captured\",\"capture\":\"%s/capture.json\",\"lean\":\"%s/Captured.lean\"}\\n' \"$outdir\" \"$outdir\"\n";
    fs::write(&cap_bin, cap_script).unwrap();
    fs::set_permissions(&cap_bin, fs::Permissions::from_mode(0o755)).unwrap();

    let lean_bin = tc.join("bin/lean");
    let lean_script = "#!/bin/sh\nset -eu\n\
         if [ \"${1:-}\" = \"--print-prefix\" ]; then\n\
           bin_dir=$(cd \"$(dirname \"$0\")\" && pwd -P)\n\
           dirname \"$bin_dir\"\n\
           exit 0\n\
         fi\n\
         out=\"\"\n\
         while [ \"$#\" -gt 0 ]; do\n\
           case \"$1\" in\n\
             -o) out=\"$2\"; shift 2 ;;\n\
             -R|-D) shift 2 ;;\n\
             *) shift ;;\n\
           esac\n\
         done\n\
         if [ -n \"$out\" ]; then mkdir -p \"$(dirname \"$out\")\"; : > \"$out\"; exit 0; fi\n\
         echo '\"ANNEAL_LEAN_CASE:c0:BODY|0|rust-path-v1::fuzz_ok|MR0:RETURNED:INT:i32:u:7\"'\n";
    fs::write(&lean_bin, lean_script).unwrap();
    fs::set_permissions(&lean_bin, fs::Permissions::from_mode(0o755)).unwrap();

    let tools = ToolchainEnv {
        sysroot: rust_sys,
        lean: lean_bin.clone(),
        lean_bin_dir: tc.join("bin"),
        cli: None,
        capture: Some(cap_bin.clone()),
        auditor: None,
        has_ndjson_quorum_tools: false,
    };
    let session =
        LeanSession::prepare_at(&anneal_root, &tools, &base.join("lean-cache"), &base, None)
            .expect("LeanSession::prepare_at must succeed on clean writable Lean toolchain");

    assert_ne!(session.lean_bin, lean_bin);
    assert_ne!(session.capture_bin, cap_bin);
    assert!(session._lean_dag_staging.is_some());
    assert_ne!(session.olean_paths[0], base.join("lean-cache"));
    assert_eq!(
        fs::symlink_metadata(&session.olean_paths[0]).unwrap().permissions().mode() & 0o777,
        0o555
    );
    for staged in [&session.lean_bin, &session.capture_bin] {
        let meta = fs::symlink_metadata(staged).unwrap();
        assert!(!meta.file_type().is_symlink());
        assert_eq!(meta.nlink(), 1);
        assert_eq!(meta.permissions().mode() & 0o777, 0o555);
        assert_eq!(
            fs::symlink_metadata(staged.parent().unwrap()).unwrap().permissions().mode() & 0o777,
            0o555
        );
    }
    let lean_path_dirs: Vec<PathBuf> = env::split_paths(&session.lean_child_path).collect();
    assert!(lean_path_dirs.contains(&session.lean_bin.parent().unwrap().to_path_buf()));
    assert!(!lean_path_dirs.contains(&tc.join("bin")));
    assert_eq!(
        session.olean_paths.last().map(PathBuf::as_path),
        Some(session.lean_bin.parent().unwrap().parent().unwrap().join("lib/lean").as_path())
    );

    // Overwrite original `lean_bin` and `capture_bin` after prepare:
    // session must keep executing the frozen immutable staged copies.
    fs::write(&lean_bin, "#!/bin/sh\necho TAMPERED_LEAN >&2\nexit 99\n").unwrap();
    fs::write(&cap_bin, "#!/bin/sh\necho TAMPERED_CAP >&2\nexit 99\n").unwrap();
    let prog = crate::r#gen::GenProgram {
        case_id: "c0".to_owned(),
        fn_name: "fuzz_ok".to_owned(),
        master_seed: 1,
        case_index: 0,
        category: crate::r#gen::GenCategory::SafeAdmitted,
        is_unsafe: false,
        params: vec![],
        locals: vec![],
        body: vec![],
        ret_ty: crate::r#gen::GenType::Int(IntKind::U32),
        ret_expr: crate::r#gen::GenExpr::Lit(MirValue::Int { int_kind: IntKind::U32, bits: 7 }),
        fuel: 100,
    };
    let res = session
        .capture_and_evaluate_fuzz_batch(&base.join("group_tmp"), "tmp_mod", &[&prog])
        .expect("staged lean and capture binaries must resist post-prepare source tamper");
    assert_eq!(
        res["c0"].outcome,
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 7 } }
    );
}

#[test]
fn path_hash_module_keyword_and_prebuilt_security_helpers_enforce_boundaries() {
    use std::os::unix::fs::symlink;

    assert_eq!(shard_module_rel_path("Captured.Shard0").unwrap(), PathBuf::from("Captured/Shard0"));
    for bad in ["", "Other.Mod", "Captured.", "Captured..A", "Captured.bad-seg", "Captured.a/b"] {
        assert!(shard_module_rel_path(bad).is_err(), "{bad:?}");
    }

    assert!(is_sha256_hex(&"a".repeat(64)) && is_sha256_hex(&"A0".repeat(32)));
    for bad in [&"a".repeat(63), &"a".repeat(65), &format!("{}g", "a".repeat(63))] {
        assert!(!is_sha256_hex(bad));
    }

    assert!(source_starts_with_module_keyword(b"  -- c\n/- nested /- -/ -/\nmodule--tail\n"));
    assert!(source_starts_with_module_keyword(b"module"));
    for bad in [&b"moduleFoo\n"[..], b"prelude\nmodule\n", b""] {
        assert!(!source_starts_with_module_keyword(bad));
    }

    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let pb = root.join("pb");
    let out = root.join("outside.olean");
    fs::create_dir_all(pb.join("sub")).unwrap();
    fs::write(pb.join("sub/A.olean"), b"ok").unwrap();
    fs::write(&out, b"bad").unwrap();
    symlink(&out, pb.join("link.olean")).unwrap();
    symlink(pb.join("sub/A.olean"), pb.join("in_link.olean")).unwrap();
    assert_eq!(resolve_safe_prebuilt_part(&pb, "sub/A.olean").unwrap(), pb.join("sub/A.olean"));
    for bad in ["", "../outside.olean", "/tmp/x", ".", "sub", "link.olean", "in_link.olean"] {
        assert!(resolve_safe_prebuilt_part(&pb, bad).is_err(), "{bad:?}");
    }

    let pkgs = ["Init", "Std"];
    assert!(is_lean_sysroot_artifact_rel_for_packages("Init/Data.olean", &pkgs));
    assert!(is_lean_sysroot_artifact_rel_for_packages("Std.ir.sig", &pkgs));
    for bad in ["Lean/Foo.olean", "InitFoo/Bar.olean", "Init/Data.rs"] {
        assert!(!is_lean_sysroot_artifact_rel_for_packages(bad, &pkgs));
    }
    for ok in [
        "Trusted.MirAst",
        "Trusted.MirAst.X",
        "Trusted.MirModel",
        "Trusted.MirSemantics.State",
        "Anneal.MirTotal",
        "Anneal.MirTotal.S",
        "TestRoot.C",
    ] {
        assert!(module_needs_eval_ir(ok), "{ok}");
    }
    for no in ["Trusted.MirModel.X", "Trusted.MirAstFoo", "Init.Data"] {
        assert!(!module_needs_eval_ir(no), "{no}");
    }
}

#[test]
fn lean_val_expr_and_val_uses_128bit_cover_all_variants() {
    let i128_v = MirValue::Int { int_kind: IntKind::I128, bits: 1 };
    let u64_v = MirValue::Int { int_kind: IntKind::U64, bits: 9 };
    let ovf_128 = MirValue::OverflowPair { int_kind: IntKind::U128, bits: 3, overflow: true };
    let ovf_64 = MirValue::OverflowPair { int_kind: IntKind::I64, bits: 3, overflow: false };
    assert!(val_uses_128bit(&i128_v) && val_uses_128bit(&ovf_128));
    assert!(
        !val_uses_128bit(&u64_v) && !val_uses_128bit(&ovf_64) && !val_uses_128bit(&MirValue::Unit)
    );

    assert_eq!(lean_val_expr(&u64_v, 1, 0).unwrap(), ".scalar ⟨.i64, false, BitVec.ofNat 128 9⟩");
    assert_eq!(lean_val_expr(&MirValue::Bool { value: true }, 1, 0).unwrap(), ".bool true");
    assert_eq!(lean_val_expr(&MirValue::Bool { value: false }, 1, 0).unwrap(), ".bool false");
    assert_eq!(
        lean_val_expr(&MirValue::Char { scalar: 0x03BB }, 1, 0).unwrap(),
        ".char (Char.ofNat 955)"
    );
    assert!(lean_val_expr(&MirValue::Char { scalar: 0xD800 }, 1, 0).is_err());
    assert_eq!(
        lean_val_expr(&MirValue::Ordering { value: OrderingKind::Less }, 1, 0).unwrap(),
        ".ordering .less"
    );
    assert_eq!(lean_val_expr(&MirValue::Unit, 1, 0).unwrap(), ".unit");
    assert_eq!(
        lean_val_expr(&ovf_128, 1, 0).unwrap(),
        ".tuple [.scalar ⟨.i128, false, BitVec.ofNat 128 3⟩, .bool true]"
    );
    assert_eq!(
        lean_val_expr(
            &MirValue::Enum { enum_type: "E".into(), variant: "V".into(), variant_index: 2 },
            4,
            1
        )
        .unwrap(),
        "(argEnumVal Captured.program 4 1 2)"
    );
}

#[test]
fn parse_lean_payload_and_val_spec_decode_all_tags_and_reject_invalid() {
    use ObservedOutcome::*;
    assert!(matches!(parse_lean_payload("INIT_UNSUPPORTED"), Ok(InitUnsupported { .. })));
    assert!(matches!(parse_lean_payload("INIT_UNDEFINED"), Ok(InitUnsupported { .. })));
    assert_eq!(
        parse_lean_payload("FAULT:undefined"),
        Ok(UndefinedBehavior { detail: "Trusted.MirSemantics.FaultKind.undefined".into() })
    );
    assert_eq!(
        parse_lean_payload("FAULT:undefined:"),
        Ok(UndefinedBehavior { detail: "Trusted.MirSemantics.FaultKind.undefined".into() })
    );
    assert_eq!(
        parse_lean_payload("FAULT:undefined:oob"),
        Ok(UndefinedBehavior { detail: "Trusted.MirSemantics.FaultKind.undefined (oob)".into() })
    );
    assert!(matches!(parse_lean_payload("FAULT:unsupported"), Ok(Unsupported { .. })));
    assert!(matches!(parse_lean_payload("OUT_OF_FUEL"), Ok(OutOfFuel { .. })));
    assert!(matches!(parse_lean_payload("UNWOUND"), Ok(Unwound { .. })));
    assert!(matches!(parse_lean_payload("ABORTED"), Ok(AbnormalAbort { .. })));
    assert!(parse_lean_payload("BOGUS").is_err());

    assert_eq!(check_canonical_bits(IntKind::U8, "255"), Ok(255));
    assert!(check_canonical_bits(IntKind::U8, "256").is_err());
    assert_eq!(parse_lean_val_spec("UNIT"), Ok(MirValue::Unit));
    assert_eq!(parse_lean_val_spec("BOOL:true"), Ok(MirValue::Bool { value: true }));
    assert_eq!(parse_lean_val_spec("BOOL:false"), Ok(MirValue::Bool { value: false }));
    assert_eq!(parse_lean_val_spec("CHAR:955"), Ok(MirValue::Char { scalar: 955 }));
    assert_eq!(
        parse_lean_val_spec("ORDERING:greater"),
        Ok(MirValue::Ordering { value: OrderingKind::Greater })
    );
    assert_eq!(
        parse_lean_val_spec("INT:i8:s:255"),
        Ok(MirValue::Int { int_kind: IntKind::I8, bits: 255 })
    );
    assert_eq!(
        parse_lean_val_spec("OVF:i16:u:9:false"),
        Ok(MirValue::OverflowPair { int_kind: IntKind::U16, bits: 9, overflow: false })
    );
    for bad in
        ["BOOL:maybe", "CHAR:55296", "INT:i8:x:1", "INT:i8:u:256", "OVF:i16:u:9:nope", "TAG:1"]
    {
        assert!(parse_lean_val_spec(bad).is_err(), "{bad:?}");
    }
}
