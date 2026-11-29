// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests verifying compile-diagnostic subset bisection isolates bad programs.

use super::*;

pub(super) fn miri_compile_diagnostic_bisects_subset_harnesses_to_isolate_bad_program() {
    use std::os::unix::fs::PermissionsExt;

    use crate::{
        r#gen::{GenCategory, GenExpr, GenType},
        verdict::IntKind,
    };

    let dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(dir.path()).unwrap();
    let fake_sys = base.join("sysroot");
    fs::create_dir_all(fake_sys.join("bin")).unwrap();
    fs::create_dir_all(fake_sys.join("lib")).unwrap();
    let fake_rustc = fake_sys.join("bin/rustc");
    let fake_miri = fake_sys.join("bin/miri");
    let miri_target = base.join("miri-target");
    fs::create_dir_all(miri_target.join("lib/rustlib")).unwrap();

    // Fake `rustc` fails with ordinary `error[E0308]` iff the compiled
    // `corpus.rs` crate includes `fn fuzz_fn_5(`, triggering subset
    // bisection across clean neighbors.
    fs::write(
        &fake_rustc,
        "#!/bin/sh\nset -eu\n\
         out=\"\"\n\
         src=\"\"\n\
         while [ \"$#\" -gt 0 ]; do\n\
           case \"$1\" in\n\
             -o) out=\"$2\"; shift 2 ;;\n\
             *.rs) src=\"$1\"; shift ;;\n\
             *) shift ;;\n\
           esac\n\
         done\n\
         if [ -n \"$src\" ] && grep -q 'fn fuzz_fn_5(' \"$src\"; then\n\
           echo 'error[E0308]: mismatched types in fuzz_fn_5' >&2\n\
           exit 1\n\
         fi\n\
         if [ -n \"$out\" ]; then\n\
           : > \"$out\"\n\
         fi\n",
    )
    .unwrap();
    fs::set_permissions(&fake_rustc, fs::Permissions::from_mode(0o755)).unwrap();

    // Fake Miri driver evaluates clean `__BATCH__` or single-selector calls
    // on isolated `h/harness.rs`.
    fs::write(
        &fake_miri,
        "#!/bin/sh\nset -eu\n\
         harness=\"\"\n\
         while [ \"$#\" -gt 0 ]; do\n\
           case \"$1\" in\n\
             --target|--sysroot|-C|--edition|--crate-name|--extern|-L) shift ;;\n\
             --edition=*|-Zmiri-*) ;;\n\
             --) shift; break ;;\n\
             *.rs) harness=\"$1\" ;;\n\
           esac\n\
           shift\n\
         done\n\
         tok=$(sed -n 's/.*ANNEAL_MIRI_RUN:\\([0-9a-f]\\{32\\}\\):.*/\\1/p' \"$harness\" | head -n 1 || true)\n\
         run_pfx='ANNEAL_MIRI_RUN:'\n\
         case_pfx='ANNEAL_MIRI_CASE:'\n\
         ret_pfx='ANNEAL_MIRI_RET='\n\
         if [ -n \"$tok\" ]; then\n\
           run_pfx=\"ANNEAL_MIRI_RUN:${tok}:\"\n\
           case_pfx=\"ANNEAL_MIRI_CASE:${tok}:\"\n\
           ret_pfx=\"ANNEAL_MIRI_RET:${tok}=\"\n\
         fi\n\
         if [ \"${1:-}\" = \"__BATCH__\" ]; then\n\
           shift\n\
           for cid in \"$@\"; do\n\
             idx=\"${cid#case_}\"\n\
             printf '%s%s:fuzz_fn_%s\\n' \"$run_pfx\" \"$cid\" \"$idx\"\n\
             printf '%s%s:INT:u32:7\\n' \"$case_pfx\" \"$cid\"\n\
           done\n\
         else\n\
           cid=\"${1:-}\"\n\
           idx=\"${cid#case_}\"\n\
           printf '%s%s:fuzz_fn_%s\\n' \"$run_pfx\" \"$cid\" \"$idx\"\n\
           printf '%s%s:INT:u32:7\\n' \"$case_pfx\" \"$cid\"\n\
           printf '%sINT:u32:7\\n' \"$ret_pfx\"\n\
         fi\n",
    )
    .unwrap();
    fs::set_permissions(&fake_miri, fs::Permissions::from_mode(0o755)).unwrap();

    let session = MiriSession {
        miri_bin: fake_miri,
        rust_sysroot: fake_sys,
        miri_sysroot: miri_target,
        ld_library_path: String::new(),
        validated_tmpdir: None,
        _sysroot_staging: None,
        _miri_sysroot_staging: None,
    };

    // Include both clean-batch (`case_0..4`, bad `case_5`, `case_6`) AND an
    // isolated case (`case_7`, `TargetedUbProbe`) to prove neither clean
    // neighbors nor isolated probes get poisoned by `case_5`.
    let programs: Vec<GenProgram> = (0..8)
        .map(|i| GenProgram {
            case_id: format!("case_{i}"),
            fn_name: format!("fuzz_fn_{i}"),
            master_seed: 2,
            case_index: i,
            category: if i == 7 { GenCategory::TargetedUbProbe } else { GenCategory::SafeAdmitted },
            is_unsafe: false,
            params: vec![],
            locals: vec![],
            body: vec![],
            ret_ty: GenType::Int(IntKind::U32),
            ret_expr: GenExpr::Lit(MirValue::Int { int_kind: IntKind::U32, bits: 7 }),
            fuel: 200,
        })
        .collect();
    let prog_refs: Vec<&GenProgram> = programs.iter().collect();
    let cases: Vec<FuzzExecCase> = programs
        .iter()
        .map(|p| FuzzExecCase {
            case_id: p.case_id.clone(),
            fn_name: p.fn_name.clone(),
            args: vec![],
            ret_shape: p.ret_shape(),
            fuel: p.fuel,
            expected_clean_batch: p.category.counts_toward_admission(),
        })
        .collect();
    let full_src = render_batch_crate(&prog_refs);
    let out = session
        .run_fuzz_crate_with_evidence_until(&full_src, &prog_refs, &cases, None)
        .expect("Miri compile-diagnostic subset bisection");

    assert_eq!(out.len(), 8);
    for i in 0..8 {
        let cid = format!("case_{i}");
        if i == 5 {
            assert!(
                matches!(&out[&cid].0, ObservedOutcome::ToolError { detail } if detail.contains("error[E0308]")),
                "expected isolated ToolError for case_5, got {:?}",
                out[&cid]
            );
        } else {
            assert_eq!(
                out[&cid].0,
                ObservedOutcome::Returned {
                    value: MirValue::Int { int_kind: IntKind::U32, bits: 7 }
                },
                "valid neighbor case_{i} must not be poisoned"
            );
        }
    }

    // Stalled single-case `invoke_single_miri_until` error must return
    // immediately without invoking Miri a second time.
    let count_file = base.join("timeout_count.txt");
    let stall_miri = base.join("stall-miri");
    fs::write(&stall_miri, format!("#!/bin/sh\necho x >> '{}'\nsleep 2\n", count_file.display()))
        .unwrap();
    fs::set_permissions(&stall_miri, fs::Permissions::from_mode(0o755)).unwrap();
    let harness = base.join("single_stall.rs");
    fs::write(&harness, "fn main() {}\n").unwrap();
    let stall_path_env = OsString::from("/bin");
    let (err_out, err_ev) = run_single_miri_fuzz_with_fallback(
        &stall_miri,
        None,
        &session.miri_sysroot,
        MiriChildEnv { ld_path: "", path_env: &stall_path_env, tmpdir: None },
        &harness,
        None,
        ("case_stall", "fuzz_stall"),
        None,
        None,
        Some(Instant::now() + Duration::from_millis(80)),
    );
    assert!(matches!(err_out, ObservedOutcome::ToolError { .. }), "{err_out:?}");
    assert!(err_ev.is_none());
    assert_eq!(fs::read_to_string(&count_file).unwrap().lines().count(), 1);
}
