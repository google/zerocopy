// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Stage-2 shrinker convergence integration test.

use anneal_differential_tests::{
    fuzz::{FuzzOptions, FuzzSession, report_has_any_tool_error},
    r#gen::{
        GenArithOp, GenCategory, GenCmpOp, GenEnumKind, GenExpr, GenLocal, GenParam, GenProgram,
        GenStmt, GenSysrootNumOp, GenType,
    },
    shrink::{ShrinkConfig, ShrinkOutcome, shrink_program},
    verdict::{
        IntKind, MirValue, ObservedOutcome, OracleAgreementClass, RustcCheckStatus,
        evaluate_fuzz_case,
    },
};

use super::isolated_capture_bin;

pub(super) fn stage2_shrinker_live_broken_oracle_reaches_1_minimal() {
    let (_cap_dir, capture_bin) = isolated_capture_bin();
    let poisoned_cache = tempfile::tempdir().expect("create poisoned fuzz cache fixture");
    let forged_miri = poisoned_cache.path().join("miri-sysroot-deadbeef-0000000000000000");
    std::fs::create_dir_all(forged_miri.join("lib/rustlib")).unwrap();
    std::fs::write(forged_miri.join(".anneal-miri-ready"), "{}").unwrap();
    let session = FuzzSession::prepare(&FuzzOptions {
        capture_bin: Some(capture_bin),
        cache_root: Some(poisoned_cache.path().to_path_buf()),
        run_rustc: false,
        ..FuzzOptions::default()
    })
    .expect("prepare live FuzzSession for shrinker self-test");
    assert_eq!(
        std::fs::read_dir(poisoned_cache.path()).unwrap().count(),
        1,
        "FuzzSession must never populate or rely on writable --cache-root"
    );

    // Verify `exercised_move_reinit` tracks only the concrete executed path:
    // an untaken `if cond` branch containing `MoveReinit` must report `false`,
    // whereas the identical program with `cond = true` must report `true`.
    let make_branch_move_probe = |id: &str, take_branch: bool| GenProgram {
        case_id: id.to_owned(),
        fn_name: id.to_owned(),
        master_seed: 99,
        case_index: usize::from(take_branch),
        category: GenCategory::SafeAdmitted,
        is_unsafe: false,
        params: vec![GenParam { ty: GenType::Bool, value: MirValue::Bool { value: take_branch } }],
        locals: vec![GenLocal {
            ty: GenType::Enum(GenEnumKind::SignedTag),
            init: GenExpr::Lit(GenEnumKind::SignedTag.mir_value(0)),
        }],
        body: vec![GenStmt::IfElse {
            cond: GenExpr::Param(0),
            then_body: vec![GenStmt::MoveReinit {
                local: 0,
                expr: GenExpr::Lit(GenEnumKind::SignedTag.mir_value(2)),
            }],
            else_body: vec![],
        }],
        ret_ty: GenType::Int(IntKind::I16),
        ret_expr: GenExpr::Cast {
            expr: Box::new(GenExpr::Local(0)),
            src_ty: GenType::Enum(GenEnumKind::SignedTag),
            dst_ty: GenType::Int(IntKind::I16),
        },
        fuel: 200,
    };
    let mr_batch = session
        .evaluate_batch(
            &[
                make_branch_move_probe("dead_arm_mr", false),
                make_branch_move_probe("taken_arm_mr", true),
            ],
            0,
        )
        .expect("evaluate untaken vs taken MoveReinit probes");
    assert_eq!(mr_batch.len(), 2);
    assert_eq!(mr_batch[0].evaluation.agreement, OracleAgreementClass::BiFaultEquivAgreement);
    assert!(
        !mr_batch[0].exercised_move_reinit && mr_batch[0].move_reinit_evidence.is_none(),
        "untaken MoveReinit arm must not count as exercised or carry evidence"
    );
    assert_eq!(mr_batch[1].evaluation.agreement, OracleAgreementClass::BiFaultEquivAgreement);
    assert!(mr_batch[1].exercised_move_reinit, "taken MoveReinit arm must count as exercised");
    assert!(
        mr_batch[1].move_reinit_evidence.is_some(),
        "taken MoveReinit arm must serialize verifiable captured-MIR witness evidence"
    );

    // Compact 2-statement seeded failing program (decoy loop + conditional
    // branch around `unchecked_sub(v0, p1)`) with `p0 = 0u32` already minimal
    // so live shrinking converges to 1-minimal in ~8 evaluations (< 25s) with
    // generous CI headroom.
    let initial = GenProgram {
        case_id: "live_shrink_probe".to_owned(),
        fn_name: "live_shrink_probe".to_owned(),
        master_seed: 99,
        case_index: 0,
        category: GenCategory::TargetedUbProbe,
        is_unsafe: true,
        params: vec![
            GenParam {
                ty: GenType::Int(IntKind::U32),
                value: MirValue::Int { int_kind: IntKind::U32, bits: 0 },
            },
            GenParam {
                ty: GenType::Int(IntKind::U32),
                value: MirValue::Int { int_kind: IntKind::U32, bits: 17 },
            },
        ],
        locals: vec![GenLocal { ty: GenType::Int(IntKind::U32), init: GenExpr::Param(0) }],
        body: vec![
            GenStmt::WhileLoop {
                bound: 2,
                body: vec![GenStmt::Assign {
                    local: 0,
                    expr: GenExpr::BinArith {
                        op: GenArithOp::BitXor,
                        ty: IntKind::U32,
                        lhs: Box::new(GenExpr::Local(0)),
                        rhs: Box::new(GenExpr::Lit(MirValue::Int {
                            int_kind: IntKind::U32,
                            bits: 0,
                        })),
                    },
                }],
                break_cond: None,
                continue_cond: None,
            },
            GenStmt::IfElse {
                cond: GenExpr::Cmp {
                    op: GenCmpOp::Eq,
                    lhs: Box::new(GenExpr::Local(0)),
                    rhs: Box::new(GenExpr::Lit(MirValue::Int { int_kind: IntKind::U32, bits: 0 })),
                },
                then_body: vec![GenStmt::Assign {
                    local: 0,
                    expr: GenExpr::SysrootNum {
                        op: GenSysrootNumOp::UncheckedSub,
                        ty: IntKind::U32,
                        lhs: Box::new(GenExpr::Local(0)),
                        rhs: Box::new(GenExpr::Param(1)),
                        guarded: false,
                    },
                }],
                else_body: vec![],
            },
        ],
        ret_ty: GenType::Int(IntKind::U32),
        ret_expr: GenExpr::Local(0),
        fuel: 200,
    };

    // Deliberately broken Lean oracle verdict: whenever real Miri + real Lean
    // both detect UB, corrupt Lean's outcome to `Returned(0)` so
    // `evaluate_fuzz_case` classifies it as `UnsoundAcceptCritical`.
    let (minimized, trace) =
        shrink_program(&initial, &ShrinkConfig { max_steps: 64, max_duration_secs: 600 }, |cand| {
            let Ok(live) = session.evaluate_single_program(cand) else {
                return ShrinkOutcome::Inconclusive;
            };
            if report_has_any_tool_error(&live) {
                return ShrinkOutcome::Inconclusive;
            }
            let broken_lean = if matches!(live.lean, ObservedOutcome::UndefinedBehavior { .. }) {
                ObservedOutcome::Returned {
                    value: MirValue::Int { int_kind: IntKind::U32, bits: 0 },
                }
            } else {
                live.lean.clone()
            };
            let eval = evaluate_fuzz_case(
                &live.miri,
                &broken_lean,
                None,
                None,
                live.capture_rejected.as_deref(),
            );
            assert_eq!(eval.rustc_status, RustcCheckStatus::NotRun);
            if eval.agreement == OracleAgreementClass::UnsoundAcceptCritical {
                ShrinkOutcome::Preserved
            } else {
                ShrinkOutcome::NotPreserved
            }
        });

    assert!(trace.converged_1_minimal, "live shrinker did not converge: {trace:#?}");
    assert!(
        trace.shrunk_nodes < trace.original_nodes,
        "expected strict shrinking: {} -> {}",
        trace.original_nodes,
        trace.shrunk_nodes
    );
    assert!(minimized.body.len() <= 1, "expected <=1 body stmt, got {:?}", minimized.body);
    assert!(trace.minimized_source.contains("unchecked_sub"));
    assert!(!trace.minimized_source.contains("while"));
    assert!(!trace.minimized_source.contains("if "));
    // Confirm the minimized program still triggers live Miri+Lean UB agreement.
    let verified =
        session.evaluate_single_program(&minimized).expect("re-evaluate minimized reproducer live");
    assert_eq!(verified.evaluation.agreement, OracleAgreementClass::BiFaultEquivAgreement);
    assert!(matches!(verified.miri, ObservedOutcome::UndefinedBehavior { .. }));
    assert!(matches!(verified.lean, ObservedOutcome::UndefinedBehavior { .. }));
}
