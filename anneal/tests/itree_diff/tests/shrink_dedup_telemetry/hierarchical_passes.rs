// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! 6-pass hierarchical `ShrinkableCase` reduction and bug-predicate tests.

use super::*;

pub(super) fn six_hierarchical_passes_handle_def_use_stride_diff_proxy_and_alpha_rename() {
    // 1. Stride + coupled-pair difference proxy tests (`Plausible`).
    let stride_cands = smaller_u32_stride_candidates(48, Some(12));
    assert!(stride_cands.contains(&24) && stride_cands.contains(&36) && stride_cands.contains(&12));
    assert_eq!(
        shrink_u32_stride_non_monotonic(48, Some(12), |v| v >= 24 && v.is_multiple_of(12)),
        24
    );
    let cp =
        |a, b, f: fn(u32, u32) -> bool| shrink_coupled_pair_with_difference_proxy(a, b, None, f);
    assert_eq!(cp(100, 110, |off, len| len == off + 10 && off >= 10), (10, 20));
    assert_eq!(cp(20, 10, |a, b| a > b && b >= 10), (11, 10));
    assert_eq!(
        cp(64, 64, |a, b| a == b && a >= 8),
        (8, 8),
        "equal-coordinate invariants (delta == 0) must shrink jointly via Phase A"
    );

    // 2. ScheduleDdmin test.
    let mut sched = EnvSchedule::default();
    sched.global.push_back(EnvAction::Unwind { message: "unused global unwind".to_string() });
    sched.push_callee(
        "unused_callee",
        EnvAction::Abort { reason: "unused abort long message".to_string() },
    );
    let t = "target_fn";
    sched.push_callee(t, EnvAction::ReturnBytes(vec![0x77, 0xFF, 0x05, 0x22]));
    sched.push_callee(t, EnvAction::Unwind { message: "very long unwind error diagnostic".into() });
    let min_sched = shrink_env_schedule(&sched, |s| {
        s.per_callee.get(t).is_some_and(|q| {
            q.iter().any(|a| matches!(a, EnvAction::ReturnBytes(b) if b.len() == 4 && b[2] >= 1))
                && q.iter().any(|a| matches!(a, EnvAction::Unwind { .. }))
        })
    });
    assert!(min_sched.global.is_empty() && !min_sched.per_callee.contains_key("unused_callee"));
    let target_q = &min_sched.per_callee[t];
    assert_eq!(target_q.len(), 2);
    assert_eq!(target_q[0], EnvAction::ReturnBytes(vec![0, 0, 1, 0]));
    assert_eq!(target_q[1], EnvAction::Unwind { message: "u".to_string() });

    // 3. Full 6-pass ShrinkableCase reduction with PropEr handle def-use
    // filter.
    use ShrinkStep as S;
    let (h0, h1, h2, h3) = (HandleId(10), HandleId(20), HandleId(30), HandleId(40));
    let inp = |l, v, a| ShrinkInput { local_id: l, width: IntKind::U128, value: v, align_hint: a };
    let hlp = |id, m, a| ShrinkHelper {
        helper_id: id,
        multiplier: m,
        addend: a,
        op: ShrinkHelperOp::AffineMulAdd,
    };
    let case = ShrinkableCase {
        name: "complex_bug".to_string(),
        scalar_width: IntKind::U128,
        inputs: vec![inp(9, 200, Some(8)), inp(14, 99, None)],
        struct_fields: vec![IntKind::U64, IntKind::U128, IntKind::U32],
        slice_len: Some(64),
        slice_align: 8,
        helpers: vec![hlp(7, 3, 1), hlp(8, 5, 2)],
        steps: vec![
            S::IfFalseDecoy {
                block_id: 40,
                body: vec![S::ArithImm { dst_local: 9, op: FuzzArithOp::Xor, imm: 12345 }],
            },
            S::DropGuardWrapper {
                local_id: 50,
                body: vec![S::Alloc { handle: h0, size: 64, align: 8, local_id: 19 }],
            },
            S::Borrow { dst: h1, src: h0, mutable: true, local_id: 21 },
            S::BranchMix {
                block_id: 60,
                cond_local: 9,
                taken_then: true,
                dynamic_even_cond: false,
                then_steps: vec![S::HelperCall {
                    dst_local: 9,
                    helper_id: 7,
                    block_id: 61,
                    bias: 12,
                    rhs_local: None,
                }],
                else_steps: vec![S::ArithImm { dst_local: 9, op: FuzzArithOp::Add, imm: 42 }],
            },
            S::BoundedLoop {
                block_id: 70,
                iters: 4,
                induction: None,
                body: vec![S::PairOffsetLen { offset: 104, len: 112, align: 8, local_id: 25 }],
            },
            S::SplitAt { left: h2, right: h3, src: h1, mid: 24, len: 64, align: 8 },
            S::UseHandle { handle: h3, offset: 8, len: 16, align: 8, local_id: 31 },
        ],
        env_schedule: sched,
        return_local: 9,
    };

    assert!(all_handles_defined_and_typed(&case.steps, &case.helpers));
    let broken_steps: Vec<ShrinkStep> = case
        .steps
        .iter()
        .filter(|s| !matches!(s, ShrinkStep::DropGuardWrapper { .. }))
        .cloned()
        .collect();
    assert!(!all_handles_defined_and_typed(&broken_steps, &case.helpers));

    let res = shrink_case_two_tier_with_budget(
        &case,
        ShrinkBudget { max_evals: 512, max_duration: Duration::from_secs(30) },
        FastLegStrategy::MiriUbFirst,
        has_split_and_pair_bug,
        has_split_and_pair_bug,
    );
    assert!(res.succeeded && res.is_one_minimal && res.converged_1_minimal);
    let st = &res.pass_stats;
    assert!(st.def_use_filter_skips > 0 && st.schedule_ddmin_reductions > 0, "stats={st:?}");
    assert!(st.call_cfg_collapse_reductions > 0 && st.type_layout_narrow_reductions > 0);
    assert!(st.stride_diff_proxy_reductions > 0 && st.alpha_rename_applied > 0);

    let m = &res.minimized;
    assert_eq!((m.scalar_width, m.struct_fields.len(), m.slice_len), (IntKind::U8, 1, Some(8)));
    assert!(m.helpers.is_empty(), "unused helpers must be pruned");
    assert!(!m.steps.iter().any(|s| matches!(
        s,
        S::IfFalseDecoy { .. }
            | S::DropGuardWrapper { .. }
            | S::BranchMix { .. }
            | S::BoundedLoop { .. }
            | S::HelperCall { .. }
    )));
    // Extra noncausal input (local_id 14) is pruned, leaving alpha-renamed
    // local ID 0.
    assert_eq!(m.inputs.len(), 1);
    assert_eq!(m.inputs[0].local_id, 0);
    assert!(m.steps.iter().any(|s| matches!(s, S::SplitAt { mid: 8, len: 9, align: 1, .. })));
    assert!(
        m.steps.iter().any(|s| matches!(s, S::PairOffsetLen { offset: 8, len: 16, align: 1, .. }))
    );

    // Verify standalone `ShrinkableCase` Rust repro compiles cleanly.
    let skel = canonical_shrinkable_case_skeleton_hash(m);
    let rs_src = render_standalone_shrinkable_repro_rs(m, &skel);
    let anneal_root = workspace_anneal_root().expect("locate anneal root");
    let tmp = tempfile::tempdir().expect("tempdir");
    let mut cfg =
        DifferentialConfig::for_workspace_with_cache(anneal_root, Some(tmp.path().join("cache")));
    cfg.enable_miri = false;
    cfg.require_miri = false;
    cfg.enable_lean = false;
    let engine = DifferentialEngine::prepare(cfg).expect("prepare engine");
    let rs_path = tmp.path().join(format!("repro_{skel}.rs"));
    let bin_path = tmp.path().join("repro_shrinkable_bin");
    fs::write(&rs_path, &rs_src).expect("write shrinkable repro");
    let out = Command::new(&engine.rustc.rustc_bin)
        .args(["--edition", "2021"])
        .arg(&rs_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("spawn rustc");
    assert!(
        out.status.success(),
        "compile failed:\n{}\n{rs_src}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn any_step_recursive(steps: &[ShrinkStep], pred: &dyn Fn(&ShrinkStep) -> bool) -> bool {
    steps.iter().any(|s| {
        if pred(s) {
            return true;
        }
        match s {
            ShrinkStep::BranchMix { then_steps, else_steps, .. } => {
                any_step_recursive(then_steps, pred) || any_step_recursive(else_steps, pred)
            }
            ShrinkStep::BoundedLoop { body, .. }
            | ShrinkStep::IfFalseDecoy { body, .. }
            | ShrinkStep::DropGuardWrapper { body, .. } => any_step_recursive(body, pred),
            _ => false,
        }
    })
}

fn has_split_and_pair_bug(c: &ShrinkableCase) -> bool {
    let has_sched = c
        .env_schedule
        .per_callee
        .get("target_fn")
        .is_some_and(|q| q.iter().any(|a| matches!(a, EnvAction::Unwind { .. })));
    let has_split = any_step_recursive(&c.steps, &|s| {
        matches!(
            s,
            ShrinkStep::SplitAt { mid, len, align, .. }
                if *mid >= 8 && *len > *mid && mid.is_multiple_of(*align) && len.is_multiple_of(*align)
        )
    });
    let has_pair = any_step_recursive(&c.steps, &|s| {
        matches!(
            s,
            ShrinkStep::PairOffsetLen { offset, len, align, .. }
                if *offset >= 8 && *len >= offset + 8 && offset.is_multiple_of(*align) && len.is_multiple_of(*align)
        )
    });
    let slice_ok = c.slice_len.is_some_and(|l| l >= 8 && l.is_multiple_of(8));
    let struct_ok = !c.struct_fields.is_empty();
    let inputs_ok = !c.inputs.is_empty();
    has_sched && has_split && has_pair && slice_ok && struct_ok && inputs_ok
}

pub(super) fn hierarchical_passes_recursive_search_and_bug_predicate_edge_cases() {
    use ShrinkStep as S;
    fn mk_sp(mid: u32, len: u32, align: u32) -> ShrinkStep {
        ShrinkStep::SplitAt {
            left: HandleId(1),
            right: HandleId(2),
            src: HandleId(0),
            mid,
            len,
            align,
        }
    }
    let sp = mk_sp(8, 10, 2);
    let pr = S::PairOffsetLen { offset: 8, len: 16, align: 2, local_id: 1 };
    let is_sp = |s: &ShrinkStep| matches!(s, S::SplitAt { .. });
    let bm = |then_steps, else_steps| S::BranchMix {
        block_id: 1,
        cond_local: 0,
        taken_then: true,
        dynamic_even_cond: false,
        then_steps,
        else_steps,
    };
    assert!(any_step_recursive(&[bm(vec![sp.clone()], vec![])], &is_sp));
    assert!(any_step_recursive(&[bm(vec![], vec![sp.clone()])], &is_sp));
    let dec = S::IfFalseDecoy { block_id: 1, body: vec![sp.clone()] };
    let drp = S::DropGuardWrapper { local_id: 1, body: vec![sp.clone()] };
    assert!(any_step_recursive(&[dec], &is_sp) && any_step_recursive(&[drp], &is_sp));
    assert!(!any_step_recursive(std::slice::from_ref(&pr), &is_sp));
    let mut sched = EnvSchedule::default();
    sched.push_callee("target_fn", EnvAction::Unwind { message: "u".into() });
    let base = ShrinkableCase {
        name: "b".into(),
        scalar_width: IntKind::U8,
        slice_len: Some(8),
        slice_align: 1,
        inputs: vec![ShrinkInput { local_id: 0, width: IntKind::U8, value: 1, align_hint: None }],
        struct_fields: vec![IntKind::U8],
        helpers: vec![],
        steps: vec![sp, pr],
        env_schedule: sched,
        return_local: 0,
    };
    assert!(has_split_and_pair_bug(&base));
    for f in [
        (|c: &mut ShrinkableCase| c.slice_len = Some(12)) as fn(&mut ShrinkableCase),
        |c| c.struct_fields.clear(),
        |c| c.inputs.clear(),
        |c| c.steps[0] = mk_sp(8, 9, 2),
        |c| c.steps[1] = S::PairOffsetLen { offset: 9, len: 18, align: 2, local_id: 1 },
    ] {
        let mut c = base.clone();
        f(&mut c);
        assert!(!has_split_and_pair_bug(&c));
    }
}
