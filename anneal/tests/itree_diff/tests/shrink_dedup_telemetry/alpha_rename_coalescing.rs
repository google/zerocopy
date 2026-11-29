// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure in-memory alpha-rename and skeleton-hash coalescing tests.

use super::*;

pub(super) fn canonical_alpha_rename_and_skeleton_hash_coalescing() {
    let base = ShrinkableCase {
        name: "one".to_string(),
        scalar_width: anneal_itree_diff::outcome::IntKind::U32,
        inputs: vec![ShrinkInput {
            local_id: 9,
            width: anneal_itree_diff::outcome::IntKind::U32,
            value: 42,
            align_hint: None,
        }],
        struct_fields: vec![],
        slice_len: None,
        slice_align: 1,
        helpers: vec![ShrinkHelper {
            helper_id: 99,
            multiplier: 3,
            addend: 1,
            op: ShrinkHelperOp::AffineMulAdd,
        }],
        steps: vec![
            ShrinkStep::Alloc { handle: HandleId(77), size: 32, align: 8, local_id: 50 },
            ShrinkStep::HelperCall {
                dst_local: 50,
                helper_id: 99,
                block_id: 12,
                bias: 17,
                rhs_local: None,
            },
        ],
        env_schedule: EnvSchedule::default(),
        return_local: 9,
    };
    let mut scrambled = base.clone();
    scrambled.name = "two".to_string();
    scrambled.inputs[0].local_id = 100;
    scrambled.inputs[0].value = 9999;
    scrambled.return_local = 100;
    scrambled.helpers[0] =
        ShrinkHelper { helper_id: 3, multiplier: 11, addend: 7, op: ShrinkHelperOp::AffineMulAdd };
    scrambled.steps = vec![
        ShrinkStep::Alloc { handle: HandleId(5), size: 128, align: 8, local_id: 200 },
        ShrinkStep::HelperCall {
            dst_local: 200,
            helper_id: 3,
            block_id: 88,
            bias: 555,
            rhs_local: None,
        },
    ];
    assert_eq!(
        canonical_shrinkable_case_skeleton_hash(&base),
        canonical_shrinkable_case_skeleton_hash(&scrambled),
        "alpha-renamed, constant-erased skeleton hashes must coalesce"
    );

    let mut p1 = generate_fuzz_batch(111, 2)[0].clone();
    let mut p2 = generate_fuzz_batch(999, 5)[3].clone();
    p1.input_x = 16;
    p1.input_y = 4;
    p1.steps = vec![FuzzStep::ArithImm { op: FuzzArithOp::Add, imm: 5 }];
    p2.input_x = 4096;
    p2.input_y = 777;
    p2.steps = vec![FuzzStep::ArithImm { op: FuzzArithOp::Add, imm: 999 }];
    assert_eq!(
        canonical_fuzz_program_skeleton_hash(&p1, None),
        canonical_fuzz_program_skeleton_hash(&p2, None),
    );

    // Ensure `EnvAction::ReturnBytes` schedules hash non-trivially (never
    // collapsing to `serde_json` error `""` under `#[serde(tag = "action")]`).
    let mut sched_4a = EnvSchedule::default();
    sched_4a.push_callee("ext", EnvAction::ReturnBytes(vec![1, 2, 3, 4]));
    let mut sched_4b = EnvSchedule::default();
    sched_4b.push_callee("ext", EnvAction::ReturnBytes(vec![9, 8, 7, 6]));
    let mut sched_8 = EnvSchedule::default();
    sched_8.push_callee("ext", EnvAction::ReturnBytes(vec![0; 8]));
    assert_eq!(
        canonical_fuzz_program_skeleton_hash(&p1, Some(&sched_4a)),
        canonical_fuzz_program_skeleton_hash(&p2, Some(&sched_4b)),
        "constant-erased ReturnBytes of matching length must coalesce"
    );
    assert_ne!(
        canonical_fuzz_program_skeleton_hash(&p1, Some(&sched_4a)),
        canonical_fuzz_program_skeleton_hash(&p1, Some(&sched_8)),
        "distinct ReturnBytes arities must remain distinct"
    );
}
