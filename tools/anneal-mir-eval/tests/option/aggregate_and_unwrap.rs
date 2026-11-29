// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Aggregate Option, `Option::unwrap`, and unmodeled Option shape tests.

use super::*;

pub(super) fn aggregate_option_builds_none_and_some() {
    let build = |variant_idx: u64, payload: Option<Operand>, dst: Ty| {
        v2_program(
            1,
            vec![dst, U8_TY],
            vec![ret_block(vec![assign(
                0,
                Rvalue::AggregateOption {
                    variant_idx,
                    inner_ty: U8_TY,
                    payload: payload.map(Box::new),
                },
            )])],
        )
    };
    assert_eq!(returned(run(&build(0, None, opt(U8_TY)), &[Val::u8(5)])), NONE);
    assert_eq!(
        returned(run(&build(1, Some(copy(1)), opt(U8_TY)), &[Val::u8(5)])),
        some(Val::u8(5))
    );
    for prog in [
        build(1, None, opt(U8_TY)),
        build(0, Some(copy(1)), opt(U8_TY)),
        build(2, Some(copy(1)), opt(U8_TY)),
        build(0, None, opt(I8_TY)),
    ] {
        assert_eq!(fault_kind(run(&prog, &[Val::u8(5)])), FaultKind::Unsupported);
    }
}

pub(super) fn option_unwrap_returns_payload_and_fails_closed_on_none() {
    let prog = v2_program(
        1,
        vec![U8_TY, opt(U8_TY)],
        vec![
            Block {
                statements: Vec::new(),
                terminator: Terminator::CoreCall {
                    op: CoreCallOp::OptionUnwrap { inner: U8_TY },
                    args: vec![copy(1)],
                    dst: Place { local: 0, projection: Vec::new() },
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
                cleanup: false,
            },
            ret_block(Vec::new()),
        ],
    );
    assert_eq!(returned(run(&prog, &[some(Val::u8(3))])), Val::u8(3));
    // `corePanicTrap` is `.unsupported`.
    assert_eq!(fault_kind(run(&prog, &[NONE])), FaultKind::Unsupported);
}

pub(super) fn unmodeled_option_shapes_fail_closed() {
    let nested = v2_program(
        0,
        vec![opt(opt(U8_TY))],
        vec![ret_block(vec![assign(
            0,
            Rvalue::AggregateOption { variant_idx: 0, inner_ty: opt(U8_TY), payload: None },
        )])],
    );
    assert_eq!(fault_kind(run(&nested, &[])), FaultKind::Unsupported);

    let opt_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(opt(U8_TY)) };
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    // `&Option<u8>` is rejected at body-entry validation (`steps_executed` 0)
    // because `Option<T>` has no memory layout in this evaluator.
    let bad_local_prog = v2_program(1, vec![Ty::Bool, opt_ref], vec![ret_block(Vec::new())]);
    let mut mem = caller_mem_with_bytes(2);
    mem.allocations[0].bytes[0] = AllocByte::Init { byte: 1, prov: None };
    mem.allocations[0].bytes[1] = AllocByte::Init { byte: 7, prov: None };
    let ptr = Val::Ptr(PtrVal { alloc_id: Some(2), offset_bytes: 0, width: IntWidth::Isize });
    let entry_trace = eval_body_with_caller_mem(&bad_local_prog, 0, &[ptr], mem, 256, &cfg);
    assert_eq!(entry_trace.steps_executed, 0);
    assert_eq!(fault_kind(entry_trace.outcome), FaultKind::Unsupported);

    // With supported immediate `Option<u8>` locals, `OptionIsSome`,
    // `OptionIsNone`, and `OptionTake` reach `exec_core_call_op` and fail
    // closed at the terminator step.
    for (op, dst_ty) in [
        (CoreCallOp::OptionIsSome { inner: U8_TY }, Ty::Bool),
        (CoreCallOp::OptionIsNone { inner: U8_TY }, Ty::Bool),
        (CoreCallOp::OptionTake { inner: U8_TY }, opt(U8_TY)),
    ] {
        let prog = v2_program(
            1,
            vec![dst_ty, opt(U8_TY)],
            vec![
                Block {
                    statements: Vec::new(),
                    terminator: Terminator::CoreCall {
                        op: op.clone(),
                        args: vec![copy(1)],
                        dst: Place { local: 0, projection: Vec::new() },
                        target: Some(1),
                        unwind: UnwindAction::Continue,
                    },
                    cleanup: false,
                },
                ret_block(Vec::new()),
            ],
        );
        let trace = eval_body_with_config(&prog, 0, &[some(Val::u8(7))], 256, &cfg);
        assert_eq!(trace.steps_executed, 1, "{op:?}");
        assert_eq!(fault_kind(trace.outcome), FaultKind::Unsupported, "{op:?}");
    }
}
