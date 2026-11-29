// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Option reference/pointer walkers and caller memory boundary tests.

use super::*;

pub(super) fn caller_mem_with_bytes(n: usize) -> CallerMemory {
    CallerMemory {
        allocations: vec![Allocation {
            alloc_id: 2,
            align_log2: 0,
            mutability: Mutability::Shared,
            bytes: vec![AllocByte::Init { byte: 0, prov: None }; n],
            live: true,
        }],
    }
}

pub(super) fn option_reference_and_pointer_walkers_reject_invalid_aliasing_and_escaping_payloads() {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let shared_u8_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(U8_TY) };
    let mut_u8_ref = Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(U8_TY) };
    let const_u8_ptr = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(U8_TY) };
    let shared_str_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Str) };

    // 1. `max_val_ptr_alloc_id`: a dangling `Some(*const u8)` carrying
    //    `alloc_id = 2` must advance `entry_memory_for_args_v2`'s
    //    `next_alloc_id` past `2` so a promoted callee stack local does not
    //    reuse `alloc_id = 2` and turn a dangling dereference into `Returned`.
    let raw_ptr_deref_prog = v2_program(
        1,
        vec![U8_TY, opt(const_u8_ptr.clone()), U8_TY, const_u8_ptr.clone(), const_u8_ptr.clone()],
        vec![
            Block {
                statements: vec![
                    Statement::StorageLive { local: 2 },
                    assign(
                        2,
                        Rvalue::Use {
                            operand: Operand::Constant {
                                ty: U8_TY,
                                lit: ConstLit::Scalar { bits: 77 },
                            },
                            with_retag: false,
                        },
                    ),
                    assign(
                        3,
                        Rvalue::AddressOf {
                            mutability: Mutability::Shared,
                            place: Place { local: 2, projection: Vec::new() },
                        },
                    ),
                ],
                terminator: Terminator::CoreCall {
                    op: CoreCallOp::OptionUnwrap { inner: const_u8_ptr.clone() },
                    args: vec![copy(1)],
                    dst: Place { local: 4, projection: Vec::new() },
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
                cleanup: false,
            },
            ret_block(vec![assign(
                0,
                Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: Place { local: 4, projection: vec![ProjectionElem::Deref] },
                    },
                    with_retag: false,
                },
            )]),
        ],
    );
    let dangling_arg =
        some(Val::Ptr(PtrVal { alloc_id: Some(2), offset_bytes: 0, width: IntWidth::Isize }));
    let dangling_fault = fault_detail(
        eval_body_with_caller_mem(
            &raw_ptr_deref_prog,
            0,
            &[dangling_arg],
            CallerMemory::default(),
            256,
            &cfg,
        )
        .outcome,
    );
    assert_eq!(dangling_fault.kind, FaultKind::Undefined);
    assert_eq!(dangling_fault.ub_class, Some(UbClass::DanglingOrUnknownAllocAccess));

    let max_id_arg = some(Val::Ptr(PtrVal {
        alloc_id: Some(u64::MAX),
        offset_bytes: 0,
        width: IntWidth::Isize,
    }));
    assert_eq!(
        fault_kind(
            eval_body_with_caller_mem(
                &raw_ptr_deref_prog,
                0,
                &[max_id_arg],
                CallerMemory::default(),
                256,
                &cfg,
            )
            .outcome
        ),
        FaultKind::Unsupported
    );

    // 2. `refs_valid_in_mem`: invalid reference inside entry `Some(&u8)` is UB.
    let accept_opt_ref =
        v2_program(1, vec![Ty::Unit, opt(shared_u8_ref.clone())], vec![ret_block(Vec::new())]);
    let null_ref =
        some(Val::Ptr(PtrVal { alloc_id: None, offset_bytes: 0, width: IntWidth::Isize }));
    let invalid_entry = fault_detail(run(&accept_opt_ref, &[null_ref]));
    assert_eq!(invalid_entry.kind, FaultKind::Undefined);
    assert_eq!(invalid_entry.ub_class, Some(UbClass::EntryInvalidRefArg));

    // 3. `collect_ref_access_spans`: two individually valid `Some(&mut u8)`
    //    entry arguments aliasing the same mutable caller byte are UB.
    let accept_two_mut_opts = v2_program(
        2,
        vec![Ty::Unit, opt(mut_u8_ref.clone()), opt(mut_u8_ref)],
        vec![ret_block(Vec::new())],
    );
    let mut_mem = CallerMemory {
        allocations: vec![Allocation {
            alloc_id: 2,
            align_log2: 0,
            mutability: Mutability::Mut,
            bytes: vec![AllocByte::Init { byte: 5, prov: None }],
            live: true,
        }],
    };
    let valid_mut =
        some(Val::Ptr(PtrVal { alloc_id: Some(2), offset_bytes: 0, width: IntWidth::Isize }));
    let overlap_fault = fault_detail(
        eval_body_with_caller_mem(
            &accept_two_mut_opts,
            0,
            &[valid_mut.clone(), valid_mut],
            mut_mem,
            256,
            &cfg,
        )
        .outcome,
    );
    assert_eq!(overlap_fault.kind, FaultKind::Undefined);
    assert_eq!(overlap_fault.ub_class, Some(UbClass::EntryInvalidRefArg));

    // 4. `collect_ptr_or_ref_alloc_ids` (`has_escaping_rodata_ptr`): returning
    //    `Some(&str)` backed by callee `.rodata` fails closed with
    //    `Unsupported` before `refs_stay_in_caller_mem` would classify it as
    //    `Undefined`; `has_escaping_rodata_ptr` also spots `Some(*const u8)`.
    let rodata_prog = v2_program(
        0,
        vec![opt(shared_str_ref.clone()), shared_str_ref.clone()],
        vec![ret_block(vec![
            assign(
                1,
                Rvalue::Use {
                    operand: Operand::Constant {
                        ty: shared_str_ref.clone(),
                        lit: ConstLit::RodataRef {
                            bytes: vec![
                                RodataByte::Init { byte: b'h' },
                                RodataByte::Init { byte: b'i' },
                            ],
                            align_log2: 0,
                            offset_bytes: 0,
                            slice_len: Some(2),
                        },
                    },
                    with_retag: false,
                },
            ),
            assign(
                0,
                Rvalue::AggregateOption {
                    variant_idx: 1,
                    inner_ty: shared_str_ref,
                    payload: Some(Box::new(copy(1))),
                },
            ),
        ])],
    );
    assert_eq!(fault_kind(run(&rodata_prog, &[])), FaultKind::Unsupported);

    let mut rodata_mem = MemoryState::entry_memory();
    let rodata_id =
        rodata_mem.try_allocate_rodata(vec![AllocByte::Init { byte: 1, prov: None }], 0).unwrap();
    let some_rodata_raw = some(Val::Ptr(PtrVal {
        alloc_id: Some(rodata_id),
        offset_bytes: 0,
        width: IntWidth::Isize,
    }));
    assert!(has_escaping_rodata_ptr(
        &CallerMemory::default(),
        &rodata_mem,
        &opt(const_u8_ptr),
        &some_rodata_raw,
    ));

    // 5. `refs_stay_in_caller_mem`: returning `Some(&local)` to a still-live
    //    initialized callee stack local is `Undefined` (`StackRefEscaped`).
    let escaping_stack_prog = v2_program(
        0,
        vec![opt(shared_u8_ref.clone()), U8_TY, shared_u8_ref.clone()],
        vec![ret_block(vec![
            assign(
                1,
                Rvalue::Use {
                    operand: Operand::Constant { ty: U8_TY, lit: ConstLit::Scalar { bits: 7 } },
                    with_retag: false,
                },
            ),
            assign(
                2,
                Rvalue::Ref {
                    mutability: Mutability::Shared,
                    place: Place { local: 1, projection: Vec::new() },
                },
            ),
            assign(
                0,
                Rvalue::AggregateOption {
                    variant_idx: 1,
                    inner_ty: shared_u8_ref,
                    payload: Some(Box::new(copy(2))),
                },
            ),
        ])],
    );
    let escaped = fault_detail(run(&escaping_stack_prog, &[]));
    assert_eq!(escaped.kind, FaultKind::Undefined);
    assert_eq!(escaped.ub_class, Some(UbClass::StackRefEscaped));
    assert_eq!(escaped.witness_class(), Some(WitnessClass::ReplayableMiriUb));
}

pub(super) fn option_walkers_handle_none_zst_escape_and_caller_bounds() {
    let unit_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Unit) };
    let u8_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(U8_TY) };
    let ptr2 =
        some(Val::Ptr(PtrVal { alloc_id: Some(2), offset_bytes: 0, width: IntWidth::Isize }));
    let no_cm = CallerMemory::default();
    let cm0 = caller_mem_with_bytes(0);
    let cm1 = caller_mem_with_bytes(1);
    assert_eq!(refs_stay_in_caller_mem(&no_cm, &opt(unit_ref.clone()), &NONE), Ok(()));
    assert_eq!(
        refs_stay_in_caller_mem(&no_cm, &opt(unit_ref), &ptr2),
        Err(UbClass::ZstStackRefEscape)
    );
    let mem = MemoryState::entry_memory_with_caller(&cm1).unwrap();
    assert!(!has_escaping_rodata_ptr(&cm1, &mem, &opt(u8_ref.clone()), &ptr2));
    assert!(!has_escaping_rodata_ptr(&no_cm, &mem, &opt(u8_ref.clone()), &NONE));

    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let prog = v2_program(1, vec![Ty::Unit, opt(u8_ref)], vec![ret_block(Vec::new())]);
    let run_cm = |arg, cm| eval_body_with_caller_mem(&prog, 0, &[arg], cm, 64, &cfg).outcome;
    assert_eq!(returned(run_cm(ptr2.clone(), cm1)), Val::Unit);
    assert_eq!(returned(run_cm(NONE, caller_mem_with_bytes(0))), Val::Unit);
    assert_eq!(fault_detail(run_cm(ptr2, cm0)).ub_class, Some(UbClass::EntryInvalidRefArg));
}
