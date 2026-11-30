// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Single-element index projection and fake-ptr-metadata tests.

use anneal_mir_eval::{
    AllocByte, Allocation, Block, Body, CallerMemory, ConstLit, CoreCallOp, EvalConfig, FaultKind,
    Mutability, Operand, Outcome, PanicStrategy, Place, Program, ProjectionElem, PtrVal, Rvalue,
    ScalarVal, Scope, Statement, TargetEndian, Terminator, UnOp, UnwindAction, Val,
    eval::is_fake_ptr_metadata_local_v2,
    eval_body_with_caller_mem,
    ir::{IntTy, IntWidth, Ty},
};

fn single_body_v2_program(body: Body) -> Program {
    Program {
        scope: Scope::Crate,
        bodies: vec![body],
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: false,
        mir_profile_version: 2,
    }
}

pub(super) fn index_projection_single_element_fails_closed_as_unsupported() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    let body = Body {
        identity: "test::single_index_proj".into(),
        arg_count: 2,
        is_unsafe: false,
        local_tys: vec![u8_ty.clone(), u8_ty, usize_ty],
        blocks: vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                projection: vec![],
                value: Rvalue::Use {
                    operand: Operand::Copy {
                        local: 1,
                        projection: vec![ProjectionElem::Index { local: 2 }],
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
    };
    let program = single_body_v2_program(body);
    let elem = Val::Scalar(ScalarVal::new(IntWidth::I8, false, 1));
    let idx = Val::Scalar(ScalarVal::new(IntWidth::Isize, false, 0));
    let trace = eval_body_with_caller_mem(
        &program,
        0,
        &[elem, idx],
        CallerMemory::default(),
        64,
        &EvalConfig::profile_v2(TargetEndian::Little),
    );
    assert!(
        matches!(
            trace.outcome,
            Outcome::Fault(ref fault)
                if fault.kind == FaultKind::Unsupported
                    && fault.reason == "unsupported place projection element"
        ),
        "expected single-element ProjectionElem::Index Unsupported fault, got {:?}",
        trace.outcome
    );
}

fn baseline_fake_ptr_metadata_body(extra_block: Option<Block>) -> Body {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    let slice_ty = Ty::Slice { elem: Box::new(u8_ty.clone()) };
    let mut blocks = vec![Block {
        statements: vec![
            Statement::Assign {
                local: 2,
                projection: vec![],
                value: Rvalue::FakeAddressOf {
                    place: Place { local: 1, projection: vec![ProjectionElem::Deref] },
                },
            },
            Statement::Assign {
                local: 0,
                projection: vec![],
                value: Rvalue::Unary {
                    op: UnOp::PtrMetadata,
                    operand: Operand::Copy { local: 2, projection: vec![] },
                },
            },
        ],
        terminator: Terminator::Ret,
        cleanup: false,
    }];
    if let Some(bb) = extra_block {
        blocks.push(bb);
    }
    Body {
        identity: "test::fake_ptr_meta_index".into(),
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![
            usize_ty,
            Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(slice_ty.clone()) },
            Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(slice_ty) },
            u8_ty,
        ],
        blocks,
    }
}

pub(super) fn fake_ptr_metadata_local_rejects_index_projection_uses() {
    let baseline = baseline_fake_ptr_metadata_body(None);
    assert!(is_fake_ptr_metadata_local_v2(&baseline, 2));

    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let zero_u8 = Operand::Constant { ty: u8_ty, lit: ConstLit::Scalar { bits: 0 } };

    // 1. Unexecuted rvalue operand mentioning `_2` via `[Deref, Index { local: 2 }]`.
    let rvalue_index = baseline_fake_ptr_metadata_body(Some(Block {
        statements: vec![Statement::Assign {
            local: 3,
            projection: vec![],
            value: Rvalue::Use {
                operand: Operand::Copy {
                    local: 1,
                    projection: vec![ProjectionElem::Deref, ProjectionElem::Index { local: 2 }],
                },
                with_retag: false,
            },
        }],
        terminator: Terminator::Ret,
        cleanup: false,
    }));
    assert!(!is_fake_ptr_metadata_local_v2(&rvalue_index, 2));

    // 2. Unexecuted assignment destination mentioning `_2` via `[Index { local: 2 }]`.
    let dst_index = baseline_fake_ptr_metadata_body(Some(Block {
        statements: vec![Statement::Assign {
            local: 3,
            projection: vec![ProjectionElem::Index { local: 2 }],
            value: Rvalue::Use { operand: zero_u8.clone(), with_retag: false },
        }],
        terminator: Terminator::Ret,
        cleanup: false,
    }));
    assert!(!is_fake_ptr_metadata_local_v2(&dst_index, 2));

    // 3. Unexecuted `Terminator::Call` destination projection mentioning `_2`.
    let call_dst_index = baseline_fake_ptr_metadata_body(Some(Block {
        statements: vec![],
        terminator: Terminator::Call {
            callee: 0,
            args: vec![],
            dst_local: 3,
            dst_projection: vec![ProjectionElem::Index { local: 2 }],
            target: None,
            unwind: UnwindAction::Continue,
        },
        cleanup: false,
    }));
    assert!(!is_fake_ptr_metadata_local_v2(&call_dst_index, 2));

    // 4. Unexecuted `Terminator::CoreCall` destination place mentioning `_2`.
    let core_call_dst_index = baseline_fake_ptr_metadata_body(Some(Block {
        statements: vec![],
        terminator: Terminator::CoreCall {
            op: CoreCallOp::SliceLen,
            args: vec![zero_u8],
            dst: Place { local: 3, projection: vec![ProjectionElem::Index { local: 2 }] },
            target: None,
            unwind: UnwindAction::Continue,
        },
        cleanup: false,
    }));
    assert!(!is_fake_ptr_metadata_local_v2(&core_call_dst_index, 2));

    // Verify end-to-end entry validation rejects the body (ref + non-fake raw ptr).
    let program = single_body_v2_program(rvalue_index);
    let slice_mem = CallerMemory {
        allocations: vec![Allocation {
            alloc_id: 1,
            align_log2: 0,
            mutability: Mutability::Shared,
            bytes: vec![AllocByte::Init { byte: 7, prov: None }],
            live: true,
        }],
    };
    let slice_arg = Val::SlicePtr {
        ptr: PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::Isize },
        len: 1,
    };
    let trace = eval_body_with_caller_mem(
        &program,
        0,
        &[slice_arg],
        slice_mem,
        64,
        &EvalConfig::profile_v2(TargetEndian::Little),
    );
    assert!(
        matches!(trace.outcome, Outcome::Fault(ref f) if f.kind == FaultKind::Unsupported),
        "expected entry-validation refusal when fake-metadata local appears in Index projection, got {:?}",
        trace.outcome
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn single_body_v2_program_populates_all_fields() {
        let prog = single_body_v2_program(baseline_fake_ptr_metadata_body(None));
        assert_eq!((prog.scope, prog.panic), (Scope::Crate, PanicStrategy::Unwind));
        assert_eq!(prog.bodies.len(), 1);
        assert_eq!(prog.bodies[0].identity, "test::fake_ptr_meta_index");
        assert_eq!(prog.entry_def_id, 0);
        assert_eq!((prog.pointer_width_bits, prog.mir_profile_version), (64, 2));
        assert!(!prog.overflow_checks && !prog.has_local_panic_handler);
    }

    #[test]
    fn baseline_fake_ptr_metadata_body_blocks_and_local_predicate() {
        let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
        let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
        let slice_ty = Ty::Slice { elem: Box::new(u8_ty.clone()) };
        let body = baseline_fake_ptr_metadata_body(None);
        assert_eq!((body.arg_count, body.is_unsafe, body.blocks.len()), (1, false, 1));
        assert_eq!(
            body.local_tys,
            vec![
                usize_ty,
                Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(slice_ty.clone()) },
                Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(slice_ty) },
                u8_ty,
            ]
        );
        let b0 = &body.blocks[0];
        assert!(!b0.cleanup && b0.terminator == Terminator::Ret);
        let p = Place { local: 1, projection: vec![ProjectionElem::Deref] };
        let s0 = Statement::Assign {
            local: 2,
            projection: vec![],
            value: Rvalue::FakeAddressOf { place: p },
        };
        let s1 = Statement::Assign {
            local: 0,
            projection: vec![],
            value: Rvalue::Unary {
                op: UnOp::PtrMetadata,
                operand: Operand::Copy { local: 2, projection: vec![] },
            },
        };
        assert_eq!(b0.statements, [s0, s1]);
        assert!(is_fake_ptr_metadata_local_v2(&body, 2));
        assert!(!is_fake_ptr_metadata_local_v2(&body, 0));
        assert!(!is_fake_ptr_metadata_local_v2(&body, 1));

        let b = Block { statements: vec![], terminator: Terminator::Unreachable, cleanup: true };
        let w = baseline_fake_ptr_metadata_body(Some(b));
        assert_eq!(w.blocks.len(), 2);
        assert!(w.blocks[1].terminator == Terminator::Unreachable && w.blocks[1].cleanup);
    }
}
