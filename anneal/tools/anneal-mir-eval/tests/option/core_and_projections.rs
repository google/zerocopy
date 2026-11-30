// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Core arithmetic, discriminant, and Option payload projection tests.

use super::*;

pub(super) fn checked_arithmetic_returns_none_exactly_on_overflow() {
    let u8_ity = IntTy { width: IntWidth::I8, signed: false };
    let i8_ity = IntTy { width: IntWidth::I8, signed: true };
    let usize_ity = IntTy { width: IntWidth::Isize, signed: false };
    let u8v = |v: u8| Val::u8(v);
    let i8v = |v: i8| Val::Scalar(ScalarVal::new(IntWidth::I8, true, v as u8 as u128));
    let usz = |v: u64| Val::usize_val(v);
    let cases: Vec<(CoreCallOp, Ty, Val, Val, Val)> = vec![
        (CoreCallOp::NumCheckedAdd(u8_ity), U8_TY, u8v(1), u8v(2), some(u8v(3))),
        (CoreCallOp::NumCheckedAdd(u8_ity), U8_TY, u8v(255), u8v(0), some(u8v(255))),
        (CoreCallOp::NumCheckedAdd(u8_ity), U8_TY, u8v(200), u8v(56), NONE),
        (CoreCallOp::NumCheckedSub(u8_ity), U8_TY, u8v(0), u8v(1), NONE),
        (CoreCallOp::NumCheckedSub(u8_ity), U8_TY, u8v(7), u8v(7), some(u8v(0))),
        (CoreCallOp::NumCheckedSub(i8_ity), I8_TY, i8v(-128), i8v(1), NONE),
        (CoreCallOp::NumCheckedSub(i8_ity), I8_TY, i8v(-127), i8v(1), some(i8v(-128))),
        (CoreCallOp::NumCheckedAdd(i8_ity), I8_TY, i8v(127), i8v(1), NONE),
        (CoreCallOp::NumCheckedMul(i8_ity), I8_TY, i8v(-128), i8v(-1), NONE),
        (CoreCallOp::NumCheckedMul(i8_ity), I8_TY, i8v(-64), i8v(2), some(i8v(-128))),
        (CoreCallOp::NumCheckedMul(usize_ity), USIZE_TY, usz(1 << 32), usz(1 << 32), NONE),
        (
            CoreCallOp::NumCheckedMul(usize_ity),
            USIZE_TY,
            usz(u64::MAX / 3),
            usz(3),
            some(usz(u64::MAX)),
        ),
    ];
    for (op, ty, a, b, expected) in cases {
        let prog = checked_prog(op.clone(), ty.clone(), opt(ty));
        assert_eq!(returned(run(&prog, &[a.clone(), b.clone()])), expected, "{op:?}({a:?}, {b:?})");
    }

    // Argument signedness and destination type are checked against the op.
    let mismatched_args = checked_prog(CoreCallOp::NumCheckedAdd(u8_ity), I8_TY, opt(U8_TY));
    assert_eq!(fault_kind(run(&mismatched_args, &[i8v(1), i8v(1)])), FaultKind::Unsupported);
    // An overflowing result is `None`, which carries no signedness, so only
    // the argument check rejects it.
    assert_eq!(fault_kind(run(&mismatched_args, &[i8v(127), i8v(1)])), FaultKind::Unsupported);
    let non_option_dst = checked_prog(CoreCallOp::NumCheckedAdd(u8_ity), U8_TY, U8_TY);
    assert_eq!(fault_kind(run(&non_option_dst, &[u8v(1), u8v(1)])), FaultKind::Unsupported);
}

pub(super) fn option_discriminant_is_isize_variant_index() {
    let prog = v2_program(
        1,
        vec![ISIZE_TY, opt(U8_TY)],
        vec![ret_block(vec![assign(
            0,
            Rvalue::Discriminant { place: Place { local: 1, projection: Vec::new() } },
        )])],
    );
    let isize_val = |v: u128| Val::Scalar(ScalarVal::new(IntWidth::Isize, true, v));
    assert_eq!(returned(run(&prog, &[NONE])), isize_val(0));
    assert_eq!(returned(run(&prog, &[some(Val::u8(9))])), isize_val(1));

    // `discriminantTypesValidV2` requires an `isize` destination.
    let bad_dst = v2_program(
        1,
        vec![USIZE_TY, opt(U8_TY)],
        vec![ret_block(vec![assign(
            0,
            Rvalue::Discriminant { place: Place { local: 1, projection: Vec::new() } },
        )])],
    );
    assert_eq!(fault_kind(run(&bad_dst, &[NONE])), FaultKind::Unsupported);
}

pub(super) fn option_payload_projection_reads_some_and_is_ub_on_none() {
    let read_payload = |elem_ty: Ty, operand: Operand| {
        v2_program(
            1,
            vec![elem_ty.clone(), opt(elem_ty)],
            vec![ret_block(vec![assign(0, Rvalue::Use { operand, with_retag: false })])],
        )
    };
    let copy_payload =
        read_payload(U8_TY, Operand::Copy { local: 1, projection: payload_proj(U8_TY) });
    assert_eq!(returned(run(&copy_payload, &[some(Val::u8(42))])), Val::u8(42));
    let none_u8 = fault_detail(run(&copy_payload, &[NONE]));
    assert_eq!(none_u8.kind, FaultKind::Undefined);
    assert_eq!(none_u8.ub_class, Some(UbClass::InactiveOptionPayloadRead));
    assert_eq!(none_u8.witness_class(), Some(WitnessClass::ReplayableMiriUb));

    // Zero-sized `Option<()>` payload copy on `None` is a conservative
    // model-only UB class because Miri accepts reading zero bytes of `()`.
    let copy_unit_payload =
        read_payload(Ty::Unit, Operand::Copy { local: 1, projection: payload_proj(Ty::Unit) });
    assert_eq!(returned(run(&copy_unit_payload, &[some(Val::Unit)])), Val::Unit);
    let none_unit = fault_detail(run(&copy_unit_payload, &[NONE]));
    assert_eq!(none_unit.kind, FaultKind::Undefined);
    assert_eq!(none_unit.ub_class, Some(UbClass::ZstOptionNonePayloadRead));
    assert_eq!(none_unit.witness_class(), Some(WitnessClass::ModelOnlyUnreplayed));

    // `readPlaceV2` refuses moves through `.downcast`.
    let move_payload =
        read_payload(U8_TY, Operand::Move { local: 1, projection: payload_proj(U8_TY) });
    assert_eq!(fault_kind(run(&move_payload, &[some(Val::u8(42))])), FaultKind::Unsupported);

    // Only variant 1 followed by field 0 of the payload type is a payload path.
    for proj in [
        vec![
            ProjectionElem::Downcast { variant_idx: 0 },
            ProjectionElem::Field { field_idx: 0, ty: U8_TY },
        ],
        payload_proj(I8_TY),
        vec![ProjectionElem::Downcast { variant_idx: 1 }],
    ] {
        let prog = read_payload(U8_TY, Operand::Copy { local: 1, projection: proj.clone() });
        assert_eq!(
            fault_kind(run(&prog, &[some(Val::u8(42))])),
            FaultKind::Unsupported,
            "{proj:?}"
        );
    }
}
