// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integer width, overflow/UB, unary-op, cast, and char canary tests.

use super::*;

pub(super) fn canary_all_int_width_wrapping_boundaries() {
    let widths = [
        IntWidth::I8,
        IntWidth::I16,
        IntWidth::I32,
        IntWidth::I64,
        IntWidth::I128,
        IntWidth::Isize,
    ];
    for w in widths {
        let u_ty = Ty::Int(IntTy { width: w, signed: false });
        let s_ty = Ty::Int(IntTy { width: w, signed: true });
        let u_max = w.mask();
        let s_min_bits = 1u128 << (w.bits() - 1);
        let s_max_bits = s_min_bits - 1;

        let u_prog = mk_binop_prog(BinOp::Add, u_ty.clone(), u_ty.clone(), u_ty);
        assert_returned(
            &eval_body(
                &u_prog,
                0,
                &[
                    Val::Scalar(ScalarVal::new(w, false, u_max)),
                    Val::Scalar(ScalarVal::new(w, false, 1)),
                ],
                32,
            ),
            Val::Scalar(ScalarVal::new(w, false, 0)),
        );

        let s_prog = mk_binop_prog(BinOp::Add, s_ty.clone(), s_ty.clone(), s_ty);
        assert_returned(
            &eval_body(
                &s_prog,
                0,
                &[
                    Val::Scalar(ScalarVal::new(w, true, s_max_bits)),
                    Val::Scalar(ScalarVal::new(w, true, 1)),
                ],
                32,
            ),
            Val::Scalar(ScalarVal::new(w, true, s_min_bits)),
        );
    }
}

pub(super) fn canary_arithmetic_overflow_div_rem_and_shift_ub() {
    let div_zero = single_unit_program(vec![Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![U32_TY, U32_TY],
        blocks: vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                projection: Vec::new(),
                value: Rvalue::Binary {
                    op: BinOp::Div,
                    left: Operand::Copy { local: 1, projection: Vec::new() },
                    right: Operand::Constant { ty: U32_TY, lit: ConstLit::Scalar { bits: 0 } },
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        identity: "test::div_zero".into(),
    }]);
    assert_fault(&eval_body(&div_zero, 0, &[Val::u32(10)], 32), FaultKind::Undefined);

    let rem_overflow = mk_binop_prog(BinOp::Rem, I8_TY, I8_TY, I8_TY);
    assert_fault(
        &eval_body(&rem_overflow, 0, &[Val::i8(-128), Val::i8(-1)], 32),
        FaultKind::Undefined,
    );
    assert_returned(&eval_body(&rem_overflow, 0, &[Val::i8(-7), Val::i8(3)], 32), Val::i8(-1));

    let add_unchecked = mk_binop_prog(BinOp::AddUnchecked, U32_TY, U32_TY, U32_TY);
    assert_fault(
        &eval_body(&add_unchecked, 0, &[Val::u32(u32::MAX), Val::u32(1)], 32),
        FaultKind::Undefined,
    );

    let shl_wrapped = mk_binop_prog(BinOp::Shl, U32_TY, U32_TY, I8_TY);
    assert_returned(
        &eval_body(&shl_wrapped, 0, &[Val::u32(1), Val::i8(-1)], 32),
        Val::u32(0x8000_0000),
    );

    let shr_unchecked = mk_binop_prog(BinOp::ShrUnchecked, I8_TY, I8_TY, I8_TY);
    assert_returned(&eval_body(&shr_unchecked, 0, &[Val::i8(-4), Val::i8(1)], 32), Val::i8(-2));
    assert_fault(
        &eval_body(&shr_unchecked, 0, &[Val::i8(-4), Val::i8(-1)], 32),
        FaultKind::Undefined,
    );
    assert_fault(
        &eval_body(&shr_unchecked, 0, &[Val::i8(-4), Val::i8(8)], 32),
        FaultKind::Undefined,
    );

    let add_ovf = mk_binop_prog(
        BinOp::AddWithOverflow,
        Ty::OverflowPair(IntTy { width: IntWidth::I8, signed: false }),
        U8_TY,
        U8_TY,
    );
    assert_returned(
        &eval_body(&add_ovf, 0, &[Val::u8(200), Val::u8(100)], 32),
        Val::overflow_pair(ScalarVal::new(IntWidth::I8, false, 44), true),
    );
}

pub(super) fn canary_unop_casts_cmp_and_chars() {
    let not_u8 = mk_unop_prog(UnOp::Not, U8_TY);
    assert_returned(&eval_body(&not_u8, 0, &[Val::u8(0x0f)], 32), Val::u8(0xf0));

    let neg_i8 = mk_unop_prog(UnOp::Neg, I8_TY);
    assert_returned(&eval_body(&neg_i8, 0, &[Val::i8(-128)], 32), Val::i8(-128));

    let neg_u8 = mk_unop_prog(UnOp::Neg, U8_TY);
    assert_fault(&eval_body(&neg_u8, 0, &[Val::u8(1)], 32), FaultKind::Unsupported);

    // Sign-extending i8 -> u32 cast
    let cast_prog = single_unit_program(vec![Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![U32_TY, I8_TY],
        blocks: vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                projection: Vec::new(),
                value: Rvalue::Cast {
                    cast_kind: CastKind::IntToInt,
                    operand: Operand::Copy { local: 1, projection: Vec::new() },
                    ty: U32_TY,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        identity: "test::cast_i8_u32".into(),
    }]);
    assert_returned(&eval_body(&cast_prog, 0, &[Val::i8(-1)], 32), Val::u32(u32::MAX));

    // u8 as char succeeds, u16 as char faults Unsupported
    let u8_to_char = single_unit_program(vec![Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![Ty::Char, U8_TY],
        blocks: vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                projection: Vec::new(),
                value: Rvalue::Cast {
                    cast_kind: CastKind::IntToInt,
                    operand: Operand::Copy { local: 1, projection: Vec::new() },
                    ty: Ty::Char,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        identity: "test::u8_to_char".into(),
    }]);
    assert_returned(&eval_body(&u8_to_char, 0, &[Val::u8(65)], 32), Val::Char('A'));

    let u16_to_char = single_unit_program(vec![Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![Ty::Char, U16_TY],
        blocks: vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                projection: Vec::new(),
                value: Rvalue::Cast {
                    cast_kind: CastKind::IntToInt,
                    operand: Operand::Copy { local: 1, projection: Vec::new() },
                    ty: Ty::Char,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        identity: "test::u16_to_char".into(),
    }]);
    assert_fault(&eval_body(&u16_to_char, 0, &[Val::u16(256)], 32), FaultKind::Unsupported);

    // Cmp + Ordering discriminant
    let cmp_prog = single_unit_program(vec![Body {
        arg_count: 2,
        is_unsafe: false,
        local_tys: vec![I8_TY, U32_TY, U32_TY, Ty::Ordering],
        blocks: vec![Block {
            statements: vec![
                Statement::Assign {
                    local: 3,
                    projection: Vec::new(),
                    value: Rvalue::Binary {
                        op: BinOp::Cmp,
                        left: Operand::Copy { local: 1, projection: Vec::new() },
                        right: Operand::Copy { local: 2, projection: Vec::new() },
                    },
                },
                Statement::Assign {
                    local: 0,
                    projection: Vec::new(),
                    value: Rvalue::Discriminant { place: Place::local(3) },
                },
            ],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        identity: "test::cmp_discr".into(),
    }]);
    assert_returned(&eval_body(&cmp_prog, 0, &[Val::u32(1), Val::u32(2)], 32), Val::i8(-1));
    assert_returned(&eval_body(&cmp_prog, 0, &[Val::u32(2), Val::u32(2)], 32), Val::i8(0));
    assert_returned(&eval_body(&cmp_prog, 0, &[Val::u32(3), Val::u32(2)], 32), Val::i8(1));

    // Invalid char constant + invalid char switch case
    let invalid_char_const = single_unit_program(vec![Body {
        arg_count: 0,
        is_unsafe: false,
        local_tys: vec![Ty::Char],
        blocks: vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                projection: Vec::new(),
                value: Rvalue::Use {
                    operand: Operand::Constant {
                        ty: Ty::Char,
                        lit: ConstLit::Scalar { bits: 0xd800 },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        identity: "test::invalid_char_const".into(),
    }]);
    assert_fault(&eval_body(&invalid_char_const, 0, &[], 32), FaultKind::Undefined);
}
