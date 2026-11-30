// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Basic arithmetic, unit-value, statement, and control-flow canary tests.

use super::*;

pub(super) fn canary_d1_d2_basic_and_unit() {
    let add_prog = mk_binop_prog(BinOp::Add, U32_TY, U32_TY, U32_TY);
    assert_returned(&eval_body(&add_prog, 0, &[Val::u32(30), Val::u32(12)], 64), Val::u32(42));

    let empty_unit = single_unit_program(vec![Body {
        arg_count: 0,
        is_unsafe: false,
        local_tys: vec![Ty::Unit],
        blocks: vec![Block { statements: vec![], terminator: Terminator::Ret, cleanup: false }],
        identity: "test::empty_unit".into(),
    }]);
    assert_returned(&eval_body(&empty_unit, 0, &[], 64), Val::Unit);
}

pub(super) fn canary_stmts_and_control_flow() {
    let prog = single_unit_program(vec![Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![U32_TY, U32_TY, U32_TY],
        blocks: vec![
            Block {
                statements: vec![
                    Statement::Nop,
                    Statement::StorageLive { local: 2 },
                    Statement::StorageDead { local: 2 },
                    Statement::StorageLive { local: 2 },
                    Statement::Assign {
                        local: 2,
                        projection: Vec::new(),
                        value: Rvalue::Use {
                            operand: Operand::Copy { local: 1, projection: Vec::new() },
                            with_retag: false,
                        },
                    },
                ],
                terminator: Terminator::Goto { block: 1 },
                cleanup: false,
            },
            Block {
                statements: vec![],
                terminator: Terminator::SwitchInt {
                    operand: Operand::Move { local: 2, projection: Vec::new() },
                    targets: vec![(10, 2)],
                    otherwise: 3,
                },
                cleanup: false,
            },
            Block {
                statements: vec![
                    Statement::Assign {
                        local: 0,
                        projection: Vec::new(),
                        value: Rvalue::Use {
                            operand: Operand::Constant {
                                ty: U32_TY,
                                lit: ConstLit::Scalar { bits: 100 },
                            },
                            with_retag: false,
                        },
                    },
                    Statement::StorageDead { local: 2 },
                ],
                terminator: Terminator::Ret,
                cleanup: false,
            },
            Block {
                statements: vec![
                    Statement::Assign {
                        local: 0,
                        projection: Vec::new(),
                        value: Rvalue::Use {
                            operand: Operand::Constant {
                                ty: U32_TY,
                                lit: ConstLit::Scalar { bits: 200 },
                            },
                            with_retag: false,
                        },
                    },
                    Statement::StorageDead { local: 2 },
                ],
                terminator: Terminator::Ret,
                cleanup: false,
            },
        ],
        identity: "test::stmts_and_cf".into(),
    }]);

    assert_returned(&eval_body(&prog, 0, &[Val::u32(10)], 64), Val::u32(100));
    assert_returned(&eval_body(&prog, 0, &[Val::u32(99)], 64), Val::u32(200));
}
