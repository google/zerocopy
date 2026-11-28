// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Seeded deterministic multi-call program generator and structured mutators
//! (`CallBoundaryOutliner`, `BranchLoopWeaver`, `PaddingPerturber`,
//! `MultiCallChainMutator`, `UnwindCleanupInjector`).
//!
//! Each generated [`FuzzProgram`] compiles cleanly to:
//! 1. Traced standalone Rust source for `rustc -O0`, `rustc -O2`, and `miri`,
//! 2. Real `anneal-rustc-capture` leaf helper bodies + multi-call caller
//!    `Trusted.MirAst.Body` for Lean Mode (a)/(b), and
//! 3. A source-inlined single-body Rust twin for full-authority metamorphic
//!    inlining duality verification.
//!
//! The rendering methods of [`FuzzProgram`] live in `render`.

use std::fmt::Write as _;

use serde::{Deserialize, Serialize};

use crate::{
    outcome::{IntKind, SpineCompareMode, TraceVal},
    spec::{
        CaseCategory, ExpectedCaseClass, LeanProgramSpec, MetamorphicTwin, ReturnShape,
        TraceTestCase,
    },
    trace_observer::{EnvAction, EnvSchedule},
};

/// Deterministic SplitMix64 PRNG (zero external RNG crate required).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DeterministicRng {
    state: u64,
}

impl DeterministicRng {
    pub fn new(seed: u64) -> Self {
        Self { state: seed ^ 0x9E37_79B9_7F4A_7C15 }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn next_u32(&mut self) -> u32 {
        (self.next_u64() >> 32) as u32
    }

    pub fn gen_range(&mut self, upper: usize) -> usize {
        if upper == 0 { 0 } else { (self.next_u64() as usize) % upper }
    }

    pub fn gen_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }
}

/// Binary operation step inside a generated program.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FuzzArithOp {
    Add,
    Sub,
    Xor,
    BitOr,
    BitAndMask,
}

impl FuzzArithOp {
    fn rust_expr(self, lhs: &str, rhs: &str) -> String {
        match self {
            Self::Add => format!("({lhs}.wrapping_add({rhs}))"),
            Self::Sub => format!("({lhs}.wrapping_sub({rhs}))"),
            Self::Xor => format!("({lhs} ^ {rhs})"),
            Self::BitOr => format!("({lhs} | {rhs})"),
            Self::BitAndMask => format!("(({lhs} & 0xFFFFu32).wrapping_add({rhs}))"),
        }
    }

    fn pure_rust_expr(self, lhs: &str, rhs: &str) -> String {
        match self {
            Self::Add => format!("({lhs} + {rhs})"),
            Self::Sub => format!("({lhs} - {rhs})"),
            Self::Xor => format!("({lhs} ^ {rhs})"),
            Self::BitOr => format!("({lhs} | {rhs})"),
            Self::BitAndMask => format!("(({lhs} & 0xFFFFu32) + {rhs})"),
        }
    }

    fn lean_binop(self) -> &'static str {
        match self {
            Self::Add => ".add",
            Self::Sub => ".sub",
            Self::Xor => ".bitXor",
            Self::BitOr => ".bitOr",
            Self::BitAndMask => ".add",
        }
    }
}

/// Structured step in a [`FuzzProgram`] sequence.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "step", rename_all = "snake_case")]
pub enum FuzzStep {
    /// Local scalar arithmetic updating accumulator (`acc = op(acc, imm)`).
    ArithImm { op: FuzzArithOp, imm: u32 },
    /// Call to captured helper `fuzz_helper_k(acc, arg2)` where `callee_idx`
    /// selects one of the captured helper functions (`0..3`).
    HelperCall { callee_idx: usize, bias: u32 },
    /// Conditional branch switching on `(acc & 1)`: executes `then_op` vs
    /// `else_op`.
    BranchMix { then_imm: u32, else_imm: u32 },
    /// Bounded loop iterating `iters` (`1..=4`) times applying `step_imm`.
    BoundedLoop { iters: u32, step_imm: u32 },
    /// Padding-carrier round-trip exercised in Rust/Miri via `offset_of!`
    /// `TraceCapture`, preserving value semantics across Lean.
    PaddedRoundTrip { tag_byte: u8 },
    /// Conditional unwind edge with RAII cleanup guard (`trigger_unwind`).
    UnwindProbe { trigger_unwind: bool },
}

/// Named structured mutators applied to [`FuzzProgram`]s.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MutatorKind {
    CallBoundaryOutliner,
    BranchLoopWeaver,
    PaddingPerturber,
    MultiCallChainMutator,
    UnwindCleanupInjector,
}

impl MutatorKind {
    pub const ALL: [Self; 5] = [
        Self::CallBoundaryOutliner,
        Self::BranchLoopWeaver,
        Self::PaddingPerturber,
        Self::MultiCallChainMutator,
        Self::UnwindCleanupInjector,
    ];
}

/// Complete structured representation of a generated multi-call fuzz program.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FuzzProgram {
    pub seed: u64,
    pub index: usize,
    pub input_x: u32,
    pub input_y: u32,
    pub steps: Vec<FuzzStep>,
    pub applied_mutators: Vec<MutatorKind>,
}

impl FuzzProgram {
    /// Deterministically generate one initial multi-call fuzz program from
    /// `rng`, applying 1..=2 structured mutators.
    pub fn generate(seed: u64, index: usize, rng: &mut DeterministicRng) -> Self {
        let input_x = rng.next_u32() & 0xFFFF;
        let input_y = (rng.next_u32() & 0x0FFF).wrapping_add(1);
        let init_len = 1 + rng.gen_range(3);
        let mut steps = Vec::with_capacity(init_len + 3);
        for _ in 0..init_len {
            let op = pick_op(rng);
            let imm = (rng.next_u32() & 0xFF).wrapping_add(1);
            steps.push(FuzzStep::ArithImm { op, imm });
        }

        let mut prog = Self { seed, index, input_x, input_y, steps, applied_mutators: Vec::new() };

        let primary = MutatorKind::ALL[index % MutatorKind::ALL.len()];
        prog.apply_mutator(primary, rng);
        let secondary = MutatorKind::ALL[(index + 1 + rng.gen_range(4)) % MutatorKind::ALL.len()];
        if secondary != primary && secondary != MutatorKind::UnwindCleanupInjector {
            prog.apply_mutator(secondary, rng);
        }
        prog
    }

    /// Apply one named structured mutator to `self`.
    pub fn apply_mutator(&mut self, mutator: MutatorKind, rng: &mut DeterministicRng) {
        self.applied_mutators.push(mutator);
        match mutator {
            MutatorKind::CallBoundaryOutliner => {
                let callee_idx = rng.gen_range(3);
                let bias = (rng.next_u32() & 0x7F).wrapping_add(1);
                if let Some(pos) =
                    self.steps.iter().position(|s| matches!(s, FuzzStep::ArithImm { .. }))
                {
                    self.steps[pos] = FuzzStep::HelperCall { callee_idx, bias };
                } else {
                    self.steps.push(FuzzStep::HelperCall { callee_idx, bias });
                }
            }
            MutatorKind::BranchLoopWeaver => {
                if rng.gen_bool() {
                    let then_imm = (rng.next_u32() & 0x3F).wrapping_add(3);
                    let else_imm = (rng.next_u32() & 0x3F).wrapping_add(7);
                    self.steps.push(FuzzStep::BranchMix { then_imm, else_imm });
                } else {
                    let iters = 1 + (rng.next_u32() % 4);
                    let step_imm = (rng.next_u32() & 0x1F).wrapping_add(1);
                    self.steps.push(FuzzStep::BoundedLoop { iters, step_imm });
                }
            }
            MutatorKind::PaddingPerturber => {
                let tag_byte = (rng.next_u32() & 0xFF) as u8;
                self.steps.push(FuzzStep::PaddedRoundTrip { tag_byte });
            }
            MutatorKind::MultiCallChainMutator => {
                let chain_len = 2 + rng.gen_range(2);
                for _ in 0..chain_len {
                    let callee_idx = rng.gen_range(3);
                    let bias = (rng.next_u32() & 0x3F).wrapping_add(1);
                    self.steps.push(FuzzStep::HelperCall { callee_idx, bias });
                }
            }
            MutatorKind::UnwindCleanupInjector => {
                let trigger_unwind = self.index.is_multiple_of(2);
                self.steps.push(FuzzStep::UnwindProbe { trigger_unwind });
            }
        }
    }

    pub fn has_triggering_unwind(&self) -> bool {
        self.steps.iter().any(|s| matches!(s, FuzzStep::UnwindProbe { trigger_unwind: true }))
    }

    pub fn has_helper_calls(&self) -> bool {
        self.steps.iter().any(|s| matches!(s, FuzzStep::HelperCall { .. }))
    }

    /// Lower this [`FuzzProgram`] into an executable [`TraceTestCase`] ready
    /// for 4-way differential testing (`rustc O0/O2`, `miri`, Lean Mode
    /// (a)/(b), and source-inlined metamorphic duality when non-unwinding).
    pub fn to_trace_test_case(&self) -> TraceTestCase {
        let id = format!("fuzz_s{}_i{:03}", self.seed, self.index);
        let helpers_pure = FUZZ_HELPERS_PURE_SRC.to_string();
        let traced_rust = self.render_traced_rust();
        let caller_lean_body = self.render_lean_caller_body();
        let has_unwind = self.has_triggering_unwind();

        let mut env_schedule = EnvSchedule::default();
        let mut external_callees = Vec::new();
        if has_unwind {
            external_callees.push("fuzz_ext_unwind".to_string());
            env_schedule.push_callee(
                "fuzz_ext_unwind",
                EnvAction::Unwind { message: "fuzz injected unwind".to_string() },
            );
        }

        let twin = if !has_unwind {
            Some(MetamorphicTwin {
                crate_name: format!("fuzz_twin_{}", self.index),
                pure_rust_source: self.render_inlined_pure_rust(),
                entry_fn: "fuzz_entry_inlined".to_string(),
            })
        } else {
            None
        };

        let captured_callees = vec![
            "fuzz_helper_0".to_string(),
            "fuzz_helper_1".to_string(),
            "fuzz_helper_2".to_string(),
            "fuzz_ext_unwind".to_string(),
        ];

        TraceTestCase {
            id,
            category: CaseCategory::FuzzGenerated,
            pure_rust_source: helpers_pure,
            traced_rust_source: Some(traced_rust),
            entry_fn: "fuzz_entry".to_string(),
            rust_arg_exprs: vec![format!("{}u32", self.input_x), format!("{}u32", self.input_y)],
            lean_args: vec![TraceVal::u32(self.input_x), TraceVal::u32(self.input_y)],
            ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
            lean_program_spec: LeanProgramSpec::MultiCallWithCapturedCallees {
                crate_name: "fuzz_helpers".to_string(),
                captured_callees,
                caller_identity: "fuzz_entry".to_string(),
                caller_lean_body,
                external_callees,
            },
            metamorphic_inlined_twin: twin,
            env_schedule,
            fuel: 1024,
            spine_mode: SpineCompareMode::ObsErasedCallsOnly,
            expected_class: if has_unwind {
                ExpectedCaseClass::Unwind
            } else {
                ExpectedCaseClass::Agree
            },
            expected_ub: None,
            expected_conservative: None,
            disclosed_gap: None,
        }
    }
}

/// Generate a deterministic batch of `count` multi-call fuzz programs from
/// `seed`.
pub fn generate_fuzz_batch(seed: u64, count: usize) -> Vec<FuzzProgram> {
    let mut rng = DeterministicRng::new(seed);
    (0..count).map(|i| FuzzProgram::generate(seed, i, &mut rng)).collect()
}

fn pick_op(rng: &mut DeterministicRng) -> FuzzArithOp {
    match rng.gen_range(5) {
        0 => FuzzArithOp::Add,
        1 => FuzzArithOp::Sub,
        2 => FuzzArithOp::Xor,
        3 => FuzzArithOp::BitOr,
        _ => FuzzArithOp::BitAndMask,
    }
}

const FUZZ_HELPERS_PURE_SRC: &str = r#"
#![no_std]

#[inline(never)]
pub fn fuzz_helper_0(a: u32, b: u32) -> u32 {
    (a * 3) + b
}

#[inline(never)]
pub fn fuzz_helper_1(a: u32, b: u32) -> u32 {
    (a ^ b) + 17
}

#[inline(never)]
pub fn fuzz_helper_2(a: u32, b: u32) -> u32 {
    if a >= b {
        (a - b) + 5
    } else {
        (b - a) + 9
    }
}

#[inline(never)]
pub fn fuzz_ext_unwind(v: u32, _trigger: u32) -> u32 {
    v + 1
}
"#;

mod render;
