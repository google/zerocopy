// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Fuzz-program shrinking and the reproducible JSON witness it emits.

use super::*;

/// Complete result of shrinking a failing [`FuzzProgram`], iterating step-list
/// 1-minimal `ddmin` and non-monotonic scalar candidate reduction to a combined
/// fixed point under [`ShrinkBudget`].
///
/// `is_one_minimal` is `true` strictly when a complete fixed-point sweep over
/// single-step deletions (`ddmin`) and the scalar candidate neighborhood
/// (`smaller_u32_candidates`) produces zero further reductions without hitting
/// [`ShrinkBudget`] (without assuming threshold monotonicity over scalars).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProgramShrinkResult {
    pub original: FuzzProgram,
    pub minimized: FuzzProgram,
    pub original_steps: usize,
    pub minimized_steps: usize,
    pub predicate_evaluations: usize,
    pub succeeded: bool,
    pub is_one_minimal: bool,
    #[serde(default)]
    pub budget_exhausted: bool,
}

/// Deterministically shrink a [`FuzzProgram`] under [`ShrinkBudget::default`].
pub fn shrink_fuzz_program<F>(initial: &FuzzProgram, predicate: F) -> ProgramShrinkResult
where
    F: FnMut(&FuzzProgram) -> bool,
{
    shrink_fuzz_program_with_budget(initial, ShrinkBudget::default(), predicate)
}

/// Deterministically shrink a [`FuzzProgram`] to a combined fixed point under
/// `budget`: iterates Stage 1 (`ddmin` over `prog.steps`), Stage 2
/// (`input_x`/`input_y` non-monotonic candidate narrowing), and Stage 3
/// (step-immediate non-monotonic candidate narrowing) until a full sweep over
/// statement deletions and all smaller scalar candidates produces zero
/// reductions, or `budget` (`max_evals` / `max_duration`) cuts off evaluation
/// (`is_one_minimal = false`).
pub fn shrink_fuzz_program_with_budget<F>(
    initial: &FuzzProgram,
    budget: ShrinkBudget,
    mut predicate: F,
) -> ProgramShrinkResult
where
    F: FnMut(&FuzzProgram) -> bool,
{
    let start = Instant::now();
    let mut cache: BTreeMap<String, bool> = BTreeMap::new();
    let eval_count = std::cell::Cell::new(0usize);
    let budget_exhausted = std::cell::Cell::new(false);

    let mut eval_cached = |p: &FuzzProgram| -> bool {
        let key = serde_json::to_string(p).unwrap_or_default();
        if let Some(&cached) = cache.get(&key) {
            return cached;
        }
        let seen = eval_count.get();
        if seen > 0 && (seen >= budget.max_evals || start.elapsed() >= budget.max_duration) {
            budget_exhausted.set(true);
            return false;
        }
        eval_count.set(seen + 1);
        let res = predicate(p);
        cache.insert(key, res);
        res
    };

    if budget.max_evals == 0 || !eval_cached(initial) {
        return ProgramShrinkResult {
            original: initial.clone(),
            minimized: initial.clone(),
            original_steps: initial.steps.len(),
            minimized_steps: initial.steps.len(),
            predicate_evaluations: eval_count.get(),
            succeeded: false,
            is_one_minimal: false,
            budget_exhausted: budget.max_evals == 0,
        };
    }

    let mut best = initial.clone();

    loop {
        let prev = best.clone();

        // Stage 1: 1-minimal ddmin on `best.steps` at current inputs.
        let template = best.clone();
        let seq_res = shrink_sequence_1_minimal(&best.steps, |cand_steps| {
            let mut cand = template.clone();
            cand.steps = cand_steps.to_vec();
            eval_cached(&cand)
        });
        best.steps = seq_res.minimized;
        if budget_exhausted.get() {
            break;
        }

        // Stage 2: non-monotonic candidate shrink on `input_x` and `input_y`.
        best.input_x = shrink_u32_non_monotonic(best.input_x, |v| {
            let mut cand = best.clone();
            cand.input_x = v;
            eval_cached(&cand)
        });
        if budget_exhausted.get() {
            break;
        }
        best.input_y = shrink_u32_non_monotonic(best.input_y, |v| {
            let mut cand = best.clone();
            cand.input_y = v;
            eval_cached(&cand)
        });
        if budget_exhausted.get() {
            break;
        }

        // Stage 3: non-monotonic candidate shrink on step immediates.
        for idx in 0..best.steps.len() {
            if budget_exhausted.get() {
                break;
            }
            let step = best.steps[idx].clone();
            let shrunk = match step {
                FuzzStep::ArithImm { op, imm } => {
                    let s = shrink_u32_non_monotonic(imm, |v| {
                        let mut cand = best.clone();
                        cand.steps[idx] = FuzzStep::ArithImm { op, imm: v };
                        eval_cached(&cand)
                    });
                    FuzzStep::ArithImm { op, imm: s }
                }
                FuzzStep::HelperCall { callee_idx, bias } => {
                    let s = shrink_u32_non_monotonic(bias, |v| {
                        let mut cand = best.clone();
                        cand.steps[idx] = FuzzStep::HelperCall { callee_idx, bias: v };
                        eval_cached(&cand)
                    });
                    FuzzStep::HelperCall { callee_idx, bias: s }
                }
                FuzzStep::BranchMix { then_imm, else_imm } => {
                    let t = shrink_u32_non_monotonic(then_imm, |v| {
                        let mut cand = best.clone();
                        cand.steps[idx] = FuzzStep::BranchMix { then_imm: v, else_imm };
                        eval_cached(&cand)
                    });
                    let e = shrink_u32_non_monotonic(else_imm, |v| {
                        let mut cand = best.clone();
                        cand.steps[idx] = FuzzStep::BranchMix { then_imm: t, else_imm: v };
                        eval_cached(&cand)
                    });
                    FuzzStep::BranchMix { then_imm: t, else_imm: e }
                }
                FuzzStep::BoundedLoop { iters, step_imm } => {
                    let it = shrink_u32_non_monotonic(iters, |v| {
                        if v == 0 {
                            return false;
                        }
                        let mut cand = best.clone();
                        cand.steps[idx] = FuzzStep::BoundedLoop { iters: v, step_imm };
                        eval_cached(&cand)
                    });
                    let st = shrink_u32_non_monotonic(step_imm, |v| {
                        let mut cand = best.clone();
                        cand.steps[idx] = FuzzStep::BoundedLoop { iters: it, step_imm: v };
                        eval_cached(&cand)
                    });
                    FuzzStep::BoundedLoop { iters: it, step_imm: st }
                }
                FuzzStep::PaddedRoundTrip { tag_byte } => {
                    let tb = shrink_u32_non_monotonic(u32::from(tag_byte), |v| {
                        let mut cand = best.clone();
                        cand.steps[idx] = FuzzStep::PaddedRoundTrip { tag_byte: v as u8 };
                        eval_cached(&cand)
                    });
                    FuzzStep::PaddedRoundTrip { tag_byte: tb as u8 }
                }
                other => other,
            };
            best.steps[idx] = shrunk;
        }

        if budget_exhausted.get() || best == prev {
            break;
        }
    }

    let hit_budget = budget_exhausted.get();
    ProgramShrinkResult {
        original: initial.clone(),
        original_steps: initial.steps.len(),
        minimized_steps: best.steps.len(),
        minimized: best,
        predicate_evaluations: eval_count.get(),
        succeeded: true,
        is_one_minimal: !hit_budget,
        budget_exhausted: hit_budget,
    }
}

/// Reproducible divergence witness artifact emitted to disk when shrinking a
/// failing case.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitnessArtifact {
    pub case_id: String,
    pub verdict: TraceVerdict,
    pub original_verdict: TraceVerdict,
    pub shrink: ProgramShrinkResult,
    pub reproducer_rust_source: String,
}

impl WitnessArtifact {
    pub fn from_shrink(
        case_id: impl Into<String>,
        minimized_verdict: TraceVerdict,
        original_verdict: TraceVerdict,
        shrink: ProgramShrinkResult,
    ) -> Self {
        let reproducer_rust_source =
            shrink.minimized.to_trace_test_case().traced_rust_source.unwrap_or_default();
        Self {
            case_id: case_id.into(),
            verdict: minimized_verdict,
            original_verdict,
            shrink,
            reproducer_rust_source,
        }
    }

    pub fn write_json(&self, path: &Path) -> Result<(), String> {
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)
                .map_err(|e| format!("create witness parent dir {}: {e}", parent.display()))?;
        }
        let body = serde_json::to_string_pretty(self)
            .map_err(|e| format!("serialize witness artifact: {e}"))?;
        fs::write(path, body).map_err(|e| format!("write witness {}: {e}", path.display()))
    }
}
