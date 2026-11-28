// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Observed outcomes, expectations, and the per-case [`Verdict`] computed by
//! [`evaluate_case`].

use serde::{Deserialize, Serialize};

use super::value::MirValue;

/// Normalized execution outcome from a single oracle leg.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ObservedOutcome {
    Returned { value: MirValue },
    UndefinedBehavior { detail: String },
    InitUnsupported { detail: String },
    Unsupported { detail: String },
    AbnormalAbort { detail: String },
    Panic { detail: String },
    OutOfFuel { detail: String },
    ToolError { detail: String },
}

/// Expected semantic polarity declared by a corpus case.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Expectation {
    Pass,
    Ub,
    UnsupportedControl,
}

/// Optional pin on Miri's concrete reference outcome for `unsupported_control`
/// cases so CLI runs verify Miri behaves as expected rather than masking an
/// unexpected abort/UB/return flip.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ExpectedMiriOutcome {
    Returned,
    Ub,
    AbnormalAbort,
    Panic,
    Unsupported,
}

impl ExpectedMiriOutcome {
    pub const fn matches_outcome(self, miri: &ObservedOutcome) -> bool {
        matches!(
            (self, miri),
            (Self::Returned, ObservedOutcome::Returned { .. })
                | (Self::Ub, ObservedOutcome::UndefinedBehavior { .. })
                | (Self::AbnormalAbort, ObservedOutcome::AbnormalAbort { .. })
                | (Self::Panic, ObservedOutcome::Panic { .. })
                | (Self::Unsupported, ObservedOutcome::Unsupported { .. })
        )
    }
}

/// Stage-1 multi-leg differential oracle verdict for a single litmus case.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Verdict {
    AgreeValue { value: MirValue },
    AgreeUndefinedBehavior,
    SoundConservativeAbstraction { miri: Box<ObservedOutcome>, lean_detail: String },
    UnsoundMissedFault { miri: Box<ObservedOutcome>, lean: Box<ObservedOutcome> },
    ValueMismatch { expected: Option<MirValue>, miri: MirValue, lean: Box<ObservedOutcome> },
    ConservativeRejection { detail: String },
    LegDivergence { detail: String },
}

impl Verdict {
    /// Whether this verdict is admitted by the Stage-1 oracle gate.
    pub const fn is_ok(&self) -> bool {
        matches!(
            self,
            Self::AgreeValue { .. }
                | Self::AgreeUndefinedBehavior
                | Self::SoundConservativeAbstraction { .. }
        )
    }

    pub const fn label(&self) -> &'static str {
        match self {
            Self::AgreeValue { .. } => "AgreeValue",
            Self::AgreeUndefinedBehavior => "AgreeUndefinedBehavior",
            Self::SoundConservativeAbstraction { .. } => "SoundConservativeAbstraction",
            Self::UnsoundMissedFault { .. } => "UnsoundMissedFault",
            Self::ValueMismatch { .. } => "ValueMismatch",
            Self::ConservativeRejection { .. } => "ConservativeRejection",
            Self::LegDivergence { .. } => "LegDivergence",
        }
    }
}

/// Compare all active oracle legs against a case's declared expectation.
///
/// Soundness invariants enforced unconditionally:
/// - Primary Miri-versus-Lean failures (`UnsoundMissedFault`, `ValueMismatch`,
///   `ConservativeRejection`, and reference `LegDivergence`) take precedence
///   over optional Leg 3 (`mir_eval`) comparisons so secondary Leg 3
///   disagreements never mask a missed UB/fault or value mismatch in Lean.
/// - Any `Returned` value from Lean when Miri observed `UndefinedBehavior`,
///   `AbnormalAbort`, or `Panic` is classified as
///   [`Verdict::UnsoundMissedFault`].
/// - Once Miri and Lean agree on an admissible primary verdict, any present
///   Leg 3 (`mir_eval`) tool error, fuel exhaustion, or outcome discrepancy
///   against Lean triggers [`Verdict::LegDivergence`].
/// - Step-time `Unsupported` from Lean is admitted as
///   [`Verdict::SoundConservativeAbstraction`] if and only if
///   `expected == Expectation::UnsupportedControl`, Miri completed cleanly
///   without a tooling error, fuel exhaustion, or init failure, and any
///   optional `expected_miri` pin matches; init-time `InitUnsupported` always
///   fails closed so `initStateBy` failures cannot satisfy
///   `unsupported_control`.
/// - When `expected == Expectation::Ub` and `miri_ub_contains` is supplied,
///   Miri's UB headline must contain that substring or the case fails closed
///   with [`Verdict::LegDivergence`].
pub fn evaluate_case(
    expected: Expectation,
    expected_return: Option<&MirValue>,
    miri_ub_contains: Option<&str>,
    expected_miri: Option<ExpectedMiriOutcome>,
    miri: &ObservedOutcome,
    lean: &ObservedOutcome,
    mir_eval: Option<&ObservedOutcome>,
) -> Verdict {
    if let Some(leg_err) = [miri, lean].into_iter().find_map(|o| match o {
        ObservedOutcome::ToolError { detail } => Some(format!("tool error: {detail}")),
        ObservedOutcome::OutOfFuel { detail } => Some(format!("out of fuel: {detail}")),
        _ => None,
    }) {
        return Verdict::LegDivergence { detail: leg_err };
    }

    let primary = match lean {
        ObservedOutcome::Returned { value: lean_val } => match miri {
            ObservedOutcome::UndefinedBehavior { .. }
            | ObservedOutcome::AbnormalAbort { .. }
            | ObservedOutcome::Panic { .. } => Verdict::UnsoundMissedFault {
                miri: Box::new(miri.clone()),
                lean: Box::new(lean.clone()),
            },
            ObservedOutcome::Returned { value: miri_val } => {
                if expected != Expectation::Pass {
                    Verdict::LegDivergence {
                        detail: format!(
                            "expected {expected:?} but both Miri and Lean returned {miri_val}"
                        ),
                    }
                } else if lean_val != miri_val {
                    Verdict::ValueMismatch {
                        expected: expected_return.cloned(),
                        miri: miri_val.clone(),
                        lean: Box::new(lean.clone()),
                    }
                } else if let Some(exp) = expected_return
                    && miri_val != exp
                {
                    Verdict::ValueMismatch {
                        expected: Some(exp.clone()),
                        miri: miri_val.clone(),
                        lean: Box::new(lean.clone()),
                    }
                } else {
                    Verdict::AgreeValue { value: miri_val.clone() }
                }
            }
            other => Verdict::LegDivergence {
                detail: format!("Miri reported {other:?} while Lean returned {lean_val}"),
            },
        },
        ObservedOutcome::UndefinedBehavior { detail: lean_detail } => match miri {
            ObservedOutcome::UndefinedBehavior { detail: miri_detail } => {
                if expected != Expectation::Ub {
                    Verdict::LegDivergence {
                        detail: format!(
                            "both legs hit UB ({lean_detail}) on non-UB case (expected {expected:?})"
                        ),
                    }
                } else if let Some(needle) = miri_ub_contains
                    && !miri_detail.contains(needle)
                {
                    Verdict::LegDivergence {
                        detail: format!(
                            "Miri UB headline {miri_detail:?} missed expected cause substring {needle:?}"
                        ),
                    }
                } else {
                    Verdict::AgreeUndefinedBehavior
                }
            }
            ObservedOutcome::Returned { value: miri_val } => Verdict::LegDivergence {
                detail: format!(
                    "false-positive UB in Lean ({lean_detail}) where Miri returned {miri_val}"
                ),
            },
            other => Verdict::LegDivergence {
                detail: format!("Lean reported UB ({lean_detail}) while Miri reported {other:?}"),
            },
        },
        ObservedOutcome::InitUnsupported { detail } => Verdict::LegDivergence {
            detail: format!(
                "Lean initStateBy rejected inputs before stepping (expected={expected:?}): {detail}"
            ),
        },
        ObservedOutcome::Unsupported { detail } => {
            if expected == Expectation::UnsupportedControl {
                match miri {
                    ObservedOutcome::Returned { .. }
                    | ObservedOutcome::UndefinedBehavior { .. }
                    | ObservedOutcome::AbnormalAbort { .. }
                    | ObservedOutcome::Panic { .. }
                    | ObservedOutcome::Unsupported { .. } => {
                        if let Some(pin) = expected_miri
                            && !pin.matches_outcome(miri)
                        {
                            Verdict::LegDivergence {
                                detail: format!(
                                    "expected Miri outcome {pin:?} on unsupported_control case, got {miri:?}"
                                ),
                            }
                        } else {
                            Verdict::SoundConservativeAbstraction {
                                miri: Box::new(miri.clone()),
                                lean_detail: detail.clone(),
                            }
                        }
                    }
                    other => Verdict::LegDivergence {
                        detail: format!("unexpected Miri state on unsupported control: {other:?}"),
                    },
                }
            } else {
                Verdict::ConservativeRejection {
                    detail: format!(
                        "disallowed step-time .unsupported rejection (expected={expected:?}): {detail}"
                    ),
                }
            }
        }
        ObservedOutcome::AbnormalAbort { detail } | ObservedOutcome::Panic { detail } => {
            Verdict::LegDivergence {
                detail: format!(
                    "unexpected unwind outcome (expected={expected:?}, lean={detail}, miri={miri:?})"
                ),
            }
        }
        other => {
            Verdict::LegDivergence { detail: format!("unexpected Lean outcome state: {other:?}") }
        }
    };

    if !primary.is_ok() {
        return primary;
    }

    if let Some(eval_outcome) = mir_eval {
        match eval_outcome {
            ObservedOutcome::ToolError { detail } => {
                return Verdict::LegDivergence { detail: format!("tool error: {detail}") };
            }
            ObservedOutcome::OutOfFuel { detail } => {
                return Verdict::LegDivergence { detail: format!("out of fuel: {detail}") };
            }
            _ if !outcomes_agree_mir(lean, eval_outcome) => {
                return Verdict::LegDivergence {
                    detail: format!(
                        "Leg 2 (Lean StepCore) and Leg 3 (anneal-mir-eval) disagreed: lean={lean:?}, mir_eval={eval_outcome:?}"
                    ),
                };
            }
            _ => {}
        }
    }

    primary
}

fn outcomes_agree_mir(lean: &ObservedOutcome, mir_eval: &ObservedOutcome) -> bool {
    match (lean, mir_eval) {
        (ObservedOutcome::Returned { value: a }, ObservedOutcome::Returned { value: b }) => a == b,
        (ObservedOutcome::UndefinedBehavior { .. }, ObservedOutcome::UndefinedBehavior { .. }) => {
            true
        }
        // `anneal-mir-eval` maps init unsupported to `FaultKind::Unsupported`;
        // keeping `InitUnsupported` distinct here prevents init rejection from
        // passing `evaluate_case` later (step 3 rejects it unconditionally).
        (ObservedOutcome::InitUnsupported { .. }, ObservedOutcome::Unsupported { .. })
        | (ObservedOutcome::Unsupported { .. }, ObservedOutcome::Unsupported { .. }) => true,
        (
            ObservedOutcome::AbnormalAbort { .. } | ObservedOutcome::Panic { .. },
            ObservedOutcome::AbnormalAbort { .. } | ObservedOutcome::Panic { .. },
        ) => true,
        _ => false,
    }
}
