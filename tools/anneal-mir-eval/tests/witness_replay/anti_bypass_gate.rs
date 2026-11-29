// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure in-memory anti-bypass gate tests for Miri witness replay.

use super::*;

fn synthetic_ce(witness_class: Option<WitnessClass>, witness_note: Option<&str>) -> Counterexample {
    Counterexample {
        args: Vec::new(),
        caller_mem: CallerMemory::default(),
        witness_class,
        witness_note: witness_note.map(str::to_owned),
        fault_location: None,
        trace: StepTrace {
            body_id: 0,
            identity: "test::synthetic".into(),
            steps_executed: 1,
            fuel_limit: 16,
            outcome: Outcome::Fault(FaultDetail::undefined("synthetic")),
            events: Vec::new(),
            final_state: None,
        },
    }
}

pub(super) fn anti_bypass_gate_never_promotes_model_only_or_unclassified_witnesses() {
    // Unclassified `FaultDetail::undefined(...)` fails closed to
    // `ModelOnlyUnreplayed` (never silently classified as `ReplayableMiriUb`).
    let unclassified_fault = FaultDetail::undefined("legacy unclassified UB");
    assert_eq!(unclassified_fault.witness_class(), Some(WitnessClass::ModelOnlyUnreplayed));
    assert!(unclassified_fault.model_only_note().is_some());

    // Non-UB faults (`Unsupported`) carry no UB witness class.
    assert_eq!(FaultDetail::unsupported("unsupported op").witness_class(), None);

    // Every `ModelOnlyUnreplayed` `UbClass` carries a non-empty explanation.
    let model_only_classes = [
        UbClass::ZeroOffsetDeadOrOobPtr,
        UbClass::ZstNullRawPtrDeref,
        UbClass::ZstProvenanceDeadOrOob,
        UbClass::ZstMutRefImmutableAlloc,
        UbClass::RefPointeeUninitOrInvalid,
        UbClass::MoveDeinitLocalRead,
        UbClass::CheckPtrAssertOnly,
        UbClass::ZstStackRefEscape,
        UbClass::SymbolicAllocAlignment,
        UbClass::ConservativeOverlappingAssignCopy,
        UbClass::ZstOptionNonePayloadRead,
        UbClass::DivergingCallReturned,
        UbClass::EntryInvalidRefArg,
        UbClass::SyntheticInvalidConstOrSwitch,
    ];
    for cls in model_only_classes {
        assert_eq!(cls.witness_class(), WitnessClass::ModelOnlyUnreplayed, "{cls:?}");
        assert!(
            cls.model_only_note().is_some_and(|n| !n.is_empty()),
            "missing model-only note for {cls:?}"
        );
    }

    // `gate_witness_replay` MUST return `ModelOnlyUnreplayed` without invoking
    // the Miri runner when the witness is `ModelOnlyUnreplayed` or `None`.
    let model_ce = synthetic_ce(
        Some(WitnessClass::ModelOnlyUnreplayed),
        Some("conservative zero-offset check"),
    );
    assert_eq!(
        gate_witness_replay(&model_ce, || panic!("runner must not execute for model-only class")),
        ReplayVerdict::ModelOnlyUnreplayed { note: "conservative zero-offset check".into() }
    );

    let none_ce = synthetic_ce(None, None);
    assert!(matches!(
        gate_witness_replay(&none_ce, || panic!("runner must not execute for unclassified class")),
        ReplayVerdict::ModelOnlyUnreplayed { .. }
    ));
}

pub(super) fn anti_bypass_gate_rejects_compile_errors_panics_and_zero_exit() {
    let replayable_ce = synthetic_ce(Some(WitnessClass::ReplayableMiriUb), None);

    // 1. Exit 0 MUST fail the gate (`ReplayFailed`), never confirm UB.
    assert!(matches!(
        gate_witness_replay(&replayable_ce, || Ok((Some(0), String::new()))),
        ReplayVerdict::ReplayFailed { .. }
    ));

    // 2. Compile error (`error[E0425]` or syntax `could not compile`) MUST fail
    //    the gate.
    assert!(matches!(
        gate_witness_replay(&replayable_ce, || Ok((
            Some(101),
            "error[E0425]: cannot find value `bogus`\nerror: could not compile `replay`".into(),
        ))),
        ReplayVerdict::ReplayFailed { .. }
    ));
    assert!(matches!(
        gate_witness_replay(&replayable_ce, || Ok((
            Some(101),
            "error: expected item, found `}`\nerror: could not compile `replay`".into(),
        ))),
        ReplayVerdict::ReplayFailed { .. }
    ));

    // 3. Ordinary panic MUST fail the gate.
    assert!(matches!(
        gate_witness_replay(&replayable_ce, || Ok((
            Some(101),
            "thread 'main' panicked at src/main.rs:2:5:\nindex out of bounds".into(),
        ))),
        ReplayVerdict::ReplayFailed { .. }
    ));

    // 4. Unrecognized non-zero exit MUST fail the gate.
    assert!(matches!(
        gate_witness_replay(&replayable_ce, || Ok((Some(1), "unexpected crash".into()))),
        ReplayVerdict::ReplayFailed { .. }
    ));

    // 5. Genuine Miri language UB diagnostic confirms UB.
    assert!(matches!(
        gate_witness_replay(&replayable_ce, || Ok((
            Some(1),
            "error: Undefined Behavior: dereferencing pointer failed: null pointer".into(),
        ))),
        ReplayVerdict::ConfirmedMiriUb { .. }
    ));

    // 6. Genuine Miri library UB precondition diagnostic confirms UB.
    assert!(matches!(
        gate_witness_replay(&replayable_ce, || Ok((
            Some(1),
            "fatal runtime error: unsafe precondition(s) violated: slice::get_unchecked\n\
             This indicates a bug in the program. This Undefined Behavior check is optional."
                .into(),
        ))),
        ReplayVerdict::ConfirmedMiriUb { .. }
    ));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn synthetic_ce_populates_all_counterexample_and_trace_fields() {
        let ce = synthetic_ce(Some(WitnessClass::ReplayableMiriUb), Some("custom note"));
        assert!(ce.args.is_empty());
        assert_eq!(ce.caller_mem, CallerMemory::default());
        assert_eq!(ce.witness_class, Some(WitnessClass::ReplayableMiriUb));
        assert_eq!(ce.witness_note.as_deref(), Some("custom note"));
        assert!(ce.fault_location.is_none());
        assert_eq!(ce.trace.body_id, 0);
        assert_eq!(ce.trace.identity, "test::synthetic");
        assert_eq!(ce.trace.steps_executed, 1);
        assert_eq!(ce.trace.fuel_limit, 16);
        assert_eq!(ce.trace.outcome, Outcome::Fault(FaultDetail::undefined("synthetic")));
        assert!(ce.trace.events.is_empty());
        assert!(ce.trace.final_state.is_none());

        let bare = synthetic_ce(None, None);
        assert!(bare.witness_class.is_none());
        assert!(bare.witness_note.is_none());
    }

    #[test]
    fn anti_bypass_gate_boundary_cases_reject_runner_errors_signals_and_zero_exit_ub() {
        let model_no_note = synthetic_ce(Some(WitnessClass::ModelOnlyUnreplayed), None);
        assert_eq!(
            gate_witness_replay(&model_no_note, || panic!("runner must not execute")),
            ReplayVerdict::ModelOnlyUnreplayed { note: "conservative model-only UB class".into() }
        );

        let replayable = synthetic_ce(Some(WitnessClass::ReplayableMiriUb), None);
        assert_eq!(
            gate_witness_replay(&replayable, || Err("spawn failed".into())),
            ReplayVerdict::ReplayFailed { reason: "spawn failed".into() }
        );
        assert!(matches!(
            gate_witness_replay(&replayable, || Ok((None, "killed by signal".into()))),
            ReplayVerdict::ReplayFailed { .. }
        ));
        assert!(matches!(
            gate_witness_replay(&replayable, || Ok((
                Some(0),
                "error: Undefined Behavior: fake message with zero exit".into(),
            ))),
            ReplayVerdict::ReplayFailed { .. }
        ));
    }
}
