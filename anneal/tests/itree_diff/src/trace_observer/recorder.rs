// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The thread-local trace recorder and the hooks that traced code calls.

use super::*;

/// Active trace recorder holding the observable spine, scheduled environment
/// actions, recorded schedule decode error (if any), and shadow provenance
/// registry.
#[derive(Clone, Debug, Default)]
pub struct TraceRecorder {
    pub spine: ObservableSpine,
    pub schedule: EnvSchedule,
    pub provenance: ShadowProvenanceTable,
    pub schedule_error: Option<(String, ScheduleError)>,
}

impl TraceRecorder {
    pub fn new(schedule: EnvSchedule) -> Self {
        Self {
            spine: ObservableSpine::default(),
            schedule,
            provenance: ShadowProvenanceTable::new(),
            schedule_error: None,
        }
    }

    pub fn record_branch(&mut self, block: u32, discr: impl Into<String>, target: u32) {
        self.spine.events.push(ObservableEvent::BranchTag { block, discr: discr.into(), target });
    }

    pub fn record_caller_frame_check(
        &mut self,
        point: impl Into<String>,
        locals_preserved: bool,
        allocs_preserved: bool,
    ) {
        self.spine.events.push(ObservableEvent::CallerFrameCheck {
            point: point.into(),
            locals_preserved,
            allocs_preserved,
            preserved: locals_preserved && allocs_preserved,
        });
    }
}

thread_local! {
    static ACTIVE_RECORDER: RefCell<Option<TraceRecorder>> = const { RefCell::new(None) };
}

/// Execute `f` with an installed thread-local [`TraceRecorder`], classifying
/// normal returns, panicking unwinds, scheduled aborts, and invalid schedule
/// bit-pattern errors into distinct [`TraceRunDisposition`] variants.
pub fn run_with_trace_recorder<R, F>(
    schedule: EnvSchedule,
    f: F,
) -> (TraceRunDisposition<R>, TraceRecorder)
where
    F: FnOnce() -> R,
{
    let prev = ACTIVE_RECORDER.with(|cell| cell.borrow_mut().replace(TraceRecorder::new(schedule)));
    let res = panic::catch_unwind(AssertUnwindSafe(f));
    let mut finished = ACTIVE_RECORDER
        .with(|cell| {
            let taken = cell.borrow_mut().take();
            if let Some(old) = prev {
                *cell.borrow_mut() = Some(old);
            }
            taken
        })
        .unwrap_or_default();
    let mut disposition = match res {
        Ok(val) => TraceRunDisposition::Returned(val),
        Err(payload) => {
            if let Some(abort) = payload.downcast_ref::<ScheduledAbortPayload>() {
                TraceRunDisposition::ScheduledAbort(abort.clone())
            } else if let Some(sched_err) = payload.downcast_ref::<ScheduleDecodeErrorPayload>() {
                TraceRunDisposition::InvalidSchedule(sched_err.clone())
            } else {
                TraceRunDisposition::Unwound { message: panic_payload_message(&*payload) }
            }
        }
    };
    let remaining = finished.schedule.remaining_count();
    if remaining > 0 {
        let err = ScheduleError::UnconsumedActions { remaining };
        finished.schedule_error = Some(("<unconsumed>".to_string(), err.clone()));
        disposition = TraceRunDisposition::InvalidSchedule(ScheduleDecodeErrorPayload {
            callee: "<unconsumed>".to_string(),
            error: err,
        });
    }
    (disposition, finished)
}

/// Mutate the active thread-local [`TraceRecorder`] if one is installed.
pub fn with_active_trace_recorder<R>(f: impl FnOnce(&mut TraceRecorder) -> R) -> Option<R> {
    ACTIVE_RECORDER.with(|cell| cell.borrow_mut().as_mut().map(f))
}

#[doc(hidden)]
pub fn record_call_enter(callee: &str, arg_bytes: Vec<Vec<Option<u8>>>, arg_reprs: Vec<String>) {
    let _ = with_active_trace_recorder(|rec| {
        rec.spine.events.push(ObservableEvent::CallEnter {
            callee: callee.to_string(),
            arg_bytes,
            arg_reprs,
        });
    });
}

#[doc(hidden)]
pub fn record_call_return(callee: &str, ret_bytes: Vec<Option<u8>>, ret_repr: String) {
    let _ = with_active_trace_recorder(|rec| {
        rec.spine.events.push(ObservableEvent::CallReturn {
            callee: callee.to_string(),
            ret_bytes,
            ret_repr,
        });
    });
}

#[doc(hidden)]
pub fn record_call_unwind(callee: &str, reason: &str) {
    let _ = with_active_trace_recorder(|rec| {
        rec.spine.events.push(ObservableEvent::CallUnwind {
            callee: callee.to_string(),
            reason: reason.to_string(),
        });
    });
}

#[doc(hidden)]
pub fn record_schedule_error(callee: &str, error: ScheduleError) {
    let _ = with_active_trace_recorder(|rec| {
        rec.schedule_error = Some((callee.to_string(), error));
    });
}

#[doc(hidden)]
pub fn pop_scheduled_action(callee: &str) -> Option<EnvAction> {
    with_active_trace_recorder(|rec| rec.schedule.pop_for(callee)).flatten()
}

/// Extract a human-readable string from a `catch_unwind` panic payload.
pub fn panic_payload_message(payload: &(dyn std::any::Any + Send)) -> String {
    if let Some(abort) = payload.downcast_ref::<ScheduledAbortPayload>() {
        return format!("abort:{}:{}", abort.callee, abort.reason);
    }
    if let Some(sched) = payload.downcast_ref::<ScheduleDecodeErrorPayload>() {
        return format!("schedule_error:{}:{}", sched.callee, sched.error);
    }
    if let Some(s) = payload.downcast_ref::<&str>() {
        (*s).to_string()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "non-string panic payload".to_string()
    }
}

#[cfg(test)]
mod tests {
    use std::panic::panic_any;

    use super::*;

    fn ab() -> ScheduledAbortPayload {
        ScheduledAbortPayload { callee: "c".into(), reason: "r".into() }
    }

    fn sd(c: &str, e: ScheduleError) -> ScheduleDecodeErrorPayload {
        ScheduleDecodeErrorPayload { callee: c.into(), error: e }
    }

    fn run_empty<R>(f: impl FnOnce() -> R) -> TraceRunDisposition<R> {
        run_with_trace_recorder(EnvSchedule::default(), f).0
    }

    #[test]
    fn hooks_frame_check_and_panic_payload_messages() {
        let u1 = ScheduleError::UnconsumedActions { remaining: 1 };
        record_call_enter("x", vec![], vec![]);
        record_call_return("x", vec![], "()".into());
        record_call_unwind("x", "u");
        record_schedule_error("x", u1.clone());
        assert!(pop_scheduled_action("x").is_none());

        let mut rec = TraceRecorder::new(EnvSchedule::default());
        rec.record_branch(1, "eq", 2);
        let (t, f) = (true, false);
        for (l, a, exp) in [(t, t, t), (t, f, f), (f, t, f)] {
            rec.record_caller_frame_check("p", l, a);
            let last = rec.spine.caller_frame_checks().pop().unwrap();
            assert_eq!(last, ("p".into(), l, a, exp));
        }
        assert_eq!(rec.spine.branch_tags(), vec![(1, "eq".into(), 2)]);

        let msg = panic_payload_message;
        let se = sd("k", u1.clone());
        assert_eq!(msg(&ab()), "abort:c:r");
        assert_eq!(msg(&se), format!("schedule_error:k:{u1}"));
        assert_eq!(msg(&"lit"), "lit");
        assert_eq!(msg(&String::from("own")), "own");
        assert_eq!(msg(&42u32), "non-string panic payload");
    }

    #[test]
    fn run_with_recorder_dispositions_nesting_and_unconsumed() {
        let mut sched = EnvSchedule::default();
        let act = EnvAction::ReturnBytes(vec![7]);
        sched.push_callee("outer", act.clone());
        let (disp, rec) = run_with_trace_recorder(sched, || {
            assert_eq!(run_empty(|| 9u8), TraceRunDisposition::Returned(9));
            assert_eq!(pop_scheduled_action("outer"), Some(act));
            record_call_enter("f", vec![], vec![]);
            record_call_return("f", vec![], "u8".into());
            record_call_unwind("f", "p");
            let e = ScheduleError::UnconsumedActions { remaining: 3 };
            record_schedule_error("f", e);
            11u8
        });
        assert_eq!(disp, TraceRunDisposition::Returned(11));
        assert_eq!(rec.spine.events.len(), 3);
        assert!(rec.schedule_error.is_some());

        let d_ab = run_empty(|| panic_any(ab()));
        assert_eq!(d_ab, TraceRunDisposition::ScheduledAbort(ab()));
        let se = sd("k", ScheduleError::UnconsumedActions { remaining: 2 });
        let d_se = run_empty(|| panic_any(se.clone()));
        assert_eq!(d_se, TraceRunDisposition::InvalidSchedule(se));

        let uw = |m: &str| TraceRunDisposition::Unwound { message: m.into() };
        assert_eq!(run_empty(|| panic_any("str")), uw("str"));
        assert_eq!(run_empty(|| panic_any(String::from("own"))), uw("own"));
        let u42 = run_empty(|| panic_any(42u32));
        assert_eq!(u42, uw("non-string panic payload"));

        let mut rem = EnvSchedule::default();
        rem.push_global(EnvAction::ReturnBytes(vec![1]));
        let (rd, rrec) = run_with_trace_recorder(rem, || ());
        let uerr = ScheduleError::UnconsumedActions { remaining: 1 };
        let exp = sd("<unconsumed>", uerr.clone());
        assert_eq!(rd, TraceRunDisposition::InvalidSchedule(exp));
        assert_eq!(rrec.schedule_error, Some(("<unconsumed>".into(), uerr)));
    }
}
