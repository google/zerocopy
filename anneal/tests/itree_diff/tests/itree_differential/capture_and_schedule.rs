// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests for padding-safe byte capture and traced external schedules.

use super::*;

pub(super) fn padding_safe_offset_of_capture_and_poisoned_padding() {
    let rec = TestPaddedRecord { tag: 0xAB, value: 0x1122_3344, flag: true };
    let captured = capture_value_bytes(&rec);
    assert_eq!(captured.len(), core::mem::size_of::<TestPaddedRecord>());
    assert_eq!(captured.len(), 12);
    assert_eq!(captured[0], Some(0xAB));
    assert_eq!(&captured[4..8], &[Some(0x44), Some(0x33), Some(0x22), Some(0x11)]);
    assert_eq!(captured[8], Some(1));
    assert_eq!(&captured[1..4], &[None, None, None]);
    assert_eq!(&captured[9..12], &[None, None, None]);

    // Poisoned-padding test: construct two instances backed by raw aligned
    // buffers whose padding slots hold 0xAA vs 0x55, and verify `TraceCapture`
    // never reads or leaks the poisoned padding bytes (`Pad` vs `Init(0)`).
    #[repr(C, align(4))]
    struct AlignedBuf([u8; 12]);
    let mut raw_a = AlignedBuf([0xAAu8; 12]);
    let mut raw_b = AlignedBuf([0x55u8; 12]);
    for buf in [&mut raw_a.0, &mut raw_b.0] {
        buf[0] = 0x00; // tag = 0 (must stay Init(0), distinct from Pad!)
        buf[4..8].copy_from_slice(&0x1122_3344u32.to_le_bytes());
        buf[8] = 1;
    }
    let ptr_a = raw_a.0.as_ptr().cast::<TestPaddedRecord>();
    let ptr_b = raw_b.0.as_ptr().cast::<TestPaddedRecord>();
    let masked_a = unsafe { capture_masked_bytes(&*ptr_a) };
    let masked_b = unsafe { capture_masked_bytes(&*ptr_b) };
    assert_eq!(masked_a, masked_b);
    assert_eq!(masked_a[0], MaskedByte::Init(0));
    assert_eq!(masked_a[1], MaskedByte::Pad);
    assert_eq!(masked_a[2], MaskedByte::Pad);
    assert_eq!(masked_a[3], MaskedByte::Pad);
    assert_eq!(masked_a[9], MaskedByte::Pad);

    let mask = capture_padding_mask(&rec);
    assert_eq!(
        mask,
        vec![true, false, false, false, true, true, true, true, true, false, false, false]
    );

    let raw = value_as_raw_bytes(&rec);
    assert_eq!(raw, vec![0xAB, 0, 0, 0, 0x44, 0x33, 0x22, 0x11, 1, 0, 0, 0]);

    let mut noisy = raw.clone();
    noisy[1] = 0xFF;
    noisy[2] = 0xEE;
    noisy[3] = 0xDD;
    noisy[9] = 0xCC;
    let decoded = TestPaddedRecord::from_schedule_bytes(&noisy).expect("valid padded decode");
    assert_eq!(decoded, rec);

    let mut bad_bool = raw.clone();
    bad_bool[8] = 2;
    assert!(matches!(
        TestPaddedRecord::from_schedule_bytes(&bad_bool),
        Err(ScheduleError::InvalidBitPattern { .. })
    ));
    assert!(matches!(
        TestPaddedRecord::from_schedule_bytes(&raw[..8]),
        Err(ScheduleError::PayloadSizeMismatch { expected: 12, actual: 8, .. })
    ));
    assert!(matches!(
        bool::from_schedule_bytes(&[2]),
        Err(ScheduleError::InvalidBitPattern { .. })
    ));
    assert!(matches!(
        char::from_schedule_bytes(&0xD800u32.to_le_bytes()),
        Err(ScheduleError::InvalidBitPattern { .. })
    ));
    assert_eq!(char::from_schedule_bytes(&('Z' as u32).to_le_bytes()).unwrap(), 'Z');
    assert!(matches!(
        NonZeroU32::from_schedule_bytes(&0u32.to_le_bytes()),
        Err(ScheduleError::InvalidBitPattern { .. })
    ));
    assert_eq!(NonZeroU32::from_schedule_bytes(&42u32.to_le_bytes()).unwrap().get(), 42);
    assert_eq!(TestOpCode::from_schedule_bytes(&[2]).unwrap(), TestOpCode::Beta);
    assert!(matches!(
        TestOpCode::from_schedule_bytes(&[5]),
        Err(ScheduleError::InvalidBitPattern { .. })
    ));
}

pub(super) fn traced_external_fn_schedule_return_unwind_abort_and_invalid_bytes() {
    // 1. Default body + scheduled ReturnBytes.
    let mut sched = EnvSchedule::default();
    sched
        .push_callee("sample_traced_callee", EnvAction::ReturnBytes(999u32.to_le_bytes().to_vec()));
    let (res, rec) = run_with_trace_recorder(sched, || {
        let a = sample_traced_callee(10, TestOpCode::Alpha);
        let b = sample_traced_callee(10, TestOpCode::Beta);
        a + b
    });
    assert_eq!(res, TraceRunDisposition::Returned(1019));
    let calls = rec.spine.erased_call_spine();
    assert_eq!(calls.len(), 4);
    assert!(
        matches!(&calls[0], ObservableEvent::CallEnter { callee, .. } if callee == "sample_traced_callee")
    );
    assert!(matches!(&calls[1], ObservableEvent::CallReturn { ret_repr, .. } if ret_repr == "999"));
    assert!(matches!(&calls[3], ObservableEvent::CallReturn { ret_repr, .. } if ret_repr == "20"));

    // 2. Scheduled Unwind.
    let mut unwind_sched = EnvSchedule::default();
    unwind_sched
        .push_callee("sample_traced_callee", EnvAction::Unwind { message: "boom".to_string() });
    let (res_u, rec_u) =
        run_with_trace_recorder(unwind_sched, || sample_traced_callee(5, TestOpCode::Gamma));
    assert_eq!(res_u, TraceRunDisposition::Unwound { message: "boom".to_string() });
    assert!(rec_u.spine.events.iter().any(|e| matches!(
        e,
        ObservableEvent::CallUnwind { callee, reason } if callee == "sample_traced_callee" && reason == "boom"
    )));

    // 3. Scheduled Abort.
    let mut abort_sched = EnvSchedule::default();
    abort_sched
        .push_callee("sample_traced_callee", EnvAction::Abort { reason: "fatal_stop".to_string() });
    let (res_a, rec_a) =
        run_with_trace_recorder(abort_sched, || sample_traced_callee(5, TestOpCode::Alpha));
    assert!(
        matches!(res_a, TraceRunDisposition::ScheduledAbort(ref p) if p.reason == "fatal_stop")
    );
    assert!(rec_a.spine.events.iter().any(|e| matches!(
        e,
        ObservableEvent::CallUnwind { reason, .. } if reason == "abort:fatal_stop"
    )));

    // 4. Invalid scheduled ReturnBytes MUST surface as InvalidSchedule, NEVER
    //    masquerading as a normal callee Unwound!
    let mut bad_sched = EnvSchedule::default();
    bad_sched.push_callee("sample_bool_callee", EnvAction::ReturnBytes(vec![2u8]));
    let (res_bad, rec_bad) = run_with_trace_recorder(bad_sched, || sample_bool_callee(7));
    assert!(matches!(res_bad, TraceRunDisposition::InvalidSchedule(_)), "got {res_bad:?}");
    assert!(rec_bad.schedule_error.is_some());

    // 5. Fallback body panics (`&'static str` and `String`) MUST dereference
    //    `Box<dyn Any + Send>` (`&*__payload`) and preserve exact panic text in
    //    both `ObservableEvent::CallUnwind` and `TraceRunDisposition::Unwound`.
    let (res_p0, rec_p0) =
        run_with_trace_recorder(EnvSchedule::default(), || sample_panicking_callee(0));
    assert_eq!(res_p0, TraceRunDisposition::Unwound { message: "static body panic".to_string() });
    assert!(rec_p0.spine.events.iter().any(|e| matches!(
        e,
        ObservableEvent::CallUnwind { callee, reason }
            if callee == "sample_panicking_callee" && reason == "static body panic"
    )));

    let (res_p1, rec_p1) =
        run_with_trace_recorder(EnvSchedule::default(), || sample_panicking_callee(42));
    assert_eq!(
        res_p1,
        TraceRunDisposition::Unwound { message: "formatted body panic 42".to_string() }
    );
    assert!(rec_p1.spine.events.iter().any(|e| matches!(
        e,
        ObservableEvent::CallUnwind { callee, reason }
            if callee == "sample_panicking_callee" && reason == "formatted body panic 42"
    )));
}
