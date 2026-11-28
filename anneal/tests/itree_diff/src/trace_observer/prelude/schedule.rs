// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Trace state and the environment action schedule for the embedded
//! `anneal_rt` prelude.

/// Environment actions, thread-local trace state, the action schedule, and
/// caller-frame checks.
macro_rules! anneal_rt_schedule {
    () => {
        r#"
    #[derive(Clone)]
    pub enum RtEnvAction {
        ReturnBytes(Vec<u8>),
        Unwind(String),
        Abort(String),
    }

    pub struct ScheduleDecodeFailed(pub String);

    #[repr(C)]
    #[derive(Clone, Copy)]
    pub struct RootCallerFrame {
        pub tag: u8,
        pub magic: u32,
        pub flag: bool,
        pub counter: u64,
    }

    impl TraceCapture for RootCallerFrame {
        fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
            let o0 = core::mem::offset_of!(RootCallerFrame, tag);
            self.tag.write_captured_bytes(&mut dst[o0..o0 + 1]);
            let o1 = core::mem::offset_of!(RootCallerFrame, magic);
            self.magic.write_captured_bytes(&mut dst[o1..o1 + 4]);
            let o2 = core::mem::offset_of!(RootCallerFrame, flag);
            self.flag.write_captured_bytes(&mut dst[o2..o2 + 1]);
            let o3 = core::mem::offset_of!(RootCallerFrame, counter);
            self.counter.write_captured_bytes(&mut dst[o3..o3 + 8]);
        }
        fn trace_repr(&self) -> String {
            format!("RootCallerFrame({},{},{},{})", self.tag, self.magic, self.flag, self.counter)
        }
    }

    pub fn format_opt_bytes(bytes: &[Option<u8>]) -> String {
        let mut s = String::from("[");
        for (i, b) in bytes.iter().enumerate() {
            if i > 0 {
                s.push(',');
            }
            match b {
                Some(v) => s.push_str(&v.to_string()),
                None => s.push_str("null"),
            }
        }
        s.push(']');
        s
    }

    pub fn escape_json(input: &str) -> String {
        let mut out = String::with_capacity(input.len() + 2);
        out.push('"');
        for ch in input.chars() {
            match ch {
                '"' => out.push_str("\\\""),
                '\\' => out.push_str("\\\\"),
                '\n' => out.push_str("\\n"),
                '\r' => out.push_str("\\r"),
                '\t' => out.push_str("\\t"),
                c if (c as u32) < 0x20 => {
                    out.push_str(&format!("\\u{:04x}", c as u32));
                }
                c => out.push(c),
            }
        }
        out.push('"');
        out
    }

    thread_local! {
        static EVENTS: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
        static LOCALS_OK: Cell<bool> = const { Cell::new(true) };
        static ALLOCS_OK: Cell<bool> = const { Cell::new(true) };
        static PADDING_OK: Cell<bool> = const { Cell::new(true) };
        static FRAME_VIOLATIONS: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
        static BOUNDARY_SLOTS: RefCell<Vec<Vec<Option<u8>>>> = const { RefCell::new(Vec::new()) };
        static PER_CALLEE_SCHED: RefCell<BTreeMap<String, VecDeque<RtEnvAction>>> = const { RefCell::new(BTreeMap::new()) };
        static GLOBAL_SCHED: RefCell<VecDeque<RtEnvAction>> = const { RefCell::new(VecDeque::new()) };
        static CALLER_FRAME_BASELINE: RefCell<Vec<Option<u8>>> = const { RefCell::new(Vec::new()) };
        static CALLER_FRAME_PTR: Cell<*const RootCallerFrame> = const { Cell::new(core::ptr::null()) };
        static WATCHED_ALLOC_BASELINE: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
        static WATCHED_ALLOC_PTR: Cell<*const u8> = const { Cell::new(core::ptr::null()) };
        static WATCHED_ALLOC_LEN: Cell<usize> = const { Cell::new(0) };
    }

    pub fn record_boundary_slot(bytes: Vec<Option<u8>>) {
        BOUNDARY_SLOTS.with(|b| b.borrow_mut().push(bytes));
    }

    pub fn record_post_return_slot(ret_bytes: Vec<Option<u8>>) {
        let mut slot = Vec::with_capacity(1 + ret_bytes.len());
        slot.push(Some(0x10));
        slot.extend(ret_bytes);
        record_boundary_slot(slot);
    }

    pub fn record_post_unwind_slot() {
        record_boundary_slot(vec![Some(0x20)]);
    }

    pub fn record_post_abort_slot() {
        record_boundary_slot(vec![Some(0x30)]);
    }

    pub fn push_callee_action(callee: &str, action: RtEnvAction) {
        PER_CALLEE_SCHED.with(|m| {
            m.borrow_mut().entry(callee.to_string()).or_default().push_back(action);
        });
    }

    pub fn push_global_action(action: RtEnvAction) {
        GLOBAL_SCHED.with(|g| g.borrow_mut().push_back(action));
    }

    pub fn pop_action(callee: &str) -> Option<RtEnvAction> {
        let specific = PER_CALLEE_SCHED.with(|m| {
            m.borrow_mut().get_mut(callee).and_then(VecDeque::pop_front)
        });
        if specific.is_some() {
            return specific;
        }
        GLOBAL_SCHED.with(|g| g.borrow_mut().pop_front())
    }

    pub fn remaining_schedule_count() -> usize {
        let per_callee: usize =
            PER_CALLEE_SCHED.with(|m| m.borrow().values().map(VecDeque::len).sum());
        let global = GLOBAL_SCHED.with(|g| g.borrow().len());
        per_callee + global
    }

    pub struct ScopedCallerWatchGuard {
        prev_frame_ptr: *const RootCallerFrame,
        prev_frame_baseline: Vec<Option<u8>>,
        prev_alloc_ptr: *const u8,
        prev_alloc_len: usize,
        prev_alloc_baseline: Vec<u8>,
    }

    impl ScopedCallerWatchGuard {
        /// Install provenance-preserving `*const` pointers to the caller's
        /// `RootCallerFrame` and watched byte buffer for the duration of the
        /// scope, restoring any enclosing caller watch state on drop.
        pub unsafe fn install(
            frame_ptr: *const RootCallerFrame,
            alloc_ptr: *const u8,
            alloc_len: usize,
        ) -> Self {
            let live_frame = unsafe { &*std::hint::black_box(frame_ptr) };
            let frame_baseline = capture_value_bytes(live_frame);
            let live_alloc =
                unsafe { core::slice::from_raw_parts(std::hint::black_box(alloc_ptr), alloc_len) };
            let prev_frame_ptr = CALLER_FRAME_PTR.with(|p| p.replace(frame_ptr));
            let prev_frame_baseline =
                CALLER_FRAME_BASELINE.with(|b| core::mem::replace(&mut *b.borrow_mut(), frame_baseline));
            let prev_alloc_ptr = WATCHED_ALLOC_PTR.with(|p| p.replace(alloc_ptr));
            let prev_alloc_len = WATCHED_ALLOC_LEN.with(|l| l.replace(alloc_len));
            let prev_alloc_baseline = WATCHED_ALLOC_BASELINE
                .with(|b| core::mem::replace(&mut *b.borrow_mut(), live_alloc.to_vec()));
            Self {
                prev_frame_ptr,
                prev_frame_baseline,
                prev_alloc_ptr,
                prev_alloc_len,
                prev_alloc_baseline,
            }
        }
    }

    impl Drop for ScopedCallerWatchGuard {
        fn drop(&mut self) {
            CALLER_FRAME_PTR.with(|p| p.set(self.prev_frame_ptr));
            WATCHED_ALLOC_PTR.with(|p| p.set(self.prev_alloc_ptr));
            WATCHED_ALLOC_LEN.with(|l| l.set(self.prev_alloc_len));
            CALLER_FRAME_BASELINE.with(|b| {
                *b.borrow_mut() = core::mem::take(&mut self.prev_frame_baseline);
            });
            WATCHED_ALLOC_BASELINE.with(|b| {
                *b.borrow_mut() = core::mem::take(&mut self.prev_alloc_baseline);
            });
        }
    }

    /// Read the live `RootCallerFrame` (`offset_of!`) and watched caller byte
    /// buffer through provenance-preserving `*const` pointers via `black_box`,
    /// recording any local, padding-mask, or allocation drift.
    pub fn check_and_emit_caller_frame(point: &str) {
        let frame_ptr = CALLER_FRAME_PTR.with(Cell::get);
        let alloc_ptr = WATCHED_ALLOC_PTR.with(Cell::get);
        let alloc_len = WATCHED_ALLOC_LEN.with(Cell::get);
        if frame_ptr.is_null() {
            return;
        }
        let before = CALLER_FRAME_BASELINE.with(|b| b.borrow().clone());
        let after = unsafe { capture_value_bytes(&*std::hint::black_box(frame_ptr)) };
        let len_ok = before.len() == after.len();
        let mut val_ok = len_ok;
        let mut pad_ok = len_ok;
        if len_ok {
            for (b, a) in before.iter().zip(after.iter()) {
                match (b, a) {
                    (None, None) => {}
                    (Some(x), Some(y)) => {
                        if x != y {
                            val_ok = false;
                        }
                    }
                    _ => {
                        pad_ok = false;
                    }
                }
            }
        }
        if !val_ok {
            LOCALS_OK.with(|c| c.set(false));
            FRAME_VIOLATIONS.with(|v| {
                v.borrow_mut().push(format!("caller local byte drift at {point}"));
            });
        }
        if !pad_ok {
            PADDING_OK.with(|c| c.set(false));
            FRAME_VIOLATIONS.with(|v| {
                v.borrow_mut().push(format!("padding mask violation at {point}"));
            });
        }

        let allocs_ok = if alloc_ptr.is_null() {
            true
        } else {
            let live_alloc =
                unsafe { core::slice::from_raw_parts(std::hint::black_box(alloc_ptr), alloc_len) };
            WATCHED_ALLOC_BASELINE.with(|b| b.borrow().as_slice() == live_alloc)
        };
        if !allocs_ok {
            ALLOCS_OK.with(|c| c.set(false));
            FRAME_VIOLATIONS.with(|v| {
                v.borrow_mut().push(format!("untouched caller allocation drift at {point}"));
            });
        }

        let locals_preserved = val_ok && pad_ok;
        let preserved = locals_preserved && allocs_ok;
        let ev = format!(
            "{{\"kind\":\"caller_frame_check\",\"point\":{},\"locals_preserved\":{locals_preserved},\"allocs_preserved\":{allocs_ok},\"preserved\":{preserved}}}",
            escape_json(point),
        );
        EVENTS.with(|e| e.borrow_mut().push(ev));
    }
"#
    };
}

pub(super) use anneal_rt_schedule;
