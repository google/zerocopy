// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The `anneal_rt` prelude embedded in standalone `rustc` and Miri
//! harnesses, and the JSON line prefixes it emits.

/// Prefix emitted right before invoking the subject entry function so Miri UB
/// runs still authenticate evaluated entry argument `boundary_slots`.
pub const PRE_ENTRY_JSON_PREFIX: &str = "ANNEAL_ITREE_PRE_ENTRY:";

/// Prefix emitted immediately before `std::process::abort()` when a scheduled
/// `EnvAction::Abort` fires inside a standalone `rustc` or `miri` harness.
pub const PRE_ABORT_JSON_PREFIX: &str = "ANNEAL_ITREE_PRE_ABORT:";

/// Render a self-contained, zero-dependency, Miri-clean Rust prelude module
/// (`mod anneal_rt`) embedded in standalone `rustc` and `miri` execution
/// harnesses so host binaries and Miri emit structured observable traces,
/// dynamic padding-mask checks, `EnvSchedule` actions (`ReturnBytes`, `Unwind`,
/// and real `std::process::abort()`), and boundary byte snapshots without
/// external crate dependencies.
pub fn render_embedded_trace_prelude() -> &'static str {
    r#"
#[allow(dead_code)]
mod anneal_rt {
    use std::cell::{Cell, RefCell};
    use std::collections::{BTreeMap, VecDeque};
    use std::io::Write as _;

    pub trait TraceCapture {
        fn write_captured_bytes(&self, dst: &mut [Option<u8>]);
        fn trace_repr(&self) -> String;
    }

    pub trait FromScheduleBytes: Sized {
        fn from_schedule_bytes(bytes: &[u8]) -> Result<Self, String>;
    }

    pub fn capture_value_bytes<T: TraceCapture + ?Sized>(val: &T) -> Vec<Option<u8>> {
        let mut dst = vec![None; core::mem::size_of_val(val)];
        val.write_captured_bytes(&mut dst);
        dst
    }

    fn write_le(dst: &mut [Option<u8>], bytes: &[u8]) {
        for (slot, &b) in dst.iter_mut().zip(bytes.iter()) {
            *slot = Some(b);
        }
    }

    impl TraceCapture for () {
        fn write_captured_bytes(&self, _dst: &mut [Option<u8>]) {}
        fn trace_repr(&self) -> String { "()".to_string() }
    }

    impl FromScheduleBytes for () {
        fn from_schedule_bytes(bytes: &[u8]) -> Result<Self, String> {
            if bytes.is_empty() { Ok(()) } else { Err(format!("expected 0 bytes for (), got {}", bytes.len())) }
        }
    }

    impl TraceCapture for bool {
        fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
            if let Some(slot) = dst.first_mut() {
                *slot = Some(u8::from(*self));
            }
        }
        fn trace_repr(&self) -> String {
            if *self { "true".to_string() } else { "false".to_string() }
        }
    }

    impl FromScheduleBytes for bool {
        fn from_schedule_bytes(bytes: &[u8]) -> Result<Self, String> {
            if bytes.len() != 1 {
                return Err(format!("expected 1 byte for bool, got {}", bytes.len()));
            }
            match bytes[0] {
                0 => Ok(false),
                1 => Ok(true),
                b => Err(format!("invalid bool bit pattern {b:#04x}")),
            }
        }
    }

    impl TraceCapture for char {
        fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
            write_le(dst, &(*self as u32).to_le_bytes());
        }
        fn trace_repr(&self) -> String {
            format!("char({})", *self as u32)
        }
    }

    impl FromScheduleBytes for char {
        fn from_schedule_bytes(bytes: &[u8]) -> Result<Self, String> {
            if bytes.len() != 4 {
                return Err(format!("expected 4 bytes for char, got {}", bytes.len()));
            }
            let raw = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
            char::from_u32(raw).ok_or_else(|| format!("invalid Unicode scalar {raw:#010x}"))
        }
    }

    impl TraceCapture for core::cmp::Ordering {
        fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
            let b: i8 = match self {
                core::cmp::Ordering::Less => -1,
                core::cmp::Ordering::Equal => 0,
                core::cmp::Ordering::Greater => 1,
            };
            write_le(dst, &b.to_le_bytes());
        }
        fn trace_repr(&self) -> String {
            match self {
                core::cmp::Ordering::Less => "Less".to_string(),
                core::cmp::Ordering::Equal => "Equal".to_string(),
                core::cmp::Ordering::Greater => "Greater".to_string(),
            }
        }
    }

    impl FromScheduleBytes for core::cmp::Ordering {
        fn from_schedule_bytes(bytes: &[u8]) -> Result<Self, String> {
            if bytes.len() != 1 {
                return Err(format!("expected 1 byte for Ordering, got {}", bytes.len()));
            }
            match bytes[0] as i8 {
                -1 => Ok(core::cmp::Ordering::Less),
                0 => Ok(core::cmp::Ordering::Equal),
                1 => Ok(core::cmp::Ordering::Greater),
                b => Err(format!("invalid Ordering discriminant {b}")),
            }
        }
    }

    macro_rules! impl_num_capture {
        ($($t:ty),*) => {
            $(
                impl TraceCapture for $t {
                    fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
                        write_le(dst, &self.to_le_bytes());
                    }
                    fn trace_repr(&self) -> String {
                        format!("{self}")
                    }
                }

                impl FromScheduleBytes for $t {
                    fn from_schedule_bytes(bytes: &[u8]) -> Result<Self, String> {
                        const N: usize = core::mem::size_of::<$t>();
                        if bytes.len() != N {
                            return Err(format!("expected {N} bytes for {}, got {}", stringify!($t), bytes.len()));
                        }
                        let mut arr = [0u8; N];
                        arr.copy_from_slice(bytes);
                        Ok(<$t>::from_le_bytes(arr))
                    }
                }
            )*
        };
    }

    impl_num_capture!(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize);

    impl<T> TraceCapture for &T {
        fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
            write_le(dst, &core::ptr::from_ref::<T>(*self).addr().to_le_bytes());
        }
        fn trace_repr(&self) -> String {
            format!("ptr({:#x})", core::ptr::from_ref::<T>(*self).addr())
        }
    }

    impl<T> TraceCapture for *const T {
        fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
            write_le(dst, &(*self).addr().to_le_bytes());
        }
        fn trace_repr(&self) -> String {
            format!("ptr({:#x})", (*self).addr())
        }
    }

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

    pub fn reset_schedules() {
        PER_CALLEE_SCHED.with(|m| m.borrow_mut().clear());
        GLOBAL_SCHED.with(|g| g.borrow_mut().clear());
    }

    pub fn reset_trace_observer() {
        EVENTS.with(|e| e.borrow_mut().clear());
        LOCALS_OK.with(|c| c.set(true));
        ALLOCS_OK.with(|c| c.set(true));
        PADDING_OK.with(|c| c.set(true));
        FRAME_VIOLATIONS.with(|v| v.borrow_mut().clear());
        BOUNDARY_SLOTS.with(|b| b.borrow_mut().clear());
        CALLER_FRAME_BASELINE.with(|b| b.borrow_mut().clear());
        CALLER_FRAME_PTR.with(|p| p.set(core::ptr::null()));
        WATCHED_ALLOC_BASELINE.with(|b| b.borrow_mut().clear());
        WATCHED_ALLOC_PTR.with(|p| p.set(core::ptr::null()));
        WATCHED_ALLOC_LEN.with(|l| l.set(0));
    }

    pub fn current_boundary_slots_json() -> String {
        let slots = BOUNDARY_SLOTS.with(|b| {
            b.borrow().iter().map(|s| format_opt_bytes(s)).collect::<Vec<_>>().join(",")
        });
        format!("[{slots}]")
    }

    pub fn current_events_json() -> String {
        let events = EVENTS.with(|e| e.borrow().join(","));
        format!("[{events}]")
    }

    pub fn current_caller_frame_preserved() -> bool {
        LOCALS_OK.with(Cell::get) && ALLOCS_OK.with(Cell::get) && PADDING_OK.with(Cell::get)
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

    pub fn emit_call_enter(callee: &str, arg_bytes: &[Vec<Option<u8>>], arg_reprs: &[String]) {
        let ab: Vec<String> = arg_bytes.iter().map(|v| format_opt_bytes(v)).collect();
        let ar: Vec<String> = arg_reprs.iter().map(|s| escape_json(s)).collect();
        let ev = format!(
            "{{\"kind\":\"call_enter\",\"callee\":{},\"arg_bytes\":[{}],\"arg_reprs\":[{}]}}",
            escape_json(callee),
            ab.join(","),
            ar.join(",")
        );
        EVENTS.with(|e| e.borrow_mut().push(ev));
    }

    pub fn emit_call_return(callee: &str, ret_bytes: &[Option<u8>], ret_repr: &str) {
        let ev = format!(
            "{{\"kind\":\"call_return\",\"callee\":{},\"ret_bytes\":{},\"ret_repr\":{}}}",
            escape_json(callee),
            format_opt_bytes(ret_bytes),
            escape_json(ret_repr)
        );
        EVENTS.with(|e| e.borrow_mut().push(ev));
        check_and_emit_caller_frame(&format!("{callee}:return"));
    }

    pub fn emit_call_unwind(callee: &str, reason: &str) {
        let ev = format!(
            "{{\"kind\":\"call_unwind\",\"callee\":{},\"reason\":{}}}",
            escape_json(callee),
            escape_json(reason)
        );
        EVENTS.with(|e| e.borrow_mut().push(ev));
        if !reason.starts_with("abort:") {
            check_and_emit_caller_frame(&format!("{callee}:unwind"));
        }
    }

    pub fn emit_branch(block: u32, discr: &str, target: u32) {
        let ev = format!(
            "{{\"kind\":\"branch_tag\",\"block\":{block},\"discr\":{},\"target\":{target}}}",
            escape_json(discr)
        );
        EVENTS.with(|e| e.borrow_mut().push(ev));
    }

    pub fn trigger_scheduled_abort(callee: &str, reason: &str) -> ! {
        emit_call_unwind(callee, &format!("abort:{reason}"));
        record_post_abort_slot();
        let payload = render_trace_payload_json("aborted", "null", &format!("abort:{reason}"));
        println!("ANNEAL_ITREE_PRE_ABORT:{payload}");
        let _ = std::io::stdout().flush();
        std::process::abort()
    }

    pub fn handle_scheduled_call<R, F>(
        callee: &str,
        arg_bytes: Vec<Vec<Option<u8>>>,
        arg_reprs: Vec<String>,
        fallback: F,
    ) -> R
    where
        R: TraceCapture + FromScheduleBytes,
        F: FnOnce() -> R,
    {
        emit_call_enter(callee, &arg_bytes, &arg_reprs);
        if let Some(action) = pop_action(callee) {
            match action {
                RtEnvAction::ReturnBytes(raw) => match R::from_schedule_bytes(&raw) {
                    Ok(val) => {
                        let rb = capture_value_bytes(&val);
                        let rr = val.trace_repr();
                        emit_call_return(callee, &rb, &rr);
                        return val;
                    }
                    Err(err) => {
                        std::panic::panic_any(ScheduleDecodeFailed(format!(
                            "callee `{callee}` scheduled ReturnBytes invalid: {err}"
                        )));
                    }
                },
                RtEnvAction::Unwind(msg) => {
                    emit_call_unwind(callee, &msg);
                    panic!("{msg}");
                }
                RtEnvAction::Abort(reason) => {
                    trigger_scheduled_abort(callee, &reason);
                }
            }
        }
        let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(fallback));
        match out {
            Ok(val) => {
                let rb = capture_value_bytes(&val);
                let rr = val.trace_repr();
                emit_call_return(callee, &rb, &rr);
                val
            }
            Err(payload) => {
                if payload.is::<ScheduleDecodeFailed>() {
                    std::panic::resume_unwind(payload);
                }
                let msg = if let Some(s) = payload.downcast_ref::<&str>() {
                    (*s).to_string()
                } else if let Some(s) = payload.downcast_ref::<String>() {
                    s.clone()
                } else {
                    "panic".to_string()
                };
                emit_call_unwind(callee, &msg);
                std::panic::resume_unwind(payload)
            }
        }
    }

    pub fn json_scalar(kind_id: &str, bits: u128) -> String {
        format!("{{\"kind\":\"scalar\",\"kind_id\":\"{kind_id}\",\"bits\":\"{bits}\"}}")
    }

    pub fn json_bool(v: bool) -> String {
        format!("{{\"kind\":\"bool\",\"value\":{v}}}")
    }

    pub fn json_char(c: char) -> String {
        format!("{{\"kind\":\"char\",\"scalar\":{}}}", c as u32)
    }

    pub fn json_ordering(o: core::cmp::Ordering) -> String {
        let s = match o {
            core::cmp::Ordering::Less => "less",
            core::cmp::Ordering::Equal => "equal",
            core::cmp::Ordering::Greater => "greater",
        };
        format!("{{\"kind\":\"ordering\",\"value\":\"{s}\"}}")
    }

    pub fn json_unit() -> String {
        "{\"kind\":\"unit\"}".to_string()
    }

    pub fn json_padded<T: TraceCapture + ?Sized>(type_name: &str, val: &T) -> String {
        format!(
            "{{\"kind\":\"padded_bytes\",\"type_name\":{},\"bytes\":{}}}",
            escape_json(type_name),
            format_opt_bytes(&capture_value_bytes(val)),
        )
    }

    pub fn render_trace_payload_json(outcome_kind: &str, ret_json: &str, detail: &str) -> String {
        let rem = remaining_schedule_count();
        let (effective_kind, effective_ret, effective_detail) = if rem > 0 {
            (
                "unconsumed_schedule",
                "null",
                format!("{rem} scheduled EnvAction(s) remained unconsumed at termination"),
            )
        } else {
            (outcome_kind, ret_json, detail.to_string())
        };
        let events = EVENTS.with(|e| e.borrow().join(","));
        let violations = FRAME_VIOLATIONS.with(|v| {
            v.borrow().iter().map(|s| escape_json(s)).collect::<Vec<_>>().join(",")
        });
        let locals_ok = LOCALS_OK.with(Cell::get);
        let allocs_ok = ALLOCS_OK.with(Cell::get);
        let padding_ok = PADDING_OK.with(Cell::get);
        let slots = BOUNDARY_SLOTS.with(|b| {
            b.borrow().iter().map(|s| format_opt_bytes(s)).collect::<Vec<_>>().join(",")
        });
        format!(
            "{{\"outcome_kind\":{},\"ret\":{},\"detail\":{},\"boundary_slots\":[{slots}],\"caller_locals_preserved\":{locals_ok},\"untouched_alloc_bytes_preserved\":{allocs_ok},\"padding_mask_respected\":{padding_ok},\"violations\":[{violations}],\"events\":[{events}]}}",
            escape_json(effective_kind),
            effective_ret,
            escape_json(&effective_detail),
        )
    }

    pub fn emit_pre_entry_slots() {
        let slots = BOUNDARY_SLOTS.with(|b| {
            b.borrow().iter().map(|s| format_opt_bytes(s)).collect::<Vec<_>>().join(",")
        });
        println!("ANNEAL_ITREE_PRE_ENTRY:{{\"boundary_slots\":[{slots}]}}");
        let _ = std::io::stdout().flush();
    }

    pub fn finish_json(outcome_kind: &str, ret_json: &str, detail: &str) {
        let payload = render_trace_payload_json(outcome_kind, ret_json, detail);
        println!("ANNEAL_ITREE_TRACE_JSON:{payload}");
    }
}
"#
}
