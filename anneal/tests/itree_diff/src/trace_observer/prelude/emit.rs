// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Trace event emission and JSON rendering for the embedded `anneal_rt`
//! prelude.

/// Trace event emission, scheduled calls and aborts, JSON value rendering, and
/// the final trace payload (the end of `mod anneal_rt`).
macro_rules! anneal_rt_emit {
    () => {
        r#"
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
    };
}

pub(super) use anneal_rt_emit;
