// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Rendering of the standalone Rust harness that `rustc` and `miri` run.

use super::*;

fn render_rt_env_action(action: &EnvAction) -> String {
    match action {
        EnvAction::ReturnBytes(bytes) => {
            let elems: Vec<String> = bytes.iter().map(|b| format!("{b}u8")).collect();
            format!("anneal_rt::RtEnvAction::ReturnBytes(vec![{}])", elems.join(", "))
        }
        EnvAction::Unwind { message } => {
            format!("anneal_rt::RtEnvAction::Unwind({message:?}.to_string())")
        }
        EnvAction::Abort { reason } => {
            format!("anneal_rt::RtEnvAction::Abort({reason:?}.to_string())")
        }
    }
}

/// Render a self-contained Rust executable harness for `rustc` (`-O0`/`-O2`)
/// and `miri` that installs `case.env_schedule`, captures runtime entry
/// argument bytes into `boundary_slots`, materializes a `#[repr(C)]` padded
/// caller stack frame via `core::hint::black_box`, catches unwinds vs invalid
/// schedule bit patterns cleanly, and prints one `ANNEAL_ITREE_TRACE_JSON:`
/// line (or `ANNEAL_ITREE_PRE_ABORT:` right before `std::process::abort()`).
pub fn render_standalone_rust_harness(case: &TraceTestCase) -> String {
    let source = case.traced_rust_source.as_deref().unwrap_or(&case.pure_rust_source);
    let mut crate_attrs = Vec::new();
    let mut body_lines = Vec::new();
    for line in source.lines() {
        let trimmed = line.trim();
        if trimmed == "#![no_std]" || trimmed.starts_with("#![cfg_attr(") {
            continue;
        }
        if trimmed.starts_with("#![") {
            crate_attrs.push(line.to_owned());
        } else {
            body_lines.push(line.to_owned());
        }
    }

    let mut out = String::new();
    for attr in &crate_attrs {
        out.push_str(attr);
        out.push('\n');
    }
    out.push_str(render_embedded_trace_prelude());
    out.push_str(
        "\n#[allow(dead_code, unused_variables, unused_imports, clippy::all)]\nmod subject {\n",
    );
    out.push_str("    use crate::anneal_rt;\n");
    for line in &body_lines {
        out.push_str("    ");
        out.push_str(line);
        out.push('\n');
    }
    out.push_str("}\n\n");

    let mut sched_setup = String::new();
    for (callee, queue) in &case.env_schedule.per_callee {
        for act in queue {
            let rendered = render_rt_env_action(act);
            let _ =
                writeln!(sched_setup, "    anneal_rt::push_callee_action({callee:?}, {rendered});");
        }
    }
    for act in &case.env_schedule.global {
        let rendered = render_rt_env_action(act);
        let _ = writeln!(sched_setup, "    anneal_rt::push_global_action({rendered});");
    }

    let mut arg_bindings = String::new();
    let mut arg_vars = Vec::with_capacity(case.rust_arg_exprs.len());
    for (idx, expr) in case.rust_arg_exprs.iter().enumerate() {
        let var = format!("__arg_{idx}");
        let _ = writeln!(arg_bindings, "    let {var} = {expr};");
        let _ = writeln!(
            arg_bindings,
            "    anneal_rt::record_boundary_slot(anneal_rt::capture_value_bytes(&{var}));"
        );
        arg_vars.push(var);
    }

    let arg_list = arg_vars.join(", ");
    let ret_json_expr = case.ret_shape.render_rust_to_json_expr("ret");
    let ret_bytes_expr = case.ret_shape.render_rust_ret_bytes_expr("ret");

    let _ = writeln!(
        out,
        r#"fn main() {{
{sched_setup}{arg_bindings}    anneal_rt::emit_pre_entry_slots();
    let root_frame = std::hint::black_box(anneal_rt::RootCallerFrame {{
        tag: 0x5Au8,
        magic: 0xDEAD_BEEFu32,
        flag: true,
        counter: 0xCAFE_BABE_1234_5678u64,
    }});
    let watched_alloc: [u8; 16] = std::hint::black_box([
        0xA5u8, 0x5A, 0xC3, 0x3C, 0x0F, 0xF0, 0x12, 0x34,
        0x56, 0x78, 0x9A, 0xBC, 0xDE, 0xF0, 0x11, 0x22,
    ]);
    let _caller_watch_guard = unsafe {{
        anneal_rt::ScopedCallerWatchGuard::install(
            core::ptr::from_ref(&root_frame),
            watched_alloc.as_ptr(),
            watched_alloc.len(),
        )
    }};

    let call_res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {{
        #[allow(unused_unsafe)]
        unsafe {{ subject::{entry}({arg_list}) }}
    }}));

    match call_res {{
        Ok(ret) => {{
            anneal_rt::check_and_emit_caller_frame("root_exit");
            anneal_rt::record_post_return_slot({ret_bytes_expr});
            let ret_json = {ret_json_expr};
            anneal_rt::finish_json("returned", &ret_json, "");
        }}
        Err(payload) => {{
            if let Some(sched_err) = payload.downcast_ref::<anneal_rt::ScheduleDecodeFailed>() {{
                anneal_rt::finish_json("fault_ub", "null", &sched_err.0);
                return;
            }}
            anneal_rt::check_and_emit_caller_frame("root_exit");
            anneal_rt::record_post_unwind_slot();
            let msg = if let Some(s) = payload.downcast_ref::<&str>() {{
                (*s).to_string()
            }} else if let Some(s) = payload.downcast_ref::<String>() {{
                s.clone()
            }} else {{
                "panic".to_string()
            }};
            anneal_rt::finish_json("unwound", "null", &msg);
        }}
    }}
}}"#,
        sched_setup = sched_setup,
        arg_bindings = arg_bindings,
        entry = case.entry_fn,
        arg_list = arg_list,
        ret_bytes_expr = ret_bytes_expr,
        ret_json_expr = ret_json_expr,
    );

    out
}
