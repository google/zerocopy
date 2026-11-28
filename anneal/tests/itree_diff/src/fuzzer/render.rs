// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Rendering of a [`FuzzProgram`] as traced Rust, inlined pure Rust, and a
//! Lean caller body.

use super::*;

impl FuzzProgram {
    pub(super) fn render_traced_rust(&self) -> String {
        let mut out = String::from(
            r#"
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FuzzPaddedCarrier {
    pub tag: u8,
    pub payload: u32,
}

impl anneal_rt::TraceCapture for FuzzPaddedCarrier {
    fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
        let o0 = core::mem::offset_of!(FuzzPaddedCarrier, tag);
        self.tag.write_captured_bytes(&mut dst[o0..o0 + 1]);
        let o1 = core::mem::offset_of!(FuzzPaddedCarrier, payload);
        self.payload.write_captured_bytes(&mut dst[o1..o1 + 4]);
    }
    fn trace_repr(&self) -> String {
        format!("FuzzPaddedCarrier({},{})", self.tag, self.payload)
    }
}

#[inline(never)]
pub fn fuzz_helper_0(a: u32, b: u32) -> u32 {
    anneal_rt::handle_scheduled_call(
        "fuzz_helper_0",
        vec![anneal_rt::capture_value_bytes(&a), anneal_rt::capture_value_bytes(&b)],
        vec![format!("{a}"), format!("{b}")],
        || a.wrapping_mul(3).wrapping_add(b),
    )
}

#[inline(never)]
pub fn fuzz_helper_1(a: u32, b: u32) -> u32 {
    anneal_rt::handle_scheduled_call(
        "fuzz_helper_1",
        vec![anneal_rt::capture_value_bytes(&a), anneal_rt::capture_value_bytes(&b)],
        vec![format!("{a}"), format!("{b}")],
        || (a ^ b).wrapping_add(17),
    )
}

#[inline(never)]
pub fn fuzz_helper_2(a: u32, b: u32) -> u32 {
    anneal_rt::handle_scheduled_call(
        "fuzz_helper_2",
        vec![anneal_rt::capture_value_bytes(&a), anneal_rt::capture_value_bytes(&b)],
        vec![format!("{a}"), format!("{b}")],
        || {
            if a >= b {
                a.wrapping_sub(b).wrapping_add(5)
            } else {
                b.wrapping_sub(a).wrapping_add(9)
            }
        },
    )
}

#[inline(never)]
pub fn fuzz_ext_unwind(v: u32, trigger: u32) -> u32 {
    anneal_rt::handle_scheduled_call(
        "fuzz_ext_unwind",
        vec![anneal_rt::capture_value_bytes(&v), anneal_rt::capture_value_bytes(&trigger)],
        vec![format!("{v}"), format!("{trigger}")],
        || {
            if trigger != 0 {
                panic!("fuzz injected unwind");
            }
            v.wrapping_add(1)
        },
    )
}

#[inline(never)]
pub fn fuzz_entry(x: u32, y: u32) -> u32 {
    let mut acc: u32 = x.wrapping_add(y);
    let sentinel: u32 = x ^ 0xA5A5u32;
    let mut live_carrier = FuzzPaddedCarrier { tag: (x & 0xFF) as u8, payload: sentinel };
    let live_ptr: *mut FuzzPaddedCarrier = std::hint::black_box(&mut live_carrier);
"#,
        );

        for (i, step) in self.steps.iter().enumerate() {
            match step {
                FuzzStep::ArithImm { op, imm } => {
                    let expr = op.rust_expr("acc", &format!("{imm}u32"));
                    let _ = writeln!(out, "    acc = {expr};");
                }
                FuzzStep::HelperCall { callee_idx, bias } => {
                    let h = callee_idx % 3;
                    let _ = writeln!(
                        out,
                        "    let pre_{i} = unsafe {{ anneal_rt::capture_value_bytes(&*std::hint::black_box(live_ptr)) }};"
                    );
                    let _ =
                        writeln!(out, "    acc = fuzz_helper_{h}(acc, y.wrapping_add({bias}u32));");
                    let _ = writeln!(
                        out,
                        "    let post_{i} = unsafe {{ anneal_rt::capture_value_bytes(&*std::hint::black_box(live_ptr)) }};"
                    );
                    let _ = writeln!(
                        out,
                        "    assert_eq!(pre_{i}, post_{i}, \"caller stack carrier mutated across fuzz_helper_{h}\");"
                    );
                    let _ = writeln!(
                        out,
                        "    assert!(post_{i}[1].is_none() && post_{i}[2].is_none() && post_{i}[3].is_none());"
                    );
                }
                FuzzStep::BranchMix { then_imm, else_imm } => {
                    let _ = writeln!(
                        out,
                        "    if (acc & 1u32) == 0u32 {{ acc = acc.wrapping_add({then_imm}u32); }} else {{ acc = acc ^ {else_imm}u32; }}"
                    );
                }
                FuzzStep::BoundedLoop { iters, step_imm } => {
                    let _ = writeln!(out, "    let mut k_{i}: u32 = 0u32;");
                    let _ = writeln!(out, "    while k_{i} < {iters}u32 {{");
                    let _ = writeln!(
                        out,
                        "        acc = acc.wrapping_add(k_{i}.wrapping_mul({step_imm}u32).wrapping_add(1u32));"
                    );
                    let _ = writeln!(out, "        k_{i} = k_{i}.wrapping_add(1u32);");
                    let _ = writeln!(out, "    }}");
                }
                FuzzStep::PaddedRoundTrip { tag_byte } => {
                    let _ = writeln!(
                        out,
                        "    let carrier_{i} = FuzzPaddedCarrier {{ tag: {tag_byte}u8, payload: acc }};"
                    );
                    let _ = writeln!(
                        out,
                        "    let bytes_{i} = anneal_rt::capture_value_bytes(&carrier_{i});"
                    );
                    let _ = writeln!(
                        out,
                        "    assert!(bytes_{i}[1].is_none() && bytes_{i}[2].is_none() && bytes_{i}[3].is_none());"
                    );
                    let _ = writeln!(
                        out,
                        "    acc = carrier_{i}.payload.wrapping_add(carrier_{i}.tag as u32);"
                    );
                }
                FuzzStep::UnwindProbe { trigger_unwind } => {
                    let trig = if *trigger_unwind { 1u32 } else { 0u32 };
                    let _ =
                        writeln!(out, "    struct DropGuard_{i}(*const FuzzPaddedCarrier, u32);");
                    let _ = writeln!(
                        out,
                        "    impl Drop for DropGuard_{i} {{ fn drop(&mut self) {{ let cur = unsafe {{ (*std::hint::black_box(self.0)).payload }}; assert_eq!(cur, self.1); }} }}"
                    );
                    let _ = writeln!(
                        out,
                        "    let _g_{i} = DropGuard_{i}(live_ptr.cast_const(), sentinel);"
                    );
                    let _ = writeln!(out, "    acc = fuzz_ext_unwind(acc, {trig}u32);");
                }
            }
        }
        out.push_str(
            "    let final_sentinel = unsafe { (*std::hint::black_box(live_ptr)).payload };\n    acc ^ final_sentinel\n}\n",
        );
        out
    }

    pub(super) fn render_inlined_pure_rust(&self) -> String {
        let mut out = String::from(
            "#![no_std]\n\n#[inline(never)]\npub fn fuzz_entry_inlined(x: u32, y: u32) -> u32 {\n    let mut acc: u32 = x + y;\n    let sentinel: u32 = x ^ 0xA5A5u32;\n",
        );
        for (i, step) in self.steps.iter().enumerate() {
            match step {
                FuzzStep::ArithImm { op, imm } => {
                    let expr = op.pure_rust_expr("acc", &format!("{imm}u32"));
                    let _ = writeln!(out, "    acc = {expr};");
                }
                FuzzStep::HelperCall { callee_idx, bias } => {
                    let _ = writeln!(out, "    let arg_{i} = y + {bias}u32;");
                    match callee_idx % 3 {
                        0 => {
                            let _ = writeln!(out, "    acc = (acc * 3u32) + arg_{i};");
                        }
                        1 => {
                            let _ = writeln!(out, "    acc = (acc ^ arg_{i}) + 17u32;");
                        }
                        _ => {
                            let _ = writeln!(
                                out,
                                "    acc = if acc >= arg_{i} {{ (acc - arg_{i}) + 5u32 }} else {{ (arg_{i} - acc) + 9u32 }};"
                            );
                        }
                    }
                }
                FuzzStep::BranchMix { then_imm, else_imm } => {
                    let _ = writeln!(
                        out,
                        "    if (acc & 1u32) == 0u32 {{ acc = acc + {then_imm}u32; }} else {{ acc = acc ^ {else_imm}u32; }}"
                    );
                }
                FuzzStep::BoundedLoop { iters, step_imm } => {
                    let _ = writeln!(out, "    let mut k_{i}: u32 = 0u32;");
                    let _ = writeln!(out, "    while k_{i} < {iters}u32 {{");
                    let _ = writeln!(out, "        acc = acc + ((k_{i} * {step_imm}u32) + 1u32);");
                    let _ = writeln!(out, "        k_{i} = k_{i} + 1u32;");
                    let _ = writeln!(out, "    }}");
                }
                FuzzStep::PaddedRoundTrip { tag_byte } => {
                    let _ = writeln!(out, "    acc = acc + ({tag_byte}u32);");
                }
                FuzzStep::UnwindProbe { trigger_unwind } => {
                    if !*trigger_unwind {
                        let _ = writeln!(out, "    acc = acc + 1u32;");
                    }
                }
            }
        }
        out.push_str("    acc ^ sentinel\n}\n");
        out
    }

    /// Lower the caller function directly to a `Trusted.MirAst.Body` whose
    /// `TerminatorKind.call` instructions target the REAL captured helper
    /// bodies at DefIds `1 = fuzz_helper_0`, `2 = fuzz_helper_1`,
    /// `3 = fuzz_helper_2`, `4 = fuzz_ext_unwind`.
    pub(super) fn render_lean_caller_body(&self) -> String {
        let mut blocks: Vec<String> = Vec::new();
        let mut cur_stmts: Vec<String> = vec![
            ".assign ⟨3, []⟩ (.binaryOp .add (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))".to_string(),
            ".assign ⟨4, []⟩ (.binaryOp .bitXor (.copy ⟨1, []⟩) (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 42405)⟩))".to_string(),
        ];

        for step in &self.steps {
            match step {
                FuzzStep::ArithImm { op, imm } => {
                    if *op == FuzzArithOp::BitAndMask {
                        cur_stmts.push(
                            ".assign ⟨5, []⟩ (.binaryOp .bitAnd (.copy ⟨3, []⟩) (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 65535)⟩))"
                                .to_string(),
                        );
                        cur_stmts.push(format!(
                            ".assign ⟨3, []⟩ (.binaryOp .add (.copy ⟨5, []⟩) (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 {imm})⟩))"
                        ));
                    } else {
                        cur_stmts.push(format!(
                            ".assign ⟨3, []⟩ (.binaryOp {} (.copy ⟨3, []⟩) (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 {imm})⟩))",
                            op.lean_binop()
                        ));
                    }
                }
                FuzzStep::HelperCall { callee_idx, bias } => {
                    let callee_def_id = 1 + (callee_idx % 3);
                    cur_stmts.push(format!(
                        ".assign ⟨5, []⟩ (.binaryOp .add (.copy ⟨2, []⟩) (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 {bias})⟩))"
                    ));
                    let next_bb = blocks.len() + 1;
                    blocks.push(format!(
                        "{{ statements := [{}], terminator := .call {callee_def_id} [.copy ⟨3, []⟩, .copy ⟨5, []⟩] ⟨3, []⟩ (some {next_bb}) .continue_ }}",
                        cur_stmts.join(", ")
                    ));
                    cur_stmts.clear();
                }
                FuzzStep::BranchMix { then_imm, else_imm } => {
                    cur_stmts.push(
                        ".assign ⟨5, []⟩ (.binaryOp .bitAnd (.copy ⟨3, []⟩) (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 1)⟩))"
                            .to_string(),
                    );
                    let then_bb = blocks.len() + 1;
                    let else_bb = blocks.len() + 2;
                    let join_bb = blocks.len() + 3;
                    blocks.push(format!(
                        "{{ statements := [{}], terminator := .switchInt (.copy ⟨5, []⟩) ⟨[(BitVec.ofNat 128 0, {then_bb})], {else_bb}⟩ }}",
                        cur_stmts.join(", ")
                    ));
                    cur_stmts.clear();
                    blocks.push(format!(
                        "{{ statements := [.assign ⟨3, []⟩ (.binaryOp .add (.copy ⟨3, []⟩) (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 {then_imm})⟩))], terminator := .goto {join_bb} }}"
                    ));
                    blocks.push(format!(
                        "{{ statements := [.assign ⟨3, []⟩ (.binaryOp .bitXor (.copy ⟨3, []⟩) (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 {else_imm})⟩))], terminator := .goto {join_bb} }}"
                    ));
                }
                FuzzStep::BoundedLoop { iters, step_imm } => {
                    cur_stmts.push(
                        ".assign ⟨6, []⟩ (.use (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 0)⟩))"
                            .to_string(),
                    );
                    let header_bb = blocks.len() + 1;
                    let body_bb = blocks.len() + 2;
                    let exit_bb = blocks.len() + 3;
                    blocks.push(format!(
                        "{{ statements := [{}], terminator := .goto {header_bb} }}",
                        cur_stmts.join(", ")
                    ));
                    cur_stmts.clear();
                    blocks.push(format!(
                        "{{ statements := [.assign ⟨7, []⟩ (.binaryOp .lt (.copy ⟨6, []⟩) (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 {iters})⟩))], terminator := .switchInt (.copy ⟨7, []⟩) ⟨[(BitVec.ofNat 128 0, {exit_bb})], {body_bb}⟩ }}"
                    ));
                    blocks.push(format!(
                        "{{ statements := [\
                            .assign ⟨5, []⟩ (.binaryOp .mul (.copy ⟨6, []⟩) (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 {step_imm})⟩)), \
                            .assign ⟨5, []⟩ (.binaryOp .add (.copy ⟨5, []⟩) (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 1)⟩)), \
                            .assign ⟨3, []⟩ (.binaryOp .add (.copy ⟨3, []⟩) (.copy ⟨5, []⟩)), \
                            .assign ⟨6, []⟩ (.binaryOp .add (.copy ⟨6, []⟩) (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 1)⟩))\
                        ], terminator := .goto {header_bb} }}"
                    ));
                }
                FuzzStep::PaddedRoundTrip { tag_byte } => {
                    cur_stmts.push(format!(
                        ".assign ⟨3, []⟩ (.binaryOp .add (.copy ⟨3, []⟩) (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 {tag_byte})⟩))"
                    ));
                }
                FuzzStep::UnwindProbe { trigger_unwind } => {
                    let trig = if *trigger_unwind { 1u32 } else { 0u32 };
                    let resume_bb = blocks.len() + 1;
                    let cleanup_bb = blocks.len() + 2;
                    let after_bb = blocks.len() + 3;
                    blocks.push(format!(
                        "{{ statements := [{}], terminator := .call 4 [.copy ⟨3, []⟩, .constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 {trig})⟩] ⟨3, []⟩ (some {resume_bb}) (.cleanup {cleanup_bb}) }}",
                        cur_stmts.join(", ")
                    ));
                    cur_stmts.clear();
                    blocks.push(format!("{{ statements := [], terminator := .goto {after_bb} }}"));
                    blocks.push(
                        "{ statements := [.nop], terminator := .unwindResume, cleanup := true }"
                            .to_string(),
                    );
                }
            }
        }

        cur_stmts.push(
            ".assign ⟨0, []⟩ (.binaryOp .bitXor (.copy ⟨3, []⟩) (.copy ⟨4, []⟩))".to_string(),
        );
        blocks.push(format!(
            "{{ statements := [{}], terminator := .return_ }}",
            cur_stmts.join(", ")
        ));

        format!(
            "{{\n  argumentCount := 2,\n  locals := [.int .i32 false, .int .i32 false, .int .i32 false, .int .i32 false, .int .i32 false, .int .i32 false, .int .i32 false, .bool],\n  basicBlocks := [{}]\n}}",
            blocks.join(", ")
        )
    }
}
