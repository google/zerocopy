// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Category 3: multi-block branching and loop control flow.

pub(in crate::corpus) const CAT3_CFG_SRC: &str = r#"
#![no_std]

#[inline(never)]
pub fn match_four_way_tag(tag: u32, a: u32, b: u32) -> u32 {
    match tag {
        0 => a + b,
        1 => (a * 2) + b,
        2 => {
            if b >= a {
                b - a
            } else {
                a - b
            }
        }
        _ => a ^ b ^ 0x55,
    }
}

#[inline(never)]
pub fn short_circuit_guard_chain(a: u32, b: u32, c: u32) -> u32 {
    if a > 0 && b > a && c > b {
        a + b + c
    } else if a == 0 || b == 0 {
        c
    } else if b >= a {
        b - a
    } else {
        a - b
    }
}

#[inline(never)]
pub fn while_loop_accumulate(limit: u32, step: u32) -> u32 {
    let bounded = if limit > 6 { 6 } else { limit };
    let mut i = 0u32;
    let mut acc = 0u32;
    while i < bounded {
        acc = acc + (i * step);
        i = i + 1;
    }
    acc
}

#[inline(never)]
pub fn early_return_search_4(k0: u32, k1: u32, k2: u32, k3: u32, needle: u32) -> i32 {
    if k0 == needle {
        return 0;
    }
    if k1 == needle {
        return 1;
    }
    if k2 == needle {
        return 2;
    }
    if k3 == needle {
        return 3;
    }
    -1
}

#[inline(never)]
pub fn nested_if_else_matrix(row: u32, col: u32, val: u32) -> u32 {
    if row < 2 {
        if col < 2 {
            val + 10
        } else {
            val + 20
        }
    } else if col < 2 {
        val + 30
    } else {
        val + 40
    }
}
"#;

// Cat 3 `FullBranchesAndCalls` `emit_branch` block IDs mirror the pinned
// `rustc` `Runtime(PostCleanup)` MIR basic-block numbering emitted into
// `Captured.lean`; re-index if a future `rustc` toolchain pin bump reorders
// basic blocks.
pub(in crate::corpus) const CAT3_CFG_TRACED_SRC: &str = r#"
#[inline(never)]
pub fn match_four_way_tag(tag: u32, a: u32, b: u32) -> u32 {
    match tag {
        0 => {
            anneal_rt::emit_branch(0, "0", 1);
            a + b
        }
        1 => {
            anneal_rt::emit_branch(0, "1", 3);
            (a * 2) + b
        }
        2 => {
            anneal_rt::emit_branch(0, "2", 2);
            if b >= a {
                anneal_rt::emit_branch(2, "true", 5);
                b - a
            } else {
                anneal_rt::emit_branch(2, "false", 6);
                a - b
            }
        }
        d => {
            anneal_rt::emit_branch(0, &format!("{d}"), 4);
            a ^ b ^ 0x55
        }
    }
}

#[inline(never)]
pub fn short_circuit_guard_chain(a: u32, b: u32, c: u32) -> u32 {
    let cond_a = a > 0;
    anneal_rt::emit_branch(0, if cond_a { "true" } else { "false" }, if cond_a { 1 } else { 4 });
    if cond_a {
        let cond_b = b > a;
        anneal_rt::emit_branch(1, if cond_b { "true" } else { "false" }, if cond_b { 2 } else { 4 });
        if cond_b {
            let cond_c = c > b;
            anneal_rt::emit_branch(2, if cond_c { "true" } else { "false" }, if cond_c { 3 } else { 4 });
            if cond_c {
                return a + b + c;
            }
        }
    }
    let zero_a = a == 0;
    anneal_rt::emit_branch(4, if zero_a { "true" } else { "false" }, if zero_a { 6 } else { 5 });
    if zero_a {
        return c;
    }
    let zero_b = b == 0;
    anneal_rt::emit_branch(5, if zero_b { "true" } else { "false" }, if zero_b { 6 } else { 7 });
    if zero_b {
        return c;
    }
    let ge = b >= a;
    anneal_rt::emit_branch(7, if ge { "true" } else { "false" }, if ge { 8 } else { 9 });
    if ge {
        b - a
    } else {
        a - b
    }
}

#[inline(never)]
pub fn while_loop_accumulate(limit: u32, step: u32) -> u32 {
    let gt6 = limit > 6;
    anneal_rt::emit_branch(0, if gt6 { "true" } else { "false" }, if gt6 { 1 } else { 2 });
    let bounded = if gt6 { 6 } else { limit };
    let mut i = 0u32;
    let mut acc = 0u32;
    loop {
        let cont = i < bounded;
        anneal_rt::emit_branch(4, if cont { "true" } else { "false" }, if cont { 5 } else { 6 });
        if !cont {
            break;
        }
        acc = acc + (i * step);
        i = i + 1;
    }
    acc
}

#[inline(never)]
pub fn early_return_search_4(k0: u32, k1: u32, k2: u32, k3: u32, needle: u32) -> i32 {
    let m0 = k0 == needle;
    anneal_rt::emit_branch(0, if m0 { "true" } else { "false" }, if m0 { 1 } else { 2 });
    if m0 {
        return 0;
    }
    let m1 = k1 == needle;
    anneal_rt::emit_branch(2, if m1 { "true" } else { "false" }, if m1 { 3 } else { 4 });
    if m1 {
        return 1;
    }
    let m2 = k2 == needle;
    anneal_rt::emit_branch(4, if m2 { "true" } else { "false" }, if m2 { 5 } else { 6 });
    if m2 {
        return 2;
    }
    let m3 = k3 == needle;
    anneal_rt::emit_branch(6, if m3 { "true" } else { "false" }, if m3 { 7 } else { 8 });
    if m3 {
        return 3;
    }
    -1
}

#[inline(never)]
pub fn nested_if_else_matrix(row: u32, col: u32, val: u32) -> u32 {
    let r_lt = row < 2;
    anneal_rt::emit_branch(0, if r_lt { "true" } else { "false" }, if r_lt { 1 } else { 5 });
    if r_lt {
        let c_lt = col < 2;
        anneal_rt::emit_branch(1, if c_lt { "true" } else { "false" }, if c_lt { 2 } else { 3 });
        if c_lt {
            val + 10
        } else {
            val + 20
        }
    } else {
        let c_lt = col < 2;
        anneal_rt::emit_branch(5, if c_lt { "true" } else { "false" }, if c_lt { 6 } else { 7 });
        if c_lt {
            val + 30
        } else {
            val + 40
        }
    }
}
"#;
