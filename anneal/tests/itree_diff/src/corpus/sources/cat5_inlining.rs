// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Category 5: multi-call bodies and their source-inlined twins.

pub(in crate::corpus) const CAT5_HELPERS_PURE_SRC: &str = r#"
#![no_std]

#[inline(never)]
pub fn helper_add_const(x: u32, c: u32) -> u32 {
    x + c
}

#[inline(never)]
pub fn helper_xor_fold(a: u32, b: u32) -> u32 {
    (a ^ b) + (a & 0xFF)
}

#[inline(never)]
pub fn helper_step_counter(cur: u32, delta: u32) -> u32 {
    (cur + delta) * 2
}

#[inline(never)]
pub fn helper_depth_step(n: u32, acc: u32) -> u32 {
    if n == 0 {
        acc
    } else {
        acc + (n * 4)
    }
}
"#;

pub(in crate::corpus) const CAT5_TRACED_SRC: &str = r#"
#[inline(never)]
pub fn helper_add_const(x: u32, c: u32) -> u32 {
    anneal_rt::handle_scheduled_call(
        "helper_add_const",
        vec![anneal_rt::capture_value_bytes(&x), anneal_rt::capture_value_bytes(&c)],
        vec![format!("{x}"), format!("{c}")],
        || x.wrapping_add(c),
    )
}

#[inline(never)]
pub fn helper_xor_fold(a: u32, b: u32) -> u32 {
    anneal_rt::handle_scheduled_call(
        "helper_xor_fold",
        vec![anneal_rt::capture_value_bytes(&a), anneal_rt::capture_value_bytes(&b)],
        vec![format!("{a}"), format!("{b}")],
        || (a ^ b).wrapping_add(a & 0xFF),
    )
}

#[inline(never)]
pub fn helper_step_counter(cur: u32, delta: u32) -> u32 {
    anneal_rt::handle_scheduled_call(
        "helper_step_counter",
        vec![anneal_rt::capture_value_bytes(&cur), anneal_rt::capture_value_bytes(&delta)],
        vec![format!("{cur}"), format!("{delta}")],
        || cur.wrapping_add(delta).wrapping_mul(2),
    )
}

#[inline(never)]
pub fn helper_depth_step(n: u32, acc: u32) -> u32 {
    anneal_rt::handle_scheduled_call(
        "helper_depth_step",
        vec![anneal_rt::capture_value_bytes(&n), anneal_rt::capture_value_bytes(&acc)],
        vec![format!("{n}"), format!("{acc}")],
        || if n == 0 { acc } else { acc.wrapping_add(n.wrapping_mul(4)) },
    )
}

#[inline(never)]
pub fn pipeline_two_helpers(x: u32, y: u32) -> u32 {
    let stepped = helper_add_const(x, 12);
    helper_xor_fold(stepped, y)
}

#[inline(never)]
pub fn diamond_helper_dag(x: u32) -> u32 {
    let left = helper_add_const(x, 5);
    let right = helper_add_const(x, 9);
    helper_xor_fold(left, right)
}

#[inline(never)]
pub fn conditional_helper_dispatch(flag: u32, x: u32, y: u32) -> u32 {
    if flag == 0 {
        helper_add_const(x, y)
    } else {
        helper_xor_fold(x, y)
    }
}

#[inline(never)]
pub fn stateful_counter_pair(start: u32, delta: u32) -> u32 {
    let mid = helper_step_counter(start, delta);
    helper_step_counter(mid, delta.wrapping_add(1))
}

#[inline(never)]
pub fn recursive_depth_2_unroll(n: u32, acc: u32) -> u32 {
    let step1 = helper_depth_step(n, acc);
    let next_n = if n > 0 { n - 1 } else { 0 };
    helper_depth_step(next_n, step1)
}
"#;

pub(in crate::corpus) const CAT5_INLINED_TWINS_SRC: &str = r#"
#![no_std]

#[inline(never)]
pub fn pipeline_two_helpers_inlined(x: u32, y: u32) -> u32 {
    let stepped = x + 12;
    (stepped ^ y) + (stepped & 0xFF)
}

#[inline(never)]
pub fn diamond_helper_dag_inlined(x: u32) -> u32 {
    let left = x + 5;
    let right = x + 9;
    (left ^ right) + (left & 0xFF)
}

#[inline(never)]
pub fn conditional_helper_dispatch_inlined(flag: u32, x: u32, y: u32) -> u32 {
    if flag == 0 {
        x + y
    } else {
        (x ^ y) + (x & 0xFF)
    }
}

#[inline(never)]
pub fn stateful_counter_pair_inlined(start: u32, delta: u32) -> u32 {
    let mid = (start + delta) * 2;
    (mid + (delta + 1)) * 2
}

#[inline(never)]
pub fn recursive_depth_2_unroll_inlined(n: u32, acc: u32) -> u32 {
    let step1 = if n == 0 { acc } else { acc + (n * 4) };
    let next_n = if n > 0 { n - 1 } else { 0 };
    if next_n == 0 {
        step1
    } else {
        step1 + (next_n * 4)
    }
}
"#;
