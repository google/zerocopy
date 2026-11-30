// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Category 4: multi-step and multi-call chains.

pub(in crate::corpus) const CAT4_HELPERS_PURE_SRC: &str = r#"
#![no_std]

#[inline(never)]
pub fn ext_transform_u32(v: u32) -> u32 {
    v * 3 + 7
}

#[inline(never)]
pub fn ext_combine_u32(a: u32, b: u32) -> u32 {
    a + (b * 5)
}

#[inline(never)]
pub fn ext_oracle_bool(x: u32) -> bool {
    (x & 1) == 1
}
"#;

pub(in crate::corpus) const CAT4_MULTICALL_TRACED_SRC: &str = r#"
#[inline(never)]
pub fn ext_transform_u32(v: u32) -> u32 {
    anneal_rt::handle_scheduled_call(
        "ext_transform_u32",
        vec![anneal_rt::capture_value_bytes(&v)],
        vec![format!("{v}")],
        || v.wrapping_mul(3).wrapping_add(7),
    )
}

#[inline(never)]
pub fn ext_combine_u32(a: u32, b: u32) -> u32 {
    anneal_rt::handle_scheduled_call(
        "ext_combine_u32",
        vec![anneal_rt::capture_value_bytes(&a), anneal_rt::capture_value_bytes(&b)],
        vec![format!("{a}"), format!("{b}")],
        || a.wrapping_add(b.wrapping_mul(5)),
    )
}

#[inline(never)]
pub fn ext_may_panic_u32(trigger: u32, x: u32) -> u32 {
    anneal_rt::handle_scheduled_call(
        "ext_may_panic_u32",
        vec![anneal_rt::capture_value_bytes(&trigger), anneal_rt::capture_value_bytes(&x)],
        vec![format!("{trigger}"), format!("{x}")],
        || {
            if trigger == 0xDEAD {
                panic!("simulated external callee panic");
            }
            x.wrapping_add(trigger)
        },
    )
}

#[inline(never)]
pub fn ext_oracle_bool(x: u32) -> bool {
    anneal_rt::handle_scheduled_call(
        "ext_oracle_bool",
        vec![anneal_rt::capture_value_bytes(&x)],
        vec![format!("{x}")],
        || (x & 1) == 1,
    )
}

#[inline(never)]
pub fn call_once_and_postprocess(x: u32, bias: u32) -> u32 {
    let raw = ext_transform_u32(x);
    raw.wrapping_add(bias)
}

#[inline(never)]
pub fn call_twice_sequential(x: u32, y: u32) -> u32 {
    let first = ext_transform_u32(x);
    ext_transform_u32(first.wrapping_add(y))
}

#[inline(never)]
pub fn call_in_branch_arms(sel: u32, x: u32, y: u32) -> u32 {
    if sel & 1 == 0 {
        ext_transform_u32(x)
    } else {
        ext_combine_u32(x, y)
    }
}

#[inline(never)]
pub fn call_in_bounded_loop_3x(seed: u32) -> u32 {
    let a = ext_transform_u32(seed);
    let b = ext_transform_u32(a);
    ext_transform_u32(b)
}

#[inline(never)]
pub fn callee_panic_unwind_cleanup(trigger: u32, x: u32) -> u32 {
    struct CleanupGuard(u32);
    impl Drop for CleanupGuard {
        fn drop(&mut self) {
            let _ = std::hint::black_box(self.0.wrapping_add(1));
        }
    }
    let _guard = CleanupGuard(x);
    let out = ext_may_panic_u32(trigger, x);
    out.wrapping_add(1)
}

#[inline(never)]
pub fn callee_abort_skips_drops(trigger: u32, x: u32) -> u32 {
    struct DropBomb;
    impl Drop for DropBomb {
        fn drop(&mut self) {
            // If `Abort` unwound instead of calling `std::process::abort()`,
            // this drop would print a bogus trace JSON line and fail framing.
            println!("ANNEAL_ITREE_TRACE_JSON:{{\"outcome_kind\":\"unwound\"}}");
        }
    }
    let _bomb = DropBomb;
    let out = ext_may_panic_u32(trigger, x);
    core::mem::forget(_bomb);
    out
}

#[inline(never)]
pub fn call_bool_oracle_select(x: u32, a: u32, b: u32) -> u32 {
    if ext_oracle_bool(x) {
        a
    } else {
        b
    }
}
"#;
