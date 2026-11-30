// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Category 6: negative UB, conservative over-approximation, and
//! disclosed-gap probes.

pub(in crate::corpus) const CAT6_NEG_SRC: &str = r#"
#![no_std]

#[inline(never)]
pub fn unreachable_ub(flag: u32) -> u32 {
    if flag == 0 {
        unsafe { core::hint::unreachable_unchecked() }
    } else {
        flag + 1
    }
}

#[inline(never)]
pub fn shift_overflow_ub(x: u32, shift: u32) -> u32 {
    unsafe { x.unchecked_shl(shift) }
}

#[inline(never)]
pub fn div_by_zero_probe(a: u32, b: u32) -> u32 {
    a / b
}

#[inline(never)]
pub fn oob_index_probe(idx: usize) -> u32 {
    let arr: [u32; 4] = [10, 20, 30, 40];
    arr[idx]
}

#[inline(never)]
pub fn caller_raw_ptr_aliasing_gap(x: u32) -> *const u32 {
    let local = x;
    let r: &u32 = &local;
    let p: *const u32 = core::ptr::addr_of!(local);
    if *r == 0 { p } else { p }
}
"#;
