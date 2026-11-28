// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Category 1: multi-argument scalar and bitwise functions.

pub(in crate::corpus) const CAT1_SCALAR_SRC: &str = r#"
#![no_std]

#[inline(never)]
pub fn clamp_u32_range(x: u32, lo: u32, hi: u32) -> u32 {
    if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}

#[inline(never)]
pub fn rotate_xor_mix(a: u32, b: u32, shift: u32) -> u32 {
    let s = shift & 7;
    let mixed = a ^ b;
    if s == 0 {
        mixed
    } else {
        (mixed << s) | (mixed >> (32 - s))
    }
}

#[inline(never)]
pub fn checked_affine_step(x: u32, scale: u32, bias: u32) -> u32 {
    let prod = x * scale;
    if prod > u32::MAX - bias {
        u32::MAX
    } else {
        prod + bias
    }
}

#[inline(never)]
pub fn signed_abs_diff(a: i32, b: i32) -> u32 {
    if a >= b {
        (a - b) as u32
    } else {
        (b - a) as u32
    }
}

#[inline(never)]
pub fn bitfield_extract(word: u32, offset: u32, mask: u32) -> u32 {
    let safe_off = offset & 15;
    (word >> safe_off) & mask
}
"#;
