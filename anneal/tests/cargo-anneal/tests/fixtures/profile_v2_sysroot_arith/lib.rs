// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

pub fn ref_wrapping_ops(a: &u64, b: &u64) -> (u64, u64, u64) {
    ((*a).wrapping_add(*b), (*a).wrapping_sub(*b), (*a).wrapping_mul(*b))
}

pub unsafe fn ref_unchecked_add(a: &u64, b: &u64) -> u64 {
    unsafe { (*a).unchecked_add(*b) }
}
