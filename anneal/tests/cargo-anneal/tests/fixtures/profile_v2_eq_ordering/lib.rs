// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

pub fn default_u32_and_bool() -> (u32, bool) {
    (u32::default(), bool::default())
}

pub fn ref_u32_eq_ne(a: &u32, b: &u32) -> (bool, bool) {
    (a == b, a != b)
}

pub fn unit_eq_ne(a: (), b: ()) -> (bool, bool) {
    (a == b, a != b)
}

pub fn cmp_u8(a: u8, b: u8) -> core::cmp::Ordering {
    if a < b {
        core::cmp::Ordering::Less
    } else if a > b {
        core::cmp::Ordering::Greater
    } else {
        core::cmp::Ordering::Equal
    }
}
