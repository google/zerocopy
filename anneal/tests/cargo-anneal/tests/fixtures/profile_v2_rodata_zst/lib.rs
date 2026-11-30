// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

pub fn take_empty_mut_v2(s: &mut [u8]) -> usize {
    s.len()
}

pub fn mut_ref_unit(x: &mut ()) -> u64 {
    let _ = x;
    0
}
