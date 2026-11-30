// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

anneal::external_spec! {
    unsafe impl byte_slice::SplitByteSlice for &[u8] {
        #[anneal::spec(
            safety_requires(mid <= self.len()),
            ensures(|(l, r)|
                l@ == self@[0..mid]
                && r@ == self@[mid..self.len()]
                && l.alloc_id() == self.alloc_id()
                && r.alloc_id() == self.alloc_id()
                && l.offset_in_alloc() == self.offset_in_alloc()
                && math(r.offset_in_alloc())
                    == math(self.offset_in_alloc()) + math(mid)
                && l.len() == mid
                && math(l.len()) + math(r.len()) == math(self.len())
            ),
        )]
        unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self);
    }
}
