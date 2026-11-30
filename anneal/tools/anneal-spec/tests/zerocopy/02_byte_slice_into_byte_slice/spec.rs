// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

anneal::external_spec! {
    unsafe impl<'a> byte_slice::IntoByteSlice<'a> for &'a [u8] {
        #[anneal::spec(
            total,
            ensures(|r|
                r@ == self@
                && r.alloc_id() == self.alloc_id()
                && r.offset_in_alloc() == self.offset_in_alloc()
                && r.len() == self.len()
            ),
        )]
        fn into_byte_slice(self) -> &'a [u8];
    }

    unsafe impl<'a> byte_slice::IntoByteSlice<'a> for &'a mut [u8] {
        #[anneal::spec(
            total,
            ensures(|r|
                r@ == old(self)@
                && r.alloc_id() == old(self).alloc_id()
                && r.offset_in_alloc() == old(self).offset_in_alloc()
                && r.len() == old(self).len()
            ),
        )]
        fn into_byte_slice(self) -> &'a [u8];
    }

    unsafe impl<'a> byte_slice::IntoByteSliceMut<'a> for &'a mut [u8] {
        #[anneal::spec(
            total,
            modifies(self),
            ensures(|r|
                r@ == old(self)@
                && r.alloc_id() == old(self).alloc_id()
                && r.offset_in_alloc() == old(self).offset_in_alloc()
                && r.len() == old(self).len()
            ),
            after_expiry(|r| self@ == r@),
        )]
        fn into_byte_slice_mut(self) -> &'a mut [u8];
    }
}
