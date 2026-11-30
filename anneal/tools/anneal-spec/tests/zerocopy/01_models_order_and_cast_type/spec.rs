// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

anneal::external_spec! {
    mod byteorder {
        #[anneal::model(card = multi)]
        pub enum Order {
            BigEndian = 0,
            LittleEndian = 1,
        }

        #[anneal::model(card = empty)]
        pub enum BigEndian {}
    }

    mod layout {
        #[anneal::model(card = multi)]
        pub enum CastType {
            Prefix = 0,
            Suffix = 1,
        }
    }

    mod error {
        #[anneal::model(card = singleton)]
        pub struct AllocError;
    }

    impl core::clone::Clone for byteorder::Order {
        #[anneal::spec(total, ensures(|r| r@ == self@))]
        fn clone(&self) -> Self;
    }

    impl core::cmp::Eq for byteorder::Order {
        #[anneal::spec(total)]
        fn assert_fields_are_eq(&self);
    }

    impl core::cmp::PartialEq for byteorder::Order {
        #[anneal::spec(total, ensures(|r| r <==> (self@ == other@)))]
        fn eq(&self, other: &Self) -> bool;
    }

    impl core::clone::Clone for layout::CastType {
        #[anneal::spec(total, ensures(|r| r@ == self@))]
        fn clone(&self) -> Self;
    }
}
