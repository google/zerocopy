// SPDX-License-Identifier: BSD-2-Clause OR Apache-2.0 OR MIT
//
// Copyright 2026 The Fuchsia Authors
//
// Licensed under the 2-Clause BSD License <LICENSE-BSD or
// https://opensource.org/license/bsd-2-clause>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![allow(unused_macros, unused_imports)]

macro_rules! loop_invariant {
    ($($tt:tt)*) => {{}};
}
macro_rules! proof_assert {
    ($($tt:tt)*) => {{}};
}
macro_rules! snapshot {
    ($($tt:tt)*) => {{}};
}
pub(crate) use loop_invariant;
pub(crate) use proof_assert;
pub(crate) use snapshot;
