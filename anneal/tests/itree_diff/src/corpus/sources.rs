// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Rust source fixtures compiled and captured for each corpus category.
//!
//! Each submodule holds one category's fixtures, numbered as in the list at
//! the top of `corpus.rs`.

mod cat1_scalar;
mod cat2_data;
mod cat3_cfg;
mod cat4_calls;
mod cat5_inlining;
mod cat6_negative;

pub(super) use cat1_scalar::*;
pub(super) use cat2_data::*;
pub(super) use cat3_cfg::*;
pub(super) use cat4_calls::*;
pub(super) use cat5_inlining::*;
pub(super) use cat6_negative::*;
