// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Uninventoried library dependencies and source `extraConstNames`
//! helpers, including reversed extra-name collisions.

use super::*;

#[path = "uninventoried_helpers/extra_const_helpers.rs"]
mod extra_const_helpers;
#[path = "uninventoried_helpers/uninventoried_libraries.rs"]
mod uninventoried_libraries;

pub(super) use self::{
    extra_const_helpers::{
        rejects_reversed_extra_name_collisions, rejects_source_extra_const_helper,
    },
    uninventoried_libraries::{
        rejects_proof_uninventoried_libraries, rejects_source_uninventoried_library,
    },
};
