// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Verdict algebra, canonical MIR value representation, and red-flag guards
//! for the Stage-1 multi-leg differential oracle.

mod evaluate;
mod metrics;
#[cfg(test)]
mod tests;
mod value;

pub use self::{evaluate::*, metrics::*, value::*};
