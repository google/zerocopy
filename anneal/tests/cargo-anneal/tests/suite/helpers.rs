// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Shared test helpers for the `cargo-anneal` integration test suite.

#[path = "helpers/assertions_and_fixtures.rs"]
mod assertions_and_fixtures;
#[path = "helpers/workspace_and_verify.rs"]
mod workspace_and_verify;

pub use assertions_and_fixtures::*;
pub use workspace_and_verify::*;
