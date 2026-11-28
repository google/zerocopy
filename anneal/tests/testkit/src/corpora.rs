// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Stage-typed, polarity-locked `//@` expectation directive parser and bless
//! engine for declarative test corpora.
//!
//! Supported primary expectations (exactly one per `// === case: <name> ===`
//! section):
//! - `//@ pass`
//! - `//@ fail(capture): "<diagnostic_substring>"`
//! - `//@ fail(preflight): "<diagnostic_substring>"`
//! - `//@ fail(spec): "<diagnostic_substring>"`
//! - `//@ fail(proof, <fn_or_crate>): "<diagnostic_substring>"`
//! - `//@ fail(audit): "<diagnostic_substring>"`
//! - `//@ known_bug(#<issue>, <stage...>): "<diagnostic_substring>"`
//!
//! Optional per-case metadata:
//! - `//@ kills-guard: <guard_id>`
//! - `//@ mir-contains: "<substring>"`
//! - `//@ mir-not-contains: "<substring>"`
//!
//! **Polarity lock:** `ANNEAL_BLESS=1` may refresh diagnostic substrings within
//! a matching failing polarity or promote a newly passing `known_bug` to
//! `//@ pass`, and strictly refuses any `//@ pass <-> //@ fail(...)` flip.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::TestResult;

mod bless;
mod evaluate;
mod model;
mod parse;

pub use bless::*;
pub use evaluate::*;
pub use model::*;
pub use parse::*;

#[cfg(test)]
mod tests;
