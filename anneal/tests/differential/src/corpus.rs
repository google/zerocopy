// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Differential litmus corpus manifest parser and fail-closed path validator.

mod manifest;
#[cfg(test)]
mod tests;
mod value;

use std::path::PathBuf;

pub use manifest::{load_manifest, parse_manifest_str};
pub use value::parse_char_spec;

use crate::verdict::{Expectation, ExpectedMiriOutcome, MirValue};

/// Default location of the Stage-1 Profile v1 corpus manifest relative to the
/// `anneal/` workspace root.
pub const DEFAULT_CORPUS_MANIFEST_REL: &str = "tests/corpora/differential/profile_v1/manifest.toml";

/// Parsed differential corpus manifest paired with its canonical directory.
#[derive(Clone, Debug)]
pub struct LoadedCorpus {
    pub manifest_path: PathBuf,
    pub root_dir: PathBuf,
    pub mir_dialect: String,
    pub cases: Vec<LitmusCase>,
}

/// Validated litmus test case ready for multi-leg execution.
#[derive(Clone, Debug)]
pub struct LitmusCase {
    pub id: String,
    pub source_rel: PathBuf,
    pub source_abs: PathBuf,
    pub function: String,
    pub category: String,
    pub expected: Expectation,
    pub miri_ub_contains: Option<String>,
    pub expected_miri: Option<ExpectedMiriOutcome>,
    pub args: Vec<MirValue>,
    pub expected_return: Option<MirValue>,
    pub fuel: usize,
}
