// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Declarative Lean Pass 2 correspondence harness and request builders.
//!
//! Replaces repeated inline synthetic Miri stub modules, 38-claim/proof blocks,
//! and verbose [`InspectorRequest::CorrespondenceAudit`] literals across
//! `anneal-audit-tests`.

#![allow(dead_code)]

use std::{collections::BTreeMap, path::PathBuf};

use anneal_audit::{CandidateFeature, Checker, Failure, InspectorRequest, Json, TrustTier};

use super::{TempFixture, compile_forged_module};

mod claims;
mod harness;
mod proofs;
mod request;
mod sources;

pub use claims::*;
pub use harness::*;
pub use proofs::*;
pub use request::*;
pub use sources::*;
