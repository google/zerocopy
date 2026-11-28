// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Deterministic fixed-point delta shrinker (`ddmin` over steps + non-monotonic
//! scalar candidate reduction) and reproducible JSON witness emitter.

use std::{
    collections::BTreeMap,
    fs,
    path::Path,
    time::{Duration, Instant},
};

use serde::{Deserialize, Serialize};

use crate::{
    CaseReport,
    fuzzer::{FuzzProgram, FuzzStep},
    outcome::{AuthorityRunResult, MetamorphicStatus, TraceVerdict},
};

mod program;
mod scalar;
mod sequence;
mod signature;

pub use program::*;
pub use scalar::*;
pub use sequence::*;
pub use signature::*;
