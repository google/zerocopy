// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Bundled resource and theory parity, the precompiled inspector, prebuilt
//! `.olean` admission, and parallel DAG compilation.
//!
//! `bundled_resources`, `build_scripts`, and `theory_manifest` hold the
//! bundle, build-script, and theory-manifest parity tests;
//! `precompiled_inspector` holds the inspector tests; `parallel_dag` holds the
//! DAG compilation and prebuilt `.olean` tests; and `ndjson_name_limits` holds
//! the exported-name limit test.

use super::*;

#[path = "bundle_parity_and_dag/build_scripts.rs"]
mod build_scripts;
#[path = "bundle_parity_and_dag/bundled_resources.rs"]
mod bundled_resources;
#[path = "bundle_parity_and_dag/ndjson_name_limits.rs"]
mod ndjson_name_limits;
#[path = "bundle_parity_and_dag/parallel_dag.rs"]
mod parallel_dag;
#[path = "bundle_parity_and_dag/precompiled_inspector.rs"]
mod precompiled_inspector;
#[path = "bundle_parity_and_dag/theory_manifest.rs"]
mod theory_manifest;
