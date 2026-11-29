// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Module-level trust tiers and namespace hygiene.

use super::*;

#[path = "trust_tiers/audit_and_namespace.rs"]
mod audit_and_namespace;
#[path = "trust_tiers/preflight.rs"]
mod preflight;

/// Verifies module-level trust-tier non-contamination (both syntactic
/// `"preflight"` and compiled `.olean` `"audit"`) and `Trusted` namespace
/// hygiene:
/// - A `vetted` module importing a `candidate:<feature>` module—whether or not
///   it references any candidate constant—is rejected during `"preflight"`
///   before Lean compiles the file.
/// - Bypassing `"preflight"` to present a compiled `.olean` with a
///   declaration-free `vetted -> candidate` import is still rejected by
///   `RepoOrigin.importViolation?` in `"audit"`, and a forged `.olean` whose
///   header omits the import while referencing a candidate constant is still
///   rejected by `RepoOrigin.edgeViolation?`.
/// - A `vetted` umbrella importing only `vetted` submodules, with a
///   `candidate:<feature>` module importing a `vetted` submodule and
///   `theory/Anneal.lean` importing both directly, passes `"audit"`.
/// - A `theory/Anneal.lean` module attempting to declare a constant inside the
///   reserved `Trusted` namespace (or an `opaque` constant) is rejected during
///   `"audit"`.
#[test]
fn enforces_module_level_trust_tiers_and_namespace_hygiene() {
    preflight::check_preflight_tier_isolation();
    audit_and_namespace::check_audit_tiers_and_namespace_hygiene();
}
