// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Negative `"spec-preflight"` vectors for terms, panicking helpers,
//! auto-bound implicits, `do` loops, `open`/`export` items and aliases,
//! and declaration namespaces.

use std::sync::OnceLock;

#[path = "term_vectors/namespaces_and_macros.rs"]
mod namespaces_and_macros;
#[path = "term_vectors/syntax_and_panics.rs"]
mod syntax_and_panics;

/// Returns `(label, snippet, expected reason)` rows, in table order, that
/// follow [`super::command_vectors::vectors`].
pub(super) fn vectors() -> &'static [(&'static str, &'static str, &'static str)] {
    static VECTORS: OnceLock<Vec<(&'static str, &'static str, &'static str)>> = OnceLock::new();
    VECTORS.get_or_init(|| {
        syntax_and_panics::vectors()
            .iter()
            .chain(namespaces_and_macros::vectors())
            .copied()
            .collect()
    })
}
