// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Miri `--error-format=json` diagnostic parsing, remap-token
//! authentication, and run-output classification.

use super::*;

#[path = "diagnostics/json_diagnostics.rs"]
mod json_diagnostics;
#[path = "diagnostics/run_output.rs"]
mod run_output;

pub use self::{
    json_diagnostics::{detect_authenticated_miri_ub_line, detect_miri_ub_line},
    run_output::{
        parse_miri_run_output, parse_miri_run_output_authenticated,
        parse_miri_run_output_with_expected_args,
    },
};

pub(super) fn generate_miri_auth_token(canon_tmp: &Path) -> String {
    static MIRI_AUTH_COUNTER: AtomicU64 = AtomicU64::new(0);
    let seq = MIRI_AUTH_COUNTER.fetch_add(1, Ordering::Relaxed);
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default().as_nanos();
    let mut hasher = Sha256::new();
    hasher.update(b"anneal-itree-miri-auth-v1\0");
    hasher.update(std::process::id().to_le_bytes());
    hasher.update(seq.to_le_bytes());
    hasher.update(nanos.to_le_bytes());
    hasher.update(canon_tmp.to_string_lossy().as_bytes());
    let hex = sha256_hex(&hasher.finalize());
    format!("__anneal_miri_auth_{}__", &hex[..24])
}
