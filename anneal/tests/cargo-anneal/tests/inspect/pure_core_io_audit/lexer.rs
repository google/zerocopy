// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Comment, string, and `#[cfg(test)]` stripping, source file discovery,
//! and the Rust tokenizer the scan uses.

#[path = "lexer/preprocess.rs"]
mod preprocess;
#[path = "lexer/tokenize.rs"]
mod tokenize;

pub(super) use self::{
    preprocess::{collect_rs_files, strip_cfg_test_blocks},
    tokenize::{RustTok, tokenize_rust},
};
