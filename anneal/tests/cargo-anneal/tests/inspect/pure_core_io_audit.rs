// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Source scan proving that the pure `core` modules perform no OS I/O.
//!
//! This module holds the test. `lexer` holds the source preprocessing and
//! tokenizer, and `checker` holds the path check.

use super::*;

#[path = "pure_core_io_audit/checker.rs"]
mod checker;
#[path = "pure_core_io_audit/lexer.rs"]
mod lexer;

use self::{checker::*, lexer::*};

#[test]
fn enforce_pure_core_has_no_os_io() {
    let src_dir = anneal_root().join("trusted/cargo-anneal/src");
    let core_dir = src_dir.join("core");
    let core_mod = fs::read_to_string(core_dir.join("mod.rs")).unwrap();
    assert!(core_mod.contains("#![forbid(unsafe_code)]"));
    let inspect_mod = fs::read_to_string(core_dir.join("inspect/mod.rs")).unwrap();
    assert!(inspect_mod.contains("#![forbid(unsafe_code)]"));

    // Dynamically collect every non-`core` module declared in `lib.rs` so new
    // shell modules cannot drift out of the guard.
    let lib_rs = fs::read_to_string(src_dir.join("lib.rs")).unwrap();
    let lib_toks = tokenize_rust(&lib_rs);
    let mut declared_shell_mods = Vec::new();
    for i in 0..lib_toks.len() {
        if let (RustTok::Ident("mod"), Some(RustTok::Ident(name)), Some(RustTok::Semi)) =
            (&lib_toks[i], lib_toks.get(i + 1), lib_toks.get(i + 2))
            && *name != "core"
        {
            declared_shell_mods.push(*name);
        }
    }
    assert!(
        declared_shell_mods.contains(&"cli") && declared_shell_mods.contains(&"trusted_bundle"),
        "expected declared shell modules from lib.rs, got {declared_shell_mods:?}"
    );

    let mut files = Vec::new();
    collect_rs_files(&core_dir, &mut files);
    assert!(!files.is_empty());

    for file in files {
        let raw = fs::read_to_string(&file).unwrap();
        let prod = strip_cfg_test_blocks(&raw);
        let label = file.display().to_string();
        if let Err(err) = check_pure_core_source(&prod, &label, &declared_shell_mods) {
            panic!("{err}");
        }
    }

    // Guard self-tests: confirm grouped, aliased, nested, inline, comment,
    // external-module, and `walkdir::` bypasses are rejected while clean
    // pure-core imports pass.
    for bypass in [
        "use crate::{inspect, core};",
        "use crate::{inspect as shell_inspect};",
        "use super::sys_util::SafeFs;",
        "fn f() { let _ = crate::sys_util::SafeFs::open(); }",
        "use super::{super::{sandbox::run}};",
        "use std::{fs as f};",
        "use std::{io::{self, Read}};",
        "use crate::cli::Args;",
        "use crate::diagnostics::hint_for_failure;",
        "use crate::init::run;",
        "use crate::trusted_bundle::BUNDLE;",
        "fn f() { let _ = walkdir::WalkDir::new(\".\"); }",
        "// Mentioning #[cfg(test)] in a comment must not hide code.\n\
         fn f() { let _ = crate::init::run(); }",
        "#[cfg(test)] mod tests;\n\
         fn f() { let _ = crate::init::run(); }",
    ] {
        let stripped = strip_cfg_test_blocks(bypass);
        assert!(
            check_pure_core_source(&stripped, "probe.rs", &declared_shell_mods).is_err(),
            "pure-core guard failed to reject `{bypass}`"
        );
    }
    assert!(
        check_pure_core_source(
            &strip_cfg_test_blocks(
                "use crate::core::inspect::schema::SuccessReceipt;\n\
                 use std::{collections::BTreeMap, fmt};\n\
                 #[cfg(test)]\n\
                 mod tests { use crate::init::run; }\n",
            ),
            "clean.rs",
            &declared_shell_mods,
        )
        .is_ok()
    );
}
