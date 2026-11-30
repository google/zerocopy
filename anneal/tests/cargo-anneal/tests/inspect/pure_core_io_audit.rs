// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Source scan proving that the pure `core` modules perform no OS I/O.
//!
//! This module holds the tests. `lexer` holds the source preprocessing and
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

#[test]
fn cfg_test_stripping_handles_strings_comments_chars_lifetimes_and_helpers() {
    let sh = &["custom_shell"][..];
    for case in [
        "#[cfg(test)] fn h() { let _ = (r#\"}\"# , r##\"}\"##, br#\"}\"# , \"\\\\\", \"\\\"}\\\"\", '\"', '}', '\\\\', /* /* } */ */); let _ = std::fs::read; } fn ok() { use std::io::Error; }",
        "#[cfg(test)] mod t { fn l<'a>() -> &'a str { \"#[cfg(test)] }\" } use std::process::exit; } use std::collections::BTreeMap;",
        "#[cfg(test)] mod t { // }\n use std::env::var; }",
        "#[cfg(test)] fn h() { /* /* */ } use std::fs::read; /* */ */ } fn ok() {}",
        "#[cfg(test)] fn h() { let _ = r##\"a\"#}std::fs::read;\"b\"##; } fn ok() {}",
        "#[cfg(test)] fn h() { let _ = br##\"a\"#}std::fs::read;\"b\"##; } fn ok() {}",
        "#[cfg(test)] fn h() { let _ = ('\\n','}'); use std::fs::read; } fn ok() {}",
    ] {
        let s = strip_cfg_test_blocks(case);
        assert!(check_pure_core_source(&s, "ok.rs", sh).is_ok(), "{case} -> {s}");
    }
    for bad in [
        "#[cfg(test)] fn h() { let _ = (r##\"}\"##, br#\"}\"#, \"\\\\\", '\"', '}'); } fn p() { use crate::setup::x; }",
        "#[cfg(test)] fn h() { let _ = br#\"\\\"#; } fn p() { use crate::setup::x; }",
        "#[cfg(test)] fn h() { let _ = '\\\"'; } fn p() { use crate::setup::x; }",
        "#[cfg(test)] fn h() { let _ = /* /* } */ */ 1; } fn p() { use crate::custom_shell::x; }",
        "const S: &str = \"#[cfg(test)]\"; fn p() { use crate::setup::x; }",
        "const R: &str = r#\"#[cfg(test)]\"#; fn p() { use crate::setup::x; }",
        "/* #[cfg(test)] */ fn p() { use crate::setup::x; }",
        "#[cfg(test)] mod t; fn p() { use crate::custom_shell::x; }",
    ] {
        let s = strip_cfg_test_blocks(bad);
        assert!(check_pure_core_source(&s, "bad.rs", sh).is_err(), "{bad}");
    }
}

#[test]
fn tokenizer_handles_nested_comments_raw_bytes_chars_and_lifetimes() {
    let sh = &[];
    let clean = r###"
        fn clean<'a>(x: &'a str) -> &'a str {
            // use crate::setup::run;
            let _ = (
                r##"a"#use crate::setup::run;"b"##,
                br##"a"#use crate::setup::run;"b"##,
                "\"use crate::setup::run;\"",
                '}',
                '"',
                '\\',
                '\"',
            );
            /* /* */ use crate::setup::run; /* */ */
            x
        }
        use std::{collections::BTreeMap, io::Error};
    "###;
    assert!(check_pure_core_source(&strip_cfg_test_blocks(clean), "ok.rs", sh).is_ok());

    for bad in [
        "fn f<'a>() { let _ = (r##\"}\"##, br#\"{\"#, \"\\\"}\\\"\", '\"', '{', '}', 'a: loop { break 'a; }); } use crate::setup::run;",
        "fn f() { let _ = br#\"\\\"#; } use crate::setup::run;",
        "fn f() { let _ = \"\\\" \"; } use crate::setup::run;",
        "fn f() { let _ = \"\\\\\"; } use crate::setup::run;",
        "fn f() { let _ = '\\\"'; } use crate::setup::run;",
        "// benign line comment\nuse crate::setup::run;",
        "use crate::{ /* /* } */ */ core::digest, setup::run };",
    ] {
        let s = strip_cfg_test_blocks(bad);
        let err = check_pure_core_source(&s, "tok.rs", sh).unwrap_err();
        assert!(err.contains("forbidden shell module `setup`"), "{err}");
    }
}

#[test]
fn checker_rejects_spaced_std_mods_std_io_tokens_and_extra_shell_mods() {
    for m in ["fs", "process", "net", "env", "os", "time"] {
        let src = format!("use std :: {m} :: x;");
        let err = check_pure_core_source(&src, "m.rs", &[]).unwrap_err();
        assert!(err.contains(&format!("forbidden `std::{m}` reference")), "{m}: {err}");
    }
    for io_sym in ["stdin", "stdout", "stderr", "Read", "Write"] {
        let src = format!("use std :: io :: {io_sym};");
        let err = check_pure_core_source(&src, "io.rs", &[]).unwrap_err();
        assert!(
            err.contains(&format!("forbidden `std::io::{io_sym}` reference")),
            "{io_sym}: {err}"
        );
    }
    for tok in [
        "std::fs",
        "std::process",
        "std::net",
        "std::env",
        "std::os::",
        "std::time::",
        "std::io::stdin",
        "std::io::stdout",
        "std::io::stderr",
        "std::io::Read",
        "std::io::Write",
        "libc::",
        "exocrate::",
        "clap::",
        "tempfile::",
        "walkdir::",
        "unsafe ",
        "unsafe{",
    ] {
        let src = format!("fn f() {{ {tok}x }}");
        let err = check_pure_core_source(&src, "t.rs", &[]).unwrap_err();
        assert!(err.contains(&format!("forbidden token `{tok}`")), "{tok}: {err}");
    }
    for m in [
        "bundle",
        "cli",
        "diagnostics",
        "init",
        "inspect",
        "olean_cache",
        "sandbox",
        "setup",
        "stage",
        "sys_util",
        "target",
        "toolchain",
        "trusted_bundle",
        "verify",
        "custom_shell",
    ] {
        for pfx in ["crate", "super :: super"] {
            let src = format!("use {pfx} :: {m} :: x;");
            let err = check_pure_core_source(&src, "s.rs", &["custom_shell"]).unwrap_err();
            assert!(err.contains(&format!("forbidden shell module `{m}`")), "{m}: {err}");
        }
    }
}

#[test]
fn checker_rejects_deep_nested_braced_imports_and_collects_only_rs_files() {
    let sh = &["custom_shell"];
    let e1 = check_pure_core_source(
        "use std::{collections::BTreeMap, fmt::Debug, io::{Result, stdin}};",
        "g1.rs",
        sh,
    )
    .unwrap_err();
    assert!(e1.contains("forbidden `std::io::stdin`"), "{e1}");
    let e2 = check_pure_core_source(
        "use crate::{core::inspect::{schema, render}, setup::x};",
        "g2.rs",
        sh,
    )
    .unwrap_err();
    assert!(e2.contains("forbidden shell module `setup`"), "{e2}");
    let e3 =
        check_pure_core_source("use crate::{self as _, custom_shell};", "g3.rs", sh).unwrap_err();
    assert!(e3.contains("forbidden shell module `custom_shell`"), "{e3}");

    let dir = tempfile::tempdir().unwrap();
    fs::create_dir_all(dir.path().join("sub")).unwrap();
    fs::write(dir.path().join("a.rs"), b"").unwrap();
    fs::write(dir.path().join("sub/b.rs"), b"").unwrap();
    fs::write(dir.path().join("sub/note.txt"), b"").unwrap();
    let mut found = Vec::new();
    collect_rs_files(dir.path(), &mut found);
    found.sort();
    assert_eq!(found, vec![dir.path().join("a.rs"), dir.path().join("sub/b.rs")]);
}
