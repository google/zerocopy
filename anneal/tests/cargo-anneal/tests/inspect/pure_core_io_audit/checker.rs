// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The check that a tokenized pure `core` source names no OS I/O paths.

use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
enum PathRootKind {
    Std,
    StdIo,
    CrateOrSuper,
}

fn check_path_after_colon_colon(
    toks: &[RustTok<'_>],
    idx: usize,
    kind: PathRootKind,
    forbidden_shell_mods: &[&str],
    file_label: &str,
) -> Result<(), String> {
    const FORBIDDEN_STD_MODS: &[&str] = &["fs", "process", "net", "env", "os", "time"];
    const FORBIDDEN_STD_IO: &[&str] = &["stdin", "stdout", "stderr", "Read", "Write"];

    match toks.get(idx) {
        Some(RustTok::Ident(name)) => {
            match kind {
                PathRootKind::CrateOrSuper => {
                    if *name == "super" && matches!(toks.get(idx + 1), Some(RustTok::ColonColon)) {
                        return check_path_after_colon_colon(
                            toks,
                            idx + 2,
                            PathRootKind::CrateOrSuper,
                            forbidden_shell_mods,
                            file_label,
                        );
                    }
                    if forbidden_shell_mods.contains(name) {
                        return Err(format!(
                            "forbidden shell module `{name}` reference in {file_label}"
                        ));
                    }
                }
                PathRootKind::Std => {
                    if FORBIDDEN_STD_MODS.contains(name) {
                        return Err(format!("forbidden `std::{name}` reference in {file_label}"));
                    }
                    if *name == "io" && matches!(toks.get(idx + 1), Some(RustTok::ColonColon)) {
                        return check_path_after_colon_colon(
                            toks,
                            idx + 2,
                            PathRootKind::StdIo,
                            forbidden_shell_mods,
                            file_label,
                        );
                    }
                }
                PathRootKind::StdIo => {
                    if FORBIDDEN_STD_IO.contains(name) {
                        return Err(format!(
                            "forbidden `std::io::{name}` reference in {file_label}"
                        ));
                    }
                }
            }
            Ok(())
        }
        Some(RustTok::LBrace) => {
            let mut depth = 1usize;
            let mut j = idx + 1;
            let mut at_item_start = true;
            while j < toks.len() && depth > 0 {
                if depth == 1 && at_item_start {
                    check_path_after_colon_colon(toks, j, kind, forbidden_shell_mods, file_label)?;
                    at_item_start = false;
                }
                match toks[j] {
                    RustTok::LBrace => depth += 1,
                    RustTok::RBrace => depth -= 1,
                    RustTok::Comma if depth == 1 => at_item_start = true,
                    _ => {}
                }
                j += 1;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

pub(super) fn check_pure_core_source(
    prod: &str,
    file_label: &str,
    extra_shell_mods: &[&str],
) -> Result<(), String> {
    let forbidden_tokens = [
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
    ];
    let mut forbidden_shell_mods: Vec<&str> = vec![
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
    ];
    for m in extra_shell_mods {
        if !forbidden_shell_mods.contains(m) {
            forbidden_shell_mods.push(m);
        }
    }
    for tok in forbidden_tokens {
        if prod.contains(tok) {
            return Err(format!(
                "pure core module {file_label} must not reference forbidden token `{tok}`"
            ));
        }
    }
    let toks = tokenize_rust(prod);
    for i in 0..toks.len() {
        let root_kind = match (&toks[i], toks.get(i + 1)) {
            (RustTok::Ident("std"), Some(RustTok::ColonColon)) => Some(PathRootKind::Std),
            (RustTok::Ident("crate" | "super"), Some(RustTok::ColonColon)) => {
                Some(PathRootKind::CrateOrSuper)
            }
            _ => None,
        };
        if let Some(kind) = root_kind {
            check_path_after_colon_colon(&toks, i + 2, kind, &forbidden_shell_mods, file_label)?;
        }
    }
    Ok(())
}

#[test]
fn check_pure_core_source_accepts_clean_pure_core_paths() {
    let clean = "\
        use std::collections::BTreeMap;\n\
        use std::io::{self, Cursor};\n\
        use crate::model::Foo;\n\
        use super::helpers::Bar;\n\
        pub fn f() -> usize { 1 }\n";
    assert!(check_pure_core_source(clean, "clean.rs", &["custom_shell"]).is_ok());
    assert!(check_pure_core_source("use std::io::Cursor;", "cursor.rs", &[]).is_ok());
}

#[test]
fn check_pure_core_source_rejects_raw_forbidden_tokens() {
    for src in [
        "use std::fs;",
        "use std::process::Command;",
        "use std::net::TcpStream;",
        "use std::env::var;",
        "use std::os::unix;",
        "use std::time::Instant;",
        "fn f() { let _ = std::io::stdin(); }",
        "fn f() { let _ = std::io::stdout(); }",
        "fn f() { let _ = std::io::stderr(); }",
        "use std::io::Read;",
        "use std::io::Write;",
        "fn f() { let _ = libc::getpid(); }",
        "fn f() { let _ = exocrate::foo(); }",
        "fn f() { let _ = clap::Parser; }",
        "fn f() { let _ = tempfile::tempdir(); }",
        "fn f() { let _ = walkdir::WalkDir::new(\".\"); }",
        "fn f() { unsafe { } }",
        "fn f() { unsafe{} }",
    ] {
        let err = check_pure_core_source(src, "raw.rs", &[]).unwrap_err();
        assert!(err.contains("forbidden token"), "{src}: {err}");
    }
}

#[test]
fn check_pure_core_source_rejects_grouped_nested_and_shell_mod_paths() {
    for src in [
        "use std::{collections::BTreeMap, fs as f};",
        "use std::{collections::{BTreeMap, HashMap}, fs};",
        "use std::{collections::BTreeMap, process};",
        "use std::{collections::BTreeMap, net};",
        "use std::{collections::BTreeMap, env};",
        "use std::{collections::BTreeMap, os::unix};",
        "use std::{collections::BTreeMap, time::Duration};",
    ] {
        let err = check_pure_core_source(src, "std_mod.rs", &[]).unwrap_err();
        assert!(err.contains("forbidden `std::"), "{src}: {err}");
    }
    for src in [
        "use std::io::{Cursor, Read};",
        "use std::io::{Cursor, Write};",
        "use std::io::{Cursor, stdin};",
        "use std::io::{Cursor, stdout};",
        "use std::io::{Cursor, stderr};",
        "use std::{collections::BTreeMap, io::{Cursor, Write}};",
    ] {
        let err = check_pure_core_source(src, "std_io.rs", &[]).unwrap_err();
        assert!(err.contains("forbidden `std::io::"), "{src}: {err}");
    }
    for src in [
        "use crate::sandbox::run;",
        "use super::super::verify::check;",
        "use crate::{core, custom_shell};",
        "use super::{core, custom_shell::run};",
    ] {
        let err =
            check_pure_core_source(src, "shell.rs", &["custom_shell", "custom_shell"]).unwrap_err();
        assert!(err.contains("forbidden shell module"), "{src}: {err}");
    }
}
