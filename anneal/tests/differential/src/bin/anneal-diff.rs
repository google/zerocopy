// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! CLI driver for the multi-leg MIR differential oracle (`run` and `fuzz`).

use std::{env, process::ExitCode};
#[cfg(test)]
use std::{fs, path::Path};

#[path = "anneal_diff/corpus.rs"]
mod corpus;
#[path = "anneal_diff/fuzz.rs"]
mod fuzz;
#[path = "anneal_diff/out_path.rs"]
mod out_path;
#[path = "anneal_diff/out_write.rs"]
mod out_write;

use corpus::run_corpus_subcommand;
use fuzz::run_fuzz_subcommand;
use out_path::resolve_and_validate_out_path;
#[cfg(test)]
use out_path::resolve_and_validate_out_path_from;
use out_write::write_out_report_no_symlinks;

fn usage() -> &'static str {
    "Usage:
  anneal-diff run [--manifest <path>] [--capture-bin <path>]
                  [--mir-eval-bin <path>] [--cache-root <path>]
                  [--json] [--self-check-oracle]

  anneal-diff fuzz [--seed <u64>] [--cases <usize>] [--max-stmts <1..=20>]
                   [--ub-ratio <0.0..=0.85>] [--shrink | --no-shrink]
                   [--rustc | --no-rustc] [--capture-bin <path>]
                   [--mir-eval-bin <path>] [--mir-eval-manifest <path>]
                   [--cache-root <path>] [--min-admission-rate <f64>]
                   [--fuel <usize>] [--json] [--out <path>]"
}

fn next_arg(args: &[String], idx: &mut usize, flag: &str) -> Result<String, String> {
    *idx += 1;
    args.get(*idx).cloned().ok_or_else(|| format!("missing argument after {flag}"))
}

fn run_cli(args: &[String]) -> Result<ExitCode, String> {
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        println!("{}", usage());
        return Ok(ExitCode::SUCCESS);
    }
    match args[0].as_str() {
        "run" => run_corpus_subcommand(args),
        "fuzz" => run_fuzz_subcommand(args),
        other => Err(format!("unknown subcommand {other:?}\n\n{}", usage())),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    match run_cli(&args) {
        Ok(code) => code,
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn out_path_creates_real_nested_dirs_and_writes_report() {
        let tmp = tempfile::tempdir().unwrap();
        let base = fs::canonicalize(tmp.path()).unwrap();
        let rel = Path::new("nested/sub/report.json");
        let resolved = resolve_and_validate_out_path_from(rel, &base).unwrap();
        write_out_report_no_symlinks(&resolved, b"{\"ok\":true}\n").unwrap();
        assert_eq!(fs::read_to_string(&resolved).unwrap(), "{\"ok\":true}\n");

        // Overwriting an existing regular file also succeeds cleanly.
        write_out_report_no_symlinks(&resolved, b"{\"ok\":false}\n").unwrap();
        assert_eq!(fs::read_to_string(&resolved).unwrap(), "{\"ok\":false}\n");
    }

    #[cfg(unix)]
    #[test]
    fn out_path_rejects_leaf_symlink_and_symlinked_ancestors_and_traversal() {
        use std::os::unix::fs::symlink;

        let tmp = tempfile::tempdir().unwrap();
        let base = fs::canonicalize(tmp.path()).unwrap();
        let outside = tempfile::tempdir().unwrap();
        let outside_canon = fs::canonicalize(outside.path()).unwrap();

        // 1. Direct leaf symlink.
        let target_file = outside_canon.join("outside.json");
        fs::write(&target_file, "untouched").unwrap();
        let leaf_link = base.join("leaf_link.json");
        symlink(&target_file, &leaf_link).unwrap();
        let err_leaf = resolve_and_validate_out_path_from(&leaf_link, &base).unwrap_err();
        assert!(err_leaf.contains("symlink"), "unexpected error: {err_leaf}");

        // 2. Existing symlinked parent directory (`<sym_dir>/report.json`).
        let sym_dir = base.join("sym_dir");
        symlink(&outside_canon, &sym_dir).unwrap();
        let direct_under_sym = sym_dir.join("report.json");
        let err_anc = resolve_and_validate_out_path_from(&direct_under_sym, &base).unwrap_err();
        assert!(err_anc.contains("ancestor must not be a symlink"), "unexpected: {err_anc}");
        assert!(write_out_report_no_symlinks(&direct_under_sym, b"{}").is_err());
        assert!(!outside_canon.join("report.json").exists());

        // 3. Non-existent nested subdirectories beneath a symlinked ancestor.
        let deep_under_sym = sym_dir.join("new_a/new_b/report.json");
        let err_deep = resolve_and_validate_out_path_from(&deep_under_sym, &base).unwrap_err();
        assert!(err_deep.contains("ancestor must not be a symlink"), "unexpected: {err_deep}");
        assert!(write_out_report_no_symlinks(&deep_under_sym, b"{}").is_err());
        assert!(!outside_canon.join("new_a").exists());

        // 4. Relative path under a symlinked directory and `..` traversal.
        assert!(resolve_and_validate_out_path_from(Path::new("sym_dir/out.json"), &base).is_err());
        assert!(resolve_and_validate_out_path_from(Path::new("real/../out.json"), &base).is_err());
        assert!(resolve_and_validate_out_path_from(Path::new("dir_only/"), &base).is_err());
        assert_eq!(fs::read_to_string(&target_file).unwrap(), "untouched");
    }

    #[cfg(unix)]
    #[test]
    fn write_out_report_dirfd_rejects_leaf_symlink_fifo_and_cleans_up_temp() {
        use std::{
            ffi::CString,
            os::unix::{ffi::OsStrExt as _, fs::symlink},
        };

        let tmp = tempfile::tempdir().unwrap();
        let base = fs::canonicalize(tmp.path()).unwrap();
        let outside = tempfile::tempdir().unwrap();
        let outside_file = fs::canonicalize(outside.path()).unwrap().join("victim.json");
        fs::write(&outside_file, "keep").unwrap();

        let raced_leaf = base.join("raced_leaf.json");
        symlink(&outside_file, &raced_leaf).unwrap();
        let sym_err = write_out_report_no_symlinks(&raced_leaf, b"{\"bad\":1}").unwrap_err();
        assert!(sym_err.contains("symlink"), "{sym_err}");
        assert_eq!(fs::read_to_string(&outside_file).unwrap(), "keep");

        let hard_target = base.join("hard_target.json");
        fs::write(&hard_target, "keep-hard").unwrap();
        let hard_leaf = base.join("hard_leaf.json");
        fs::hard_link(&hard_target, &hard_leaf).unwrap();
        let hard_pre_err = resolve_and_validate_out_path_from(&hard_leaf, &base).unwrap_err();
        assert!(hard_pre_err.contains("hardlink"), "{hard_pre_err}");
        let hard_err = write_out_report_no_symlinks(&hard_leaf, b"{\"bad\":3}").unwrap_err();
        assert!(hard_err.contains("hardlink"), "{hard_err}");
        assert_eq!(fs::read_to_string(&hard_target).unwrap(), "keep-hard");

        let fifo_path = base.join("fifo_out.json");
        let fifo_c = CString::new(fifo_path.as_os_str().as_bytes()).unwrap();
        // SAFETY: `fifo_c` is a valid NUL-terminated path inside `base`.
        assert_eq!(unsafe { libc::mkfifo(fifo_c.as_ptr(), 0o600) }, 0);
        let fifo_err = write_out_report_no_symlinks(&fifo_path, b"{\"bad\":2}").unwrap_err();
        assert!(fifo_err.contains("not a regular file"), "{fifo_err}");

        for entry in fs::read_dir(&base).unwrap() {
            let name = entry.unwrap().file_name().to_string_lossy().into_owned();
            assert!(!name.starts_with(".anneal-diff-tmp-"), "leaked temp file: {name}");
        }
    }

    #[test]
    fn fuzz_subcommand_rejects_simultaneous_mir_eval_bin_and_manifest() {
        let args = vec![
            "fuzz".to_owned(),
            "--mir-eval-bin".to_owned(),
            "/tmp/fake-bin".to_owned(),
            "--mir-eval-manifest".to_owned(),
            "/tmp/Cargo.toml".to_owned(),
        ];
        let err = run_fuzz_subcommand(&args).unwrap_err();
        assert!(err.contains("mutually exclusive"), "{err}");

        let fuel_args = vec![
            "fuzz".to_owned(),
            "--fuel".to_owned(),
            "0".to_owned(),
            "--mir-eval-manifest".to_owned(),
            "/nonexistent/Cargo.toml".to_owned(),
            "--out".to_owned(),
            "/nonexistent/sub/report.json".to_owned(),
        ];
        let fuel_err = run_fuzz_subcommand(&fuel_args).unwrap_err();
        assert!(fuel_err.contains("--fuel"), "{fuel_err}");
    }
}
