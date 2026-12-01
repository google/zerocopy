// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Toolchain discovery, workspace staging, and verify invocation helpers.

use std::{
    env,
    ffi::OsStr,
    fs,
    path::{Path, PathBuf},
    sync::OnceLock,
    time::Duration,
};

use anneal_testkit::{
    ExecutedRun, Invocation, StagedWorkspace, ToolchainEnv, ToolchainMode, VerifyReceipt,
    WorkspaceBuilder, workspace::Building,
};
use sha2::{Digest, Sha256};

/// Per-invocation timeout for end-to-end `cargo-anneal` runs. Pinned runs
/// decide each target with both `TrustedBoundary.lean` replay and the NDJSON
/// comparator, which together take about 1.5 times as long as replay alone.
pub const DEFAULT_TIMEOUT: Duration = Duration::from_secs(300);

pub const SCALAR_SPEC: &str =
    include_str!("../../../../../trusted/cargo-anneal/assets/scalar/Spec.lean");
pub const SCALAR_PROOF: &str =
    include_str!("../../../../../trusted/cargo-anneal/assets/scalar/Proof.lean");
pub const SCALAR_SOURCE: &str =
    include_str!("../../../../../trusted/cargo-anneal/assets/scalar/lib.rs");
pub const SCALAR_UNSUPPORTED: &str = include_str!("../../../../corpora/scalar/unsupported.rs");
pub const SCALAR_DEPENDENCY: &str = include_str!("../../../../corpora/scalar/dependency.rs");

/// Returns the cached workspace toolchain paths, discovering the workspace
/// `cargo-anneal-test-bin` binary alongside ambient or sibling `capture`,
/// `lean`, and `sysroot` paths.
pub fn workspace_tools() -> &'static ToolchainEnv {
    static TOOLS: OnceLock<ToolchainEnv> = OnceLock::new();
    TOOLS.get_or_init(|| {
        let cli_bin = PathBuf::from(env!("CARGO_BIN_EXE_cargo-anneal-test-bin"));
        ToolchainEnv::resolve(ToolchainMode::WorkspaceBuild {
            cli_bin: Some(cli_bin),
            capture_bin: None,
            auditor_bin: None,
        })
        .expect("resolve workspace toolchain environment")
    })
}

/// Returns the `anneal/` workspace crate root.
pub fn anneal_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("canonicalize anneal root")
}

/// Returns the declarative corpus root (`anneal/tests/corpora`).
pub fn corpora_dir() -> PathBuf {
    anneal_root().join("tests/corpora")
}

/// Returns a path inside `anneal/tests/corpora`.
pub fn corpus_path(rel: &str) -> PathBuf {
    corpora_dir().join(rel)
}

/// Computes lowercase hex SHA-256 of `bytes`.
pub fn sha256_hex(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    format!("{:x}", hasher.finalize())
}

/// Creates a new isolated workspace builder with the suite's default timeout.
pub fn new_workspace(prefix: &str) -> WorkspaceBuilder<Building> {
    WorkspaceBuilder::new(prefix, DEFAULT_TIMEOUT).expect("create workspace builder")
}

/// Stages all `(relative_path, bytes)` entries into a fresh `StagedWorkspace`.
pub fn stage_work_files(prefix: &str, files: &[(&str, &[u8])]) -> StagedWorkspace {
    let mut builder = new_workspace(prefix);
    for (rel, bytes) in files {
        builder.write_work_file(rel, bytes).expect("write work file");
    }
    builder.stage().expect("stage workspace")
}

/// Runs `cargo-anneal verify` via `StagedWorkspace::run_verify` using `&str`
/// arguments, propagating workspace tool flags (`--capture`, `--sysroot`,
/// `--lean`).
pub fn run_verify_strs(staged: &StagedWorkspace, args: &[&str]) -> ExecutedRun<VerifyReceipt> {
    let os_args: Vec<&OsStr> = args.iter().map(OsStr::new).collect();
    staged.run_verify(workspace_tools(), &os_args).expect("execute cargo-anneal verify")
}

/// Constructs a `cargo-anneal verify` [`Invocation`] pinned to test tools.
pub fn verify_invocation(args: &[&OsStr]) -> Invocation {
    let tools = workspace_tools();
    let cli = tools.cli.as_deref().expect("workspace cli binary");
    let capture = tools.capture.as_deref().expect("workspace capture binary");
    let mut inv = Invocation::new(cli, &["verify", "--format", "json"])
        .arg("--capture")
        .arg(capture)
        .arg("--lean")
        .arg(&tools.lean)
        .arg("--sysroot")
        .arg(&tools.sysroot);
    for arg in args {
        inv = inv.arg(arg);
    }
    inv
}

/// Forwards host env vars needed by `cargo metadata` in shortcut runs while
/// isolating `CARGO_HOME` to a clean directory under the test's staged
/// workspace so ambient developer `~/.cargo/config.toml` cannot pollute tests.
pub fn with_host_cargo_env(staged: &StagedWorkspace, mut inv: Invocation) -> Invocation {
    for key in ["PATH", "HOME", "RUSTUP_HOME", "TMPDIR"] {
        if let Some(val) = env::var_os(key) {
            inv = inv.env(key, val);
        }
    }
    let cargo_home = staged.root_dir().join("cargo-home");
    fs::create_dir_all(&cargo_home).expect("create isolated CARGO_HOME");
    inv.env("CARGO_HOME", cargo_home)
}

/// Executes a pre-built `verify` command and parses its Schema v3 receipt.
pub fn run_verify_inv(staged: &StagedWorkspace, inv: &Invocation) -> ExecutedRun<VerifyReceipt> {
    let raw = staged.exec(inv).expect("execute cargo-anneal verify");
    let receipt = VerifyReceipt::from_json_slice(&raw.process.stdout).unwrap_or_else(|err| {
        panic!("parse verify receipt failed: {err}\n{}", raw.process.describe())
    });
    ExecutedRun { output: receipt, process: raw.process }
}

/// Wraps [`SCALAR_SPEC`]'s copyright header around `imports` and `decls`.
pub fn lean_source(imports: &str, declarations: &str) -> String {
    let (header, _) = SCALAR_SPEC.split_once("module\nprelude").expect("scalar Spec.lean header");
    format!("{header}prelude\n{imports}\n\n{declarations}\n")
}

/// Wraps [`SCALAR_SPEC`]'s copyright header in a `module`-mode Lean source.
pub fn lean_module_source(imports: &str, declarations: &str) -> String {
    let (header, _) = SCALAR_SPEC.split_once("module\nprelude").expect("scalar Spec.lean header");
    format!("{header}module\nprelude\n{imports}\n\n{declarations}\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn root_corpora_and_corpus_paths_resolve_canonical_repo_files() {
        let root = anneal_root();
        assert!(root.is_absolute());
        assert_eq!(root, root.canonicalize().expect("canonicalize root"));
        assert!(root.join("Cargo.toml").is_file());

        let corpora = corpora_dir();
        assert_eq!(corpora, root.join("tests/corpora"));
        assert!(corpora.is_dir());

        let path = corpus_path("scalar/unsupported.rs");
        assert_eq!(path, corpora.join("scalar/unsupported.rs"));
        assert_eq!(fs::read_to_string(path).expect("read corpus file"), SCALAR_UNSUPPORTED);
    }

    #[test]
    fn sha256_hex_matches_known_lowercase_digests() {
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    #[test]
    fn new_workspace_and_stage_work_files_stage_isolated_files() {
        let mut custom = new_workspace("ws-builder");
        custom.write_work_file("nested/a.txt", b"hello").expect("write custom file");
        let custom_staged = custom.stage().expect("stage custom workspace");
        assert_eq!(
            fs::read(custom_staged.work_dir().join("nested/a.txt")).expect("read custom file"),
            b"hello"
        );
        assert!(custom_staged.root_dir().join("run.json").is_file());

        let empty = stage_work_files("ws-empty", &[]);
        assert!(empty.work_dir().is_dir());

        let staged = stage_work_files(
            "ws-files",
            &[("Cargo.toml", b"[package]\nname = \"p\"\n"), ("src/lib.rs", b"pub fn f() {}\n")],
        );
        assert_eq!(
            fs::read(staged.work_dir().join("Cargo.toml")).expect("read Cargo.toml"),
            b"[package]\nname = \"p\"\n"
        );
        assert_eq!(
            fs::read(staged.work_dir().join("src/lib.rs")).expect("read src/lib.rs"),
            b"pub fn f() {}\n"
        );
    }

    #[test]
    fn with_host_cargo_env_forwards_host_vars_and_isolates_cargo_home() {
        let staged = stage_work_files("host-cargo-env", &[]);
        let inv = with_host_cargo_env(
            &staged,
            Invocation::new("/bin/true", &[]).env("CARGO_HOME", "/ambient/polluted"),
        );
        let cargo_home = staged.root_dir().join("cargo-home");
        assert!(cargo_home.is_dir());
        assert_eq!(
            inv.environment.get(OsStr::new("CARGO_HOME")).map(AsRef::as_ref),
            Some(cargo_home.as_os_str())
        );
        for key in ["PATH", "HOME", "RUSTUP_HOME", "TMPDIR"] {
            assert_eq!(
                inv.environment.get(OsStr::new(key)),
                env::var_os(key).as_ref(),
                "env key {key} mismatch"
            );
        }
    }

    #[test]
    fn lean_source_helpers_preserve_header_and_toggle_module_mode() {
        let (expected_header, _) =
            SCALAR_SPEC.split_once("module\nprelude").expect("scalar Spec.lean header");
        let plain = lean_source("import Foo", "def x : Nat := 1");
        let modular = lean_module_source("import Foo", "def x : Nat := 1");
        assert_eq!(plain, format!("{expected_header}prelude\nimport Foo\n\ndef x : Nat := 1\n"));
        assert_eq!(
            modular,
            format!("{expected_header}module\nprelude\nimport Foo\n\ndef x : Nat := 1\n")
        );
        assert!(!plain.contains("\nmodule\nprelude\n"));
    }
}
