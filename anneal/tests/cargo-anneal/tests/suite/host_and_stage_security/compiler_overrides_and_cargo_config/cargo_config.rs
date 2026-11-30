// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Benign `.cargo/config.toml` files and verification under hostile
//! environments and Cargo configs.

use super::*;

/// Crates often ship a `.cargo/config.toml` holding only command aliases
/// (for example `[alias] nightly_docs = ...`). Such files cannot change the
/// compilation the shortcut reproduces, so verification proceeds.
#[test]
fn admits_benign_cargo_config_in_source_root() {
    let staged = new_workspace("anneal-benign-config-").stage().unwrap();
    let work = staged.work_dir();
    write_scalar_baseline(work);
    let lean_dir = work.join("lean");
    let pkg = work.join("benign");
    fs::create_dir_all(&pkg).unwrap();
    fs::write(
        pkg.join("Cargo.toml"),
        "[package]\nname = \"scalar\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
         [lib]\npath = \"lib.rs\"\n",
    )
    .unwrap();
    fs::write(pkg.join("lib.rs"), SCALAR_SOURCE).unwrap();
    write_cargo_config(
        &pkg,
        "# Command shortcuts only.\n[alias]\n\
         nightly_docs = \"doc --no-deps -Zunstable-options -Zrustdoc-scrape-examples\"\n\
         xtask = [\"run\", \"--package\", \"xtask\", \"--\"]\n\n\
         [term]\ncolor = \"auto\"\n\n[doc]\nbrowser = \"firefox\"\n",
    );
    let manifest = pkg.join("Cargo.toml");
    let inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            manifest.as_os_str(),
            OsStr::new("--proof-dir"),
            lean_dir.as_os_str(),
        ]),
    );
    let res = run_verify_inv(&staged, &inv);
    expect_verified(&res, "crate_verified", true);
}

#[test]
fn verifies_under_hostile_environment_and_cargo_configs() {
    let staged = new_workspace("anneal-hostile-env-").stage().unwrap();
    let work = staged.work_dir();
    write_scalar_baseline(work);
    // Keep the subject package outside `work` (`cargo-anneal` cwd) so `work`
    // acts strictly as a hostile working directory rather than an ancestor of
    // the package's `workspace_root` (ancestor compiler overrides are tested
    // in `enforces_ancestor_and_cargo_home_compiler_override_policy`).
    let subject = staged.root_dir().join("subject");
    fs::create_dir_all(subject.join(".cargo")).unwrap();
    fs::write(
        subject.join("Cargo.toml"),
        "[package]\nname = \"scalar\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
         [lib]\npath = \"lib.rs\"\n",
    )
    .unwrap();
    fs::write(subject.join("lib.rs"), SCALAR_SOURCE).unwrap();

    // Plant hostile `.cargo/config.toml` in `work` (`cargo-anneal` cwd) and
    // corrupt shared libraries under `LD_LIBRARY_PATH`.
    fs::create_dir_all(work.join(".cargo")).unwrap();
    fs::write(
        work.join(".cargo/config.toml"),
        "[build]\nrustc-wrapper = \"/bin/false\"\nrustflags = [\"--cfg\", \"evil\"]\n",
    )
    .unwrap();
    let evil_lib = work.join("evil-lib");
    fs::create_dir_all(&evil_lib).unwrap();
    for lib in ["libleanshared.so", "librustc_driver.so"] {
        fs::write(evil_lib.join(lib), b"not an ELF shared library").unwrap();
    }

    let manifest = subject.join("Cargo.toml");
    let lean_dir = work.join("lean");
    let inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            manifest.as_os_str(),
            OsStr::new("--proof-dir"),
            lean_dir.as_os_str(),
        ]),
    )
    .env("XDG_CACHE_HOME", work)
    .env("RUSTC", "/nonexistent/rustc")
    .env("RUSTC_WRAPPER", "/nonexistent/wrapper")
    .env("RUSTC_WORKSPACE_WRAPPER", "/nonexistent/ws-wrapper")
    .env("RUSTFLAGS", "--cfg=hostile")
    .env("CARGO_ENCODED_RUSTFLAGS", "--cfg=hostile")
    .env("RUSTC_LOG", "debug")
    .env("LD_LIBRARY_PATH", &evil_lib)
    .env("LEAN_PATH", work)
    .env("CARGO_TARGET_DIR", "/nonexistent/target");

    let res = run_verify_inv(&staged, &inv);
    let ok = expect_verified(&res, "crate_verified", true);
    assert_eq!(ok.audit["exactType"], true);
    assert!(ok.taint_reasons.is_empty(), "{ok:?}");
}
#[test]
fn admits_extended_benign_cargo_configs_and_clears_hostile_cargo_env() {
    let staged = new_workspace("anneal-ext-cfg-").stage().unwrap();
    let work = staged.work_dir();
    write_scalar_baseline(work);
    let lean_dir = work.join("lean");
    let host_anc = work.join("host-anc");
    let lca = host_anc.join("lca");
    let (ws, member) = (lca.join("ws"), lca.join("member"));
    for d in [host_anc.join(".cargo"), lca.join(".cargo"), ws.clone(), member.join(".cargo")] {
        fs::create_dir_all(d).unwrap();
    }
    fs::write(
        host_anc.join(".cargo/config"),
        "[source.crates-io]\nreplace-with = \"v\"\n[registries.x]\nindex = \"u\"\n\
         [registry]\ndefault = \"x\"\n[net]\nretry = 1\n",
    )
    .unwrap();
    fs::write(
        lca.join(".cargo/config"),
        "[cargo-new]\r\nvcs = \"none\"\r\n[future-incompat-report]\r\nfrequency = \"never\"\r\n",
    )
    .unwrap();
    fs::write(ws.join("Cargo.toml"), "[workspace]\nresolver = \"2\"\nmembers = [\"../member\"]\n")
        .unwrap();
    fs::write(
        member.join("Cargo.toml"),
        "[package]\nname = \"scalar\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
         workspace = \"../ws\"\n[lib]\npath = \"lib.rs\"\n",
    )
    .unwrap();
    fs::write(member.join("lib.rs"), SCALAR_SOURCE).unwrap();
    write_cargo_config(
        &member,
        "[term.progress]\nwhen = 'auto'\nwidth = 80\n\
         [alias]\narr = [\n  \"build\", # c\n  \"--release\",\n]\nempty = []\nneg = -1_000\n",
    );
    let manifest = member.join("Cargo.toml");
    let inv = with_host_cargo_env(
        &staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            manifest.as_os_str(),
            OsStr::new("--proof-dir"),
            lean_dir.as_os_str(),
        ]),
    )
    .env("CARGO_BUILD_RUSTFLAGS", "--cfg=hostile")
    .env("CARGO_BUILD_RUSTC_WRAPPER", "/nonexistent/wrapper")
    .env("CARGO_BUILD_TARGET", "wasm32-unknown-unknown")
    .env("CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS", "--cfg=hostile")
    .env("CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER", "/bin/false")
    .env("RUSTDOCFLAGS", "--cfg=hostile")
    .env("RUSTC_LINKER", "/bin/false")
    .env("CARGO_NET_OFFLINE", "true")
    .env("RUSTUP_TOOLCHAIN", "nonexistent-hostile-tc");
    let res = run_verify_inv(&staged, &inv);
    let ok = expect_verified(&res, "crate_verified", true);
    assert_eq!(ok.audit["exactType"], true);
    assert!(ok.taint_reasons.is_empty(), "{ok:?}");
}

#[test]
fn rejects_workspace_lca_overrides_and_disallowed_cargo_config_syntax() {
    let staged = new_workspace("anneal-cfg-rej-").stage().unwrap();
    let work = staged.work_dir();
    write_scalar_baseline(work);
    let lean_dir = work.join("lean");
    let chk = |manifest: &Path, pat: &str| {
        let inv = with_host_cargo_env(
            &staged,
            verify_invocation(&[
                OsStr::new("--manifest-path"),
                manifest.as_os_str(),
                OsStr::new("--proof-dir"),
                lean_dir.as_os_str(),
            ]),
        );
        let res = run_verify_inv(&staged, &inv);
        expect_failed(&res, 1, "unsupported", Some("cargo"), pat);
    };

    let top = work.join("ws-top");
    let (ws, member) = (top.join("ws"), top.join("member"));
    for d in [top.join(".cargo"), ws.join(".cargo"), member.clone()] {
        fs::create_dir_all(d).unwrap();
    }
    fs::write(ws.join("Cargo.toml"), "[workspace]\nresolver = \"2\"\nmembers = [\"../member\"]\n")
        .unwrap();
    fs::write(
        member.join("Cargo.toml"),
        "[package]\nname = \"scalar\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
         workspace = \"../ws\"\n[lib]\npath = \"lib.rs\"\n",
    )
    .unwrap();
    fs::write(member.join("lib.rs"), SCALAR_SOURCE).unwrap();
    let m_path = member.join("Cargo.toml");
    fs::write(ws.join(".cargo/config"), "[net]\noffline = true\n").unwrap();
    chk(&m_path, "table [net]");
    fs::remove_dir_all(ws.join(".cargo")).unwrap();
    fs::write(top.join(".cargo/config.toml"), "[net]\nretry = 1\n").unwrap();
    chk(&m_path, "table [net]");

    let pkg = work.join("syn-pkg");
    fs::create_dir_all(pkg.join(".cargo")).unwrap();
    fs::write(
        pkg.join("Cargo.toml"),
        "[package]\nname = \"syn\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\
         [lib]\npath = \"lib.rs\"\n",
    )
    .unwrap();
    fs::write(pkg.join("lib.rs"), SCALAR_SOURCE).unwrap();
    let sm = pkg.join("Cargo.toml");
    for (body, pat) in [
        ("\u{feff}[alias]\n".as_bytes(), "byte-order mark"),
        (b"[alias]\nb = \"x\x1b\"\n", "control character"),
        (b"[[alias]]\n", "array of tables"),
        (b"[alias]\nb = { x = 1 }\n", "inline table"),
        (b"[alias]\nb = \"\"\"\nx\"\"\"\n", "multi-line string"),
        (b"[alias]\n[alias]\n", "duplicate table"),
        (b"[alias]\nb = \"x\"\nb = \"y\"\n", "duplicate key"),
        (b"[alias]\nb = [[\"x\"]]\n", "nested array"),
        (b"[alias]\nb = [\"x\"\n", "unterminated array"),
        (b"[alias]\nb = [\"x\" \"y\"]\n", "malformed array"),
        (b"\xff\n", "not UTF-8"),
        (b"[alias]\n\"b\" = \"x\"\n", "unsupported key"),
        (b"[alias]\nb\n", "unrecognized line"),
        (b"[alias]\nb = \"x\" y\n", "unexpected trailing text"),
        (b"[alias]\nb = 0x10\n", "unsupported value"),
        (b"[alias]\nb = \"\\q\"\n", "invalid string escape"),
        (b"[alias]\nb = \"x\n", "unterminated string"),
    ] {
        fs::write(pkg.join(".cargo/config.toml"), body).unwrap();
        chk(&sm, pat);
    }
    let big = format!("[alias]\n{}", "# padding line to overflow max config size\n".repeat(1650));
    fs::write(pkg.join(".cargo/config.toml"), big).unwrap();
    chk(&sm, "larger than");
}
