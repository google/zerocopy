// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Compilation of the staged fixture crate and its Miri bridge into an
//! isolated per-group bundle.

use super::*;

pub(super) struct IsolatedMiriBundle {
    pub(super) token: String,
    pub(super) harness_path: PathBuf,
    pub(super) bridge_rlib: PathBuf,
    pub(super) corpus_dir: PathBuf,
}

#[allow(clippy::too_many_arguments)]
fn compile_miri_rlib(
    rustc_bin: &Path,
    miri_sysroot: &Path,
    ld_path: &str,
    path_env: &OsString,
    crate_name: &str,
    src_path: &Path,
    out_rlib: &Path,
    extra_extern: Option<(&str, &Path)>,
    extra_lib_dir: Option<&Path>,
    timeout_secs: u64,
) -> Result<(), String> {
    let mut inv = Invocation::new(rustc_bin, &["--edition=2024", "--target", PINNED_MIRI_TARGET])
        .arg("--sysroot")
        .arg(miri_sysroot)
        .arg("--cfg")
        .arg("miri")
        .arg("-Zalways-encode-mir")
        .arg("-C")
        .arg("opt-level=0")
        .arg("-C")
        .arg("debug-assertions=no")
        .arg("-C")
        .arg("overflow-checks=no")
        .arg("-A")
        .arg("dead_code")
        .arg("--crate-type=lib")
        .arg("--crate-name")
        .arg(crate_name);
    if let Some((dep_name, dep_rlib)) = extra_extern {
        inv = inv.arg("--extern").arg(format!("{dep_name}={}", dep_rlib.display()));
    }
    if let Some(lib_dir) = extra_lib_dir {
        inv = inv.arg("-L").arg(lib_dir);
    }
    inv = inv
        .arg("-o")
        .arg(out_rlib)
        .arg(src_path)
        .env("LD_LIBRARY_PATH", ld_path)
        .env("PATH", path_env);
    if let Some(tmp) = env::var_os("TMPDIR").filter(|v| !v.is_empty()) {
        inv = inv.env("TMPDIR", tmp);
    }

    let work_dir = src_path.parent().unwrap_or_else(|| Path::new("/"));
    let out = run_supervised(&inv, work_dir, timeout_secs, crate_name)?;
    match out.termination {
        Termination::Exited(status) if status.success() => Ok(()),
        other => Err(format!(
            "compile Miri `{crate_name}` crate failed ({}): {}",
            other.describe(),
            String::from_utf8_lossy(&out.stderr).lines().take(6).collect::<Vec<_>>().join(" | ")
        )),
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn build_isolated_miri_group(
    work_root: &Path,
    group_idx: usize,
    source_text: &str,
    group_cases: &[&LitmusCase],
    rustc_bin: &Path,
    miri_sysroot: &Path,
    ld_path: &str,
    path_env: &OsString,
    setup_timeout: Duration,
) -> Result<IsolatedMiriBundle, String> {
    let group_dir = work_root.join(format!("group_{group_idx}"));
    let corpus_dir = group_dir.join("c");
    let bridge_dir = group_dir.join("b");
    fs::create_dir_all(&corpus_dir)
        .map_err(|e| format!("create Miri corpus dir {}: {e}", corpus_dir.display()))?;
    fs::create_dir_all(&bridge_dir)
        .map_err(|e| format!("create Miri bridge dir {}: {e}", bridge_dir.display()))?;

    // Compile `corpus` and `bridge` into separate `.rlib` crates BEFORE
    // generating the secret token or writing `h/harness.rs`, keeping the
    // token strictly inside `h/harness.rs` source literals (never in paths,
    // symbols, args, or stack frame metadata).
    let corpus_src = corpus_dir.join("corpus.rs");
    fs::write(&corpus_src, source_text)
        .map_err(|e| format!("write Miri corpus {}: {e}", corpus_src.display()))?;
    let corpus_rlib = corpus_dir.join("libcorpus.rlib");
    let timeout_secs = setup_timeout.as_secs().max(1);
    compile_miri_rlib(
        rustc_bin,
        miri_sysroot,
        ld_path,
        path_env,
        "corpus",
        &corpus_src,
        &corpus_rlib,
        None,
        None,
        timeout_secs,
    )?;

    let bridge_code = generate_miri_bridge(group_cases)?;
    let bridge_src = bridge_dir.join("bridge.rs");
    fs::write(&bridge_src, &bridge_code)
        .map_err(|e| format!("write Miri bridge {}: {e}", bridge_src.display()))?;
    let bridge_rlib = bridge_dir.join("libbridge.rlib");
    compile_miri_rlib(
        rustc_bin,
        miri_sysroot,
        ld_path,
        path_env,
        "bridge",
        &bridge_src,
        &bridge_rlib,
        Some(("corpus", &corpus_rlib)),
        Some(&corpus_dir),
        timeout_secs,
    )?;

    let mut disallowed = String::with_capacity(source_text.len() + bridge_code.len() + 1);
    disallowed.push_str(source_text);
    disallowed.push('\n');
    disallowed.push_str(&bridge_code);
    let token = fresh_miri_marker_token(&disallowed);

    let harness_code = generate_miri_harness_with_token(group_cases, Some(&token))?;
    let harness_dir = group_dir.join("h");
    fs::create_dir_all(&harness_dir)
        .map_err(|e| format!("create Miri harness dir {}: {e}", harness_dir.display()))?;
    let harness_path = harness_dir.join("harness.rs");
    fs::write(&harness_path, harness_code)
        .map_err(|e| format!("write Miri harness {}: {e}", harness_path.display()))?;

    Ok(IsolatedMiriBundle { token, harness_path, bridge_rlib, corpus_dir })
}
