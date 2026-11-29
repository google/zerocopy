// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Lean/capture tool invocation builders, import parsing, and command
//! supervision.

use super::*;

pub(super) fn apply_lean_env_with_env(
    mut inv: Invocation,
    lean_bin: &Path,
    lean_path: &str,
    fallback_temp: Option<&Path>,
    get_env: impl Fn(&str) -> Option<OsString>,
) -> Invocation {
    if !lean_path.is_empty() {
        inv = inv.env("LEAN_PATH", lean_path);
    }
    if let Some(dylib_env) = get_env(DYLIB_PATH_ENV_VAR).filter(|v| !v.is_empty()) {
        inv = inv.env(DYLIB_PATH_ENV_VAR, dylib_env);
    } else if let Some(lib_dir) =
        lean_bin.parent().and_then(Path::parent).map(|p| p.join("lib/lean"))
        && lib_dir.is_dir()
    {
        inv = inv.env(DYLIB_PATH_ENV_VAR, lib_dir);
    }
    forward_standard_tool_env_with_env(inv, fallback_temp, get_env)
}

/// Build the clean-environment `lean` compiler/evaluator [`Invocation`],
/// preserving platform temporary/profile/toolchain variables and falling back
/// to `fallback_temp` if no temp variable is set.
pub fn build_lean_invocation_with_env(
    lean_bin: &Path,
    lean_path: &str,
    extra_args: &[OsString],
    fallback_temp: Option<&Path>,
    get_env: impl Fn(&str) -> Option<OsString>,
) -> Invocation {
    let mut inv = Invocation::new(lean_bin, LEAN_COMPILE_FLAGS);
    for a in extra_args {
        inv = inv.arg(a);
    }
    apply_lean_env_with_env(inv, lean_bin, lean_path, fallback_temp, get_env)
}

pub(super) fn build_lean_invocation(
    lean_bin: &Path,
    lean_path: &str,
    extra_args: &[OsString],
) -> Invocation {
    build_lean_invocation_with_env(lean_bin, lean_path, extra_args, None, |k| env::var_os(k))
}

/// Build the clean-environment `anneal-rustc-capture` [`Invocation`],
/// preserving host temporary/profile/Windows OS variables and falling back to
/// `fallback_temp` if no temp variable is set.
#[allow(clippy::too_many_arguments)]
pub fn build_capture_invocation_with_env(
    capture_bin: &Path,
    src_path: &Path,
    crate_name: &str,
    host_target: &str,
    out_dir: &Path,
    rust_sysroot: &Path,
    dylib_search_path: &OsStr,
    child_path: &OsStr,
    select_fns: &[String],
    fallback_temp: Option<&Path>,
    get_env: impl Fn(&str) -> Option<OsString>,
) -> Invocation {
    let mut cap_inv = Invocation::new(capture_bin, &["capture"])
        .arg("--crate-root")
        .arg(src_path)
        .arg("--crate-name")
        .arg(crate_name)
        .arg("--target")
        .arg(host_target)
        .arg("--out-dir")
        .arg(out_dir)
        .arg("--sysroot")
        .arg(rust_sysroot)
        .arg("--source-file")
        .arg(src_path)
        .env(DYLIB_PATH_ENV_VAR, dylib_search_path)
        .env("PATH", child_path);
    for sel in select_fns {
        cap_inv = cap_inv.arg("--select").arg(sel);
    }
    forward_platform_temp_and_profile_env_with_env(cap_inv, fallback_temp, get_env)
}

/// Build the clean-environment Cargo invocation used to compile
/// `anneal-rustc-capture`, preserving host temporary/profile/toolchain
/// variables alongside pinned `rustup` toolchain metadata.
#[allow(clippy::too_many_arguments)]
pub fn build_capture_cargo_invocation_with_env(
    cargo_bin: &Path,
    manifest_path: &Path,
    target_dir: &Path,
    rustc_bin: &Path,
    rust_sysroot: &Path,
    dylib_search_path: &OsStr,
    child_path: &OsStr,
    fallback_temp: Option<&Path>,
    get_env: impl Fn(&str) -> Option<OsString>,
) -> Invocation {
    let mut inv = Invocation::new(cargo_bin, &["build", "--offline", "--locked"])
        .arg("--manifest-path")
        .arg(manifest_path)
        .arg("-p")
        .arg("anneal-rustc-capture")
        .arg("--bin")
        .arg("anneal-rustc-capture")
        .arg("--target-dir")
        .arg(target_dir)
        .env("RUSTC", rustc_bin)
        .env(DYLIB_PATH_ENV_VAR, dylib_search_path)
        .env("PATH", child_path);
    if is_rustup_proxy_executable(cargo_bin) {
        let (rustup_home, rustup_toolchain) =
            resolve_rustup_env_for_sysroot_with_env(rust_sysroot, &get_env);
        if let Some(rh) = rustup_home {
            inv = inv.env("RUSTUP_HOME", rh);
        }
        if let Some(rt) = rustup_toolchain {
            inv = inv.env("RUSTUP_TOOLCHAIN", rt);
        }
    }
    forward_standard_tool_env_with_env(inv, fallback_temp, get_env)
}

pub(super) fn parse_lean_header_imports(src_text: &str) -> Vec<String> {
    let mut out = Vec::new();
    for line in src_text.lines() {
        let trimmed = line.split("--").next().unwrap_or("").trim();
        if trimmed.is_empty() {
            continue;
        }
        let tokens: Vec<&str> = trimmed.split_whitespace().collect();
        if let Some(imp_pos) = tokens.iter().position(|t| *t == "import")
            && tokens[..imp_pos].iter().all(|t| matches!(*t, "public" | "private" | "meta"))
        {
            for &tok in &tokens[imp_pos + 1..] {
                if tok == "all" {
                    continue;
                }
                if tok.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | '\'')) {
                    out.push(tok.to_string());
                }
            }
        }
    }
    out
}

pub(super) fn run_supervised_cmd(
    inv: &Invocation,
    work_dir: &Path,
    timeout_secs: u64,
) -> Result<ProcessOutcome, String> {
    run_supervised_with_prefix("anneal-itree-lean-sup-", inv, Some(work_dir), timeout_secs)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn apply_and_build_lean_invocation_cover_lean_path_dylib_and_flags() {
        let tmp = tempfile::tempdir().unwrap();
        let lean_bin = tmp.path().join("bin/lean");
        let lib_lean = tmp.path().join("lib/lean");
        fs::create_dir_all(lean_bin.parent().unwrap()).unwrap();
        fs::create_dir_all(&lib_lean).unwrap();

        let dylib_key = OsStr::new(DYLIB_PATH_ENV_VAR);
        let base_args: Vec<OsString> = LEAN_COMPILE_FLAGS.iter().map(OsString::from).collect();
        let extra = [OsString::from("--run"), OsString::from("Main.lean")];
        let inv = build_lean_invocation_with_env(
            &lean_bin,
            "/p/a:/p/b",
            &extra,
            Some(tmp.path()),
            |_| None,
        );
        assert_eq!(inv.executable, lean_bin);
        assert_eq!(inv.arguments, [base_args.as_slice(), &extra].concat());
        assert_eq!(inv.environment.get(OsStr::new("LEAN_PATH")).unwrap(), "/p/a:/p/b");
        assert_eq!(inv.environment.get(dylib_key).unwrap(), lib_lean.as_os_str());
        assert_eq!(inv.environment.get(OsStr::new("TMPDIR")).unwrap(), tmp.path().as_os_str());

        let over = build_lean_invocation_with_env(&lean_bin, "", &[], None, |k| {
            (k == DYLIB_PATH_ENV_VAR).then(|| OsString::from("/override/lib"))
        });
        assert!(!over.environment.contains_key(OsStr::new("LEAN_PATH")));
        assert_eq!(over.environment.get(dylib_key).unwrap(), "/override/lib");
        assert_eq!(over.arguments, base_args);
    }

    #[test]
    fn build_capture_and_cargo_invocations_encode_args_and_env() {
        let tmp = tempfile::tempdir().unwrap();
        let (cap_bin, src) = (tmp.path().join("anneal-rustc-capture"), tmp.path().join("lib.rs"));
        let (out, sysroot) = (tmp.path().join("out"), tmp.path().join("sysroot"));
        let selects = vec!["foo".to_string(), "bar".to_string()];
        let cap = build_capture_invocation_with_env(
            &cap_bin,
            &src,
            "my_crate",
            "x86_64-unknown-linux-gnu",
            &out,
            &sysroot,
            OsStr::new("/lib/a:/lib/b"),
            OsStr::new("/bin"),
            &selects,
            Some(tmp.path()),
            |_| None,
        );
        assert_eq!(cap.executable, cap_bin);
        let args: Vec<&str> = cap.arguments.iter().map(|s| s.to_str().unwrap()).collect();
        assert_eq!(args[0], "capture");
        assert!(args.windows(2).any(|w| w == ["--crate-name", "my_crate"]));
        assert!(args.windows(2).any(|w| w == ["--target", "x86_64-unknown-linux-gnu"]));
        assert!(args.ends_with(&["--select", "foo", "--select", "bar"]));
        assert_eq!(cap.environment.get(OsStr::new(DYLIB_PATH_ENV_VAR)).unwrap(), "/lib/a:/lib/b");
        assert_eq!(cap.environment.get(OsStr::new("PATH")).unwrap(), "/bin");

        let (cargo_bin, manifest) = (tmp.path().join("cargo"), tmp.path().join("Cargo.toml"));
        let (target_dir, rustc) = (tmp.path().join("target"), tmp.path().join("rustc"));
        let c_inv = build_capture_cargo_invocation_with_env(
            &cargo_bin,
            &manifest,
            &target_dir,
            &rustc,
            &sysroot,
            OsStr::new("/lib"),
            OsStr::new("/bin"),
            None,
            |_| None,
        );
        assert_eq!(c_inv.executable, cargo_bin);
        let c_args: Vec<&str> = c_inv.arguments.iter().map(|s| s.to_str().unwrap()).collect();
        assert!(c_args.starts_with(&["build", "--offline", "--locked"]));
        assert!(c_args.windows(2).any(|w| w == ["-p", "anneal-rustc-capture"]));
        assert_eq!(c_inv.environment.get(OsStr::new("RUSTC")).unwrap(), rustc.as_os_str());
        assert!(!c_inv.environment.contains_key(OsStr::new("RUSTUP_HOME")));
    }

    #[test]
    fn parse_lean_header_imports_handles_modifiers_all_and_comments() {
        let src = "\
-- import Ignored.Line
  import Init.Core -- inline comment
public import all Foo.Bar
private meta import Baz_1'
import Bad;Ident Good.Mod
def x := import Ignored.NonModifier
";
        assert_eq!(parse_lean_header_imports(src), ["Init.Core", "Foo.Bar", "Baz_1'", "Good.Mod"]);
    }
}
