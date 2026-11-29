// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `anneal-scaffold`: writes or checks an identity-keyed `AutoScaffold.lean`.

use std::{
    path::{Component, Path, PathBuf},
    process::ExitCode,
};

mod fs_io;

use self::fs_io::{aliases, read_capture, read_regular, write_output};

const USAGE: &str = "\
usage: anneal-scaffold --capture FILE (--out FILE | --check FILE) [--module NAME]

Renders an identity-keyed Lean scaffold for the bodies in a capture.

  --capture FILE  The capture's capture.json.
  --out FILE      Write the scaffold to FILE.
  --check FILE    Exit 1 unless FILE already matches the scaffold byte for byte.
  --module NAME   The Lean module and namespace name (default AutoScaffold).

Paths must not contain `..` components or name symlinks. Exit status: 0 on
success, 1 on a failed --check or an unusable capture, 2 on usage or I/O
errors.";

/// The largest capture accepted, so a wrong path cannot exhaust memory.
const MAX_CAPTURE_BYTES: u64 = 512 * 1024 * 1024;

enum Mode {
    Write(PathBuf),
    Check(PathBuf),
}

enum Failure {
    /// A failed check or an unusable capture (exit 1).
    Rejected(String),
    /// A usage or I/O error (exit 2).
    Usage(String),
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(Failure::Rejected(msg)) => {
            eprintln!("anneal-scaffold: {msg}");
            ExitCode::from(1)
        }
        Err(Failure::Usage(msg)) => {
            eprintln!("anneal-scaffold: {msg}");
            ExitCode::from(2)
        }
    }
}

fn run() -> Result<(), Failure> {
    // Paths need not be UTF-8, so read arguments as `OsString`s.
    let mut args = std::env::args_os().skip(1);
    let mut capture = None;
    let mut mode = None;
    let mut module = String::from("AutoScaffold");
    while let Some(arg) = args.next() {
        let mut value = |flag: &str| {
            args.next().ok_or_else(|| Failure::Usage(format!("{flag} needs a value\n\n{USAGE}")))
        };
        match arg.to_str() {
            Some("-h" | "--help") => {
                println!("{USAGE}");
                return Ok(());
            }
            Some("--capture") => capture = Some(PathBuf::from(value("--capture")?)),
            Some("--out") => set_mode(&mut mode, Mode::Write(value("--out")?.into()))?,
            Some("--check") => set_mode(&mut mode, Mode::Check(value("--check")?.into()))?,
            Some("--module") => {
                module = value("--module")?
                    .into_string()
                    .map_err(|_| Failure::Usage(format!("--module must be UTF-8\n\n{USAGE}")))?;
            }
            _ => {
                return Err(Failure::Usage(format!(
                    "unknown argument `{}`\n\n{USAGE}",
                    arg.to_string_lossy()
                )));
            }
        }
    }
    let capture =
        capture.ok_or_else(|| Failure::Usage(format!("--capture is required\n\n{USAGE}")))?;
    let mode = mode
        .ok_or_else(|| Failure::Usage(format!("one of --out or --check is required\n\n{USAGE}")))?;
    anneal_scaffold::validate_module_name(&module).map_err(|e| Failure::Usage(e.0))?;
    if let Mode::Write(out) = &mode {
        if aliases(&capture, out) {
            return Err(Failure::Usage(format!(
                "--out {} names the --capture file",
                out.display()
            )));
        }
    }
    let text = read_capture(&capture)?;
    let scaffold = anneal_scaffold::render(&text, &module)
        .map_err(|e| Failure::Rejected(format!("{}: {e}", capture.display())))?;
    match mode {
        Mode::Write(out) => write_output(&out, &scaffold),
        Mode::Check(path) => {
            let path = path.as_path();
            // A missing file is stale, not an error.
            let current = read_regular(path)?.unwrap_or_default();
            if current == scaffold.as_bytes() {
                Ok(())
            } else {
                Err(Failure::Rejected(format!(
                    "{} is stale; regenerate it with --out",
                    path.display()
                )))
            }
        }
    }
}

fn set_mode(slot: &mut Option<Mode>, mode: Mode) -> Result<(), Failure> {
    if slot.replace(mode).is_some() {
        return Err(Failure::Usage(format!("give exactly one of --out or --check\n\n{USAGE}")));
    }
    Ok(())
}

/// Refuse `..` components, which could leave the directory the caller named.
fn check_path(path: &Path) -> Result<(), Failure> {
    if path.as_os_str().is_empty() || path.components().any(|c| c == Component::ParentDir) {
        return Err(Failure::Usage(format!(
            "path must be non-empty and contain no `..` component: {}",
            path.display()
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn assert_usage(res: Result<(), Failure>, expected_substr: &str) {
        match res {
            Err(Failure::Usage(msg)) => {
                assert!(
                    msg.contains(expected_substr),
                    "expected substring {expected_substr:?} in Usage({msg:?})"
                );
            }
            Err(Failure::Rejected(msg)) => panic!("expected Failure::Usage, got Rejected({msg:?})"),
            Ok(()) => panic!("expected Failure::Usage, got Ok(())"),
        }
    }

    #[test]
    fn set_mode_accepts_first_mode_and_rejects_conflicting_or_duplicate_modes() {
        let mut write_slot = None;
        assert!(set_mode(&mut write_slot, Mode::Write(PathBuf::from("out.lean"))).is_ok());
        assert!(matches!(write_slot, Some(Mode::Write(ref p)) if p == Path::new("out.lean")));

        let mut check_slot = None;
        assert!(set_mode(&mut check_slot, Mode::Check(PathBuf::from("chk.lean"))).is_ok());
        assert!(matches!(check_slot, Some(Mode::Check(ref p)) if p == Path::new("chk.lean")));

        for (initial, second) in [
            (Mode::Write("a.lean".into()), Mode::Check("b.lean".into())),
            (Mode::Write("a.lean".into()), Mode::Write("b.lean".into())),
            (Mode::Check("a.lean".into()), Mode::Write("b.lean".into())),
            (Mode::Check("a.lean".into()), Mode::Check("b.lean".into())),
        ] {
            let mut slot = Some(initial);
            let res = set_mode(&mut slot, second);
            assert_usage(res, "give exactly one of --out or --check");
        }

        let mut dup_slot = None;
        assert!(set_mode(&mut dup_slot, Mode::Write("a.lean".into())).is_ok());
        assert_usage(set_mode(&mut dup_slot, Mode::Check("b.lean".into())), USAGE);
    }

    #[test]
    fn check_path_rejects_empty_and_parent_dirs_while_accepting_normal_paths() {
        for bad in ["", "..", "../out.lean", "a/../b.lean", "a/.."] {
            let res = check_path(Path::new(bad));
            assert_usage(res, "path must be non-empty and contain no `..` component:");
            if !bad.is_empty() {
                assert_usage(check_path(Path::new(bad)), bad);
            }
        }

        for good in ["AutoScaffold.lean", "./dir/AutoScaffold.lean", "/tmp/a..b/out.lean"] {
            assert!(check_path(Path::new(good)).is_ok(), "expected {good:?} to be accepted");
        }
    }

    #[test]
    fn constants_pin_usage_flags_and_capture_limit() {
        assert_eq!(MAX_CAPTURE_BYTES, 512 * 1024 * 1024);
        for required in ["--capture", "--out", "--check", "--module"] {
            assert!(USAGE.contains(required), "USAGE missing {required}");
        }
    }
}
