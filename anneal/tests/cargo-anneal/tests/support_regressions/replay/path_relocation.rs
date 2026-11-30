// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Path relocation and `TMPDIR` resolution in command replay.

use super::super::*;

#[cfg(unix)]
pub(super) fn relative_tmpdir_records_absolute_paths_and_replays_moved_evidence() {
    let fixture = tempfile::tempdir().unwrap();
    fs::create_dir(fixture.path().join("actual-temp")).unwrap();
    std::os::unix::fs::symlink("actual-temp", fixture.path().join("relative-temp")).unwrap();
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "relative_tmpdir_child_fixture",
            "--ignored",
            "--nocapture",
        ])
        .env("TMPDIR", "relative-temp")
        .env("ANNEAL_SUPPORT_PYTHON", python())
        .current_dir(fixture.path())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    if child
        .wait_timeout(Duration::from_secs(10))
        .unwrap()
        .is_none()
    {
        child.kill().unwrap();
        child.wait().unwrap();
        panic!("relative TMPDIR fixture exceeded the test's outer deadline");
    }
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("test relative_tmpdir_child_fixture ... ok"),
        "fixture did not run: {output:?}"
    );
    assert!(stdout.contains("1 passed; 0 failed"), "{output:?}");
}

pub(super) fn moved_replay_relocates_owned_paths_and_preserves_literal_values() {
    let python = python();
    let run = run_directory();
    let root = run.path().to_path_buf();
    let mut case = run.case("replay").unwrap();
    case.write("run.json", b"legitimate case fixture").unwrap();
    case.write("input/tree/value", b"owned input").unwrap();
    case.write(
        "inspect.py",
        br#"import json, os, pathlib, sys
print(json.dumps({
    'arguments': sys.argv[1:],
    'environment': dict(os.environ),
    'cwd': os.getcwd(),
    'input': pathlib.Path(sys.argv[1]).read_text(),
    'stdin': sys.stdin.read(),
}))
"#,
    )
    .unwrap();
    let script = case.path().join("inspect.py");
    let input = case.path().join("input/tree/value");
    let sibling = format!("{}-archive/value", root.display());
    let literal = format!("prefix {} suffix", input.display());
    let option = format!("--literal={}", input.display());
    let trailing = format!(
        "{}{}",
        case.path().join("input/tree").display(),
        std::path::MAIN_SEPARATOR
    );
    let repeated = format!("{trailing}{}", std::path::MAIN_SEPARATOR);
    let mut invocation = Invocation::new(
        &python,
        &[
            script.to_str().unwrap(),
            input.to_str().unwrap(),
            &sibling,
            &literal,
            &option,
            root.to_str().unwrap(),
            &trailing,
            &repeated,
        ],
    );
    invocation
        .environment
        .insert("OWNED".into(), input.display().to_string().into());
    invocation
        .environment
        .insert("SIBLING".into(), sibling.clone().into());
    invocation
        .environment
        .insert("LITERAL".into(), literal.clone().into());
    invocation
        .environment
        .insert("OWNED_DIRECTORY".into(), trailing.clone().into());
    let outcome = case.run(&invocation).unwrap();
    outcome.expect_code(0).unwrap();
    let original: Value = serde_json::from_slice(&outcome.stdout).unwrap();
    assert_eq!(original["stdin"], "");
    assert_eq!(original["arguments"][5], trailing);
    assert_eq!(original["arguments"][6], repeated);

    let diagnostics = tempfile::tempdir().unwrap();
    let error = run
        .finish(Err("retain replay".into()), Some(diagnostics.path()))
        .unwrap_err();
    assert!(error.contains("evidence exported to"));
    let exported = diagnostics.path().join(root.file_name().unwrap());
    let moved = diagnostics.path().join("moved evidence");
    fs::rename(exported, &moved).unwrap();
    fs::remove_dir_all(&root).unwrap();

    let output = replay(
        &python,
        &moved.join("cases/replay/commands/0000/reproduce.py"),
        b"interactive input must not reach the replayed child",
    );
    assert!(output.status.success(), "{output:?}");
    let observed: Value = serde_json::from_slice(&output.stdout).unwrap();
    let moved_input = moved.join("cases/replay/input/tree/value");
    assert_eq!(observed["arguments"][0], moved_input.to_str().unwrap());
    assert_eq!(observed["arguments"][1], sibling);
    assert_eq!(observed["arguments"][2], literal);
    assert_eq!(observed["arguments"][3], option);
    assert_eq!(observed["arguments"][4], moved.to_str().unwrap());
    let moved_directory = format!(
        "{}{}",
        moved.join("cases/replay/input/tree").display(),
        std::path::MAIN_SEPARATOR
    );
    assert_eq!(observed["arguments"][5], moved_directory);
    assert_eq!(
        observed["arguments"][6],
        format!("{moved_directory}{}", std::path::MAIN_SEPARATOR)
    );
    assert_eq!(observed["environment"]["OWNED_DIRECTORY"], moved_directory);
    assert_eq!(
        observed["environment"]["OWNED"],
        moved_input.to_str().unwrap()
    );
    assert_eq!(observed["environment"]["SIBLING"], sibling);
    assert_eq!(observed["environment"]["LITERAL"], literal);
    assert_eq!(
        observed["cwd"],
        moved.join("cases/replay").to_str().unwrap()
    );
    assert_eq!(observed["input"], "owned input");
    assert_eq!(observed["stdin"], "");
}
