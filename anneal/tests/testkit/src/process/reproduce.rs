// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The `reproduce.py` wrapper written into every command log slot.

pub(super) fn reproduce_script(parents_depth: usize) -> String {
    REPRODUCE_TEMPLATE.replace("__PARENTS_DEPTH__", &parents_depth.to_string())
}

const REPRODUCE_TEMPLATE: &str = r#"#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

import json
import os
import pathlib
import signal
import subprocess
import sys

here = pathlib.Path(__file__).resolve().parent
request = json.loads((here / 'invocation.json').read_text())
# Command bundles live at a fixed depth below the run root. A case may itself
# have a fixture named run.json, so metadata filenames cannot identify the root.
root = here.parents[__PARENTS_DEPTH__]
run_text = (root / 'run.json').read_text()
run = json.loads(run_text)
old = pathlib.Path(request['original_run_root'])

def relocate(value):
    # Owned paths occupy a whole value. pathlib supplies the host's component
    # and case rules; a bare string prefix would also match sibling names.
    # Embedded path text and sibling names remain literal values.
    path = pathlib.Path(value)
    try:
        relative = path.relative_to(old)
    except ValueError:
        return value
    if '..' in relative.parts:
        return value
    # Keep the original suffix: source/ can select directory contents while
    # source selects the directory itself. Rebuilding a Path drops that final
    # separator and can change the recorded operation.
    prefix = str(old)
    if value.startswith(prefix):
        return str(root) + value[len(prefix):]
    # Native alternative spellings still use pathlib's ownership check.
    separators = os.sep + (os.altsep or '')
    trailing = value[len(value.rstrip(separators)):]
    return str(root / relative) + trailing

print(run_text, file=sys.stderr)
timeout = run['process_timeout_seconds']
cmd = [relocate(request['executable'])] + list(map(relocate, request['arguments']))
cwd = relocate(request['working_directory'])
env = {k: relocate(v) for k, v in request['environment'].items()}

popen_kwargs = {'cwd': cwd, 'env': env, 'stdin': subprocess.DEVNULL}
if os.name == 'posix':
    if sys.version_info >= (3, 11):
        popen_kwargs['process_group'] = 0
    else:
        popen_kwargs['start_new_session'] = True

proc = subprocess.Popen(cmd, **popen_kwargs)

def forward_signal(signum, _frame):
    if os.name == 'posix':
        try:
            os.killpg(proc.pid, signum)
        except ProcessLookupError:
            pass
    else:
        proc.terminate()

if os.name == 'posix':
    for sig in (signal.SIGINT, signal.SIGTERM):
        signal.signal(sig, forward_signal)

try:
    returncode = proc.wait(timeout=timeout)
except subprocess.TimeoutExpired:
    if os.name == 'posix':
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    else:
        proc.kill()
    proc.wait()
    # The exception may report a remaining wait interval, not this deadline.
    print(f'process timed out after {timeout} seconds', file=sys.stderr)
    sys.exit(124)

if os.name == 'posix' and returncode < 0:
    signum = -returncode
    print(f'process terminated by signal {signum}', file=sys.stderr, flush=True)
    # Python ignores SIGPIPE and can inherit other handlers or a signal mask.
    # Restore the default action so replay retains signal termination instead
    # of converting a negative return code into a normal exit modulo 256.
    if signum not in (signal.SIGKILL, signal.SIGSTOP):
        signal.signal(signum, signal.SIG_DFL)
    if hasattr(signal, 'pthread_sigmask'):
        signal.pthread_sigmask(signal.SIG_UNBLOCK, {signum})
    os.kill(os.getpid(), signum)
    sys.exit(f'could not reproduce termination by signal {signum}')
sys.exit(returncode)
"#;

#[cfg(test)]
mod tests {
    use std::fs;
    #[cfg(unix)]
    use std::{path::Path, process::Command};

    use super::reproduce_script;

    #[cfg(unix)]
    fn write_bundle(dir: &Path, timeout_secs: u64, old_root: &Path, args: &[String], script: &str) {
        fs::write(
            dir.parent().unwrap().join("run.json"),
            format!(r#"{{"process_timeout_seconds":{timeout_secs}}}"#),
        )
        .unwrap();
        let owned_env = format!("{}/env_dir/", old_root.display());
        let inv = serde_json::json!({
            "original_run_root": old_root,
            "executable": old_root.join("bin").join("tool").to_string_lossy().into_owned(),
            "arguments": args,
            "working_directory": old_root.join("work").to_string_lossy().into_owned(),
            "environment": { "OWNED_ENV": owned_env, "OTHER_ENV": "/elsewhere/val" },
        });
        fs::create_dir_all(dir.parent().unwrap().join("work")).unwrap();
        fs::write(dir.join("invocation.json"), inv.to_string()).unwrap();
        fs::write(dir.join("reproduce.py"), script).unwrap();
    }

    #[test]
    fn reproduce_script_substitutes_parents_depth_and_retains_invariants() {
        let s0 = reproduce_script(0);
        let s3 = reproduce_script(3);
        assert_ne!(s0, s3);
        assert!(!s0.contains("__PARENTS_DEPTH__"));
        assert!(!s3.contains("__PARENTS_DEPTH__"));
        assert!(s0.contains("here.parents[0]"));
        assert!(s3.contains("here.parents[3]"));
        for needle in [
            "#!/usr/bin/env python3\n",
            "invocation.json",
            "run.json",
            "trailing = value[len(value.rstrip(separators)):]",
            "subprocess.TimeoutExpired",
            "sys.exit(124)",
            "signal.SIG_DFL",
            "signal.pthread_sigmask(signal.SIG_UNBLOCK, {signum})",
        ] {
            assert!(s0.contains(needle), "missing expected template fragment `{needle}`");
        }
    }

    #[cfg(unix)]
    #[test]
    fn generated_reproduce_script_relocates_paths_and_propagates_exit_and_signal() {
        use std::os::unix::process::ExitStatusExt;

        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("run_root");
        let slot = root.join("slot");
        let old_root = tmp.path().join("old_root");
        let sibling_root = tmp.path().join("old_root_sibling");
        fs::create_dir_all(root.join("bin")).unwrap();
        fs::create_dir_all(&slot).unwrap();

        let sh_body =
            "printf '%s|%s|%s|%s|%s' \"$1\" \"$2\" \"$3\" \"$PWD\" \"$OWNED_ENV\"; exit 7";
        fs::write(root.join("bin/tool"), format!("#!/bin/sh\n{sh_body}\n")).unwrap();
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(root.join("bin/tool"), fs::Permissions::from_mode(0o755)).unwrap();

        let owned_slash = format!("{}/dir/", old_root.display());
        let alt_owned_slash = format!("{}/./old_root/d2/", tmp.path().display());
        let sibling_arg = format!("{}/foo", sibling_root.display());
        write_bundle(
            &slot,
            5,
            &old_root,
            &[owned_slash, alt_owned_slash, sibling_arg.clone()],
            &reproduce_script(0),
        );

        let out = Command::new("python3").arg(slot.join("reproduce.py")).output().unwrap();
        assert_eq!(out.status.code(), Some(7), "stderr={}", String::from_utf8_lossy(&out.stderr));
        let root_canon = fs::canonicalize(&root).unwrap();
        let expected = format!(
            "{}/dir/|{}/d2/|{}|{}/work|{}/env_dir/",
            root_canon.display(),
            root_canon.display(),
            sibling_arg,
            root_canon.display(),
            root_canon.display(),
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), expected);

        fs::write(root.join("bin/tool"), "#!/bin/sh\nkill -TERM $$\n").unwrap();
        let sig_out = Command::new("python3").arg(slot.join("reproduce.py")).output().unwrap();
        assert_eq!(sig_out.status.signal(), Some(15));
    }
}
