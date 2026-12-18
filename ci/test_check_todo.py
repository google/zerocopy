# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `ci/check_todo.sh`."""

import os
from pathlib import Path
import shutil
import stat
import subprocess
import tempfile
import unittest
from unittest import mock


CI_DIR = Path(__file__).resolve().parent
TODO_SCRIPT = CI_DIR / "check_todo.sh"

MARKER = "T" + "ODO"
DISABLE = f"{MARKER}-check-disable"
ENABLE = f"{MARKER}-check-enable"


def hermetic_git_env() -> dict[str, str]:
    """Return an env stripped of ambient `GIT_*` and user Git configs."""
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env["GIT_CONFIG_GLOBAL"] = os.devnull
    env["GIT_CONFIG_NOSYSTEM"] = "1"
    return env


def run_git(repo: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [
            "git",
            "-c",
            "core.hooksPath=/dev/null",
            "-c",
            "core.fsmonitor=false",
            *args,
        ],
        cwd=repo,
        env=hermetic_git_env(),
        capture_output=True,
        text=True,
        check=True,
    )


def copy_executable(src: Path, dst: Path) -> Path:
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, dst)
    dst.chmod(dst.stat().st_mode | stat.S_IXUSR)
    return dst


class CheckTodoTests(unittest.TestCase):
    def make_tree(
        self, tmp: str, *, init_git: bool = True
    ) -> tuple[Path, Path]:
        """Create a minimal root repo tree with `ci/check_todo.sh`."""
        root = Path(tmp) / "repo"
        for sub in ("ci", "githooks", "tools", "zerocopy"):
            (root / sub).mkdir(parents=True, exist_ok=True)
            (root / sub / "clean.txt").write_text("clean\n", encoding="utf-8")

        script = copy_executable(TODO_SCRIPT, root / "ci/check_todo.sh")
        if init_git:
            run_git(root, "init", "-q", "-b", "main")
            run_git(root, "config", "user.name", "Test")
            run_git(root, "config", "user.email", "test@example.com")
            run_git(root, "add", ".")
            run_git(root, "commit", "-qm", "Initial commit")
        return root, script

    def run_check(
        self,
        script: Path,
        *args: str,
        cwd: Path,
        extra_env: dict[str, str] | None = None,
    ) -> subprocess.CompletedProcess[str]:
        env = hermetic_git_env()
        if extra_env:
            env.update(extra_env)
        return subprocess.run(
            [str(script), *args],
            cwd=cwd,
            env=env,
            input="",
            capture_output=True,
            text=True,
            check=False,
        )

    def test_missing_rg_fails_closed(self):
        with tempfile.TemporaryDirectory(prefix="zc-norg-") as tmp:
            root, script = self.make_tree(tmp, init_git=False)
            bin_dir = Path(tmp) / "bin"
            bin_dir.mkdir()
            for tool in ("bash", "dirname", "sed"):
                path = shutil.which(tool)
                assert path is not None
                (bin_dir / tool).symlink_to(path)
            res = self.run_check(
                script, cwd=root, extra_env={"PATH": str(bin_dir)}
            )
        self.assertNotEqual(res.returncode, 0, res.stdout)
        self.assertIn("rg", res.stderr)

    @unittest.skipIf(shutil.which("rg") is None, "rg is required on PATH")
    def test_clean_tree_and_disable_enable_pass(self):
        with tempfile.TemporaryDirectory(prefix="zc-todo-clean-") as tmp:
            root, script = self.make_tree(tmp)
            exempt = root / "zerocopy/exempt.rs"
            exempt.write_text(
                f"// {DISABLE}\n// {MARKER}(#123): tracked\n// {ENABLE}\n",
                encoding="utf-8",
            )
            res = self.run_check(script, cwd=root)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

            # A marker after re-enabling must still fail.
            exempt.write_text(
                f"// {DISABLE}\n// {MARKER}(#123): tracked\n"
                f"// {ENABLE}\n// {MARKER}: unexempt\n",
                encoding="utf-8",
            )
            bad = self.run_check(script, cwd=root)
            self.assertEqual(bad.returncode, 1, bad.stdout + bad.stderr)
            self.assertIn("unexempt", bad.stderr)

    @unittest.skipIf(shutil.which("rg") is None, "rg is required on PATH")
    def test_marker_and_commit_message_fail(self):
        with tempfile.TemporaryDirectory(prefix="zc-todo-fail-") as tmp:
            root, script = self.make_tree(tmp)
            run_git(root, "checkout", "-qb", "feature")
            (root / "zerocopy/lib.rs").write_text(
                f"// {MARKER}: fix me\n", encoding="utf-8"
            )
            run_git(root, "add", "zerocopy/lib.rs")
            run_git(
                root,
                "commit",
                "-qm",
                f"Allow {DISABLE}\n\n{MARKER}: in commit message\n",
            )

            res = self.run_check(script, cwd=root)
            self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
            self.assertIn("COMMIT_MESSAGE(", res.stderr)
            self.assertIn("in commit message", res.stderr)
            self.assertIn("fix me", res.stderr)

    @unittest.skipIf(shutil.which("rg") is None, "rg is required on PATH")
    def test_gitless_tree_passes_clean_and_fails_marker(self):
        with tempfile.TemporaryDirectory(prefix="zc-todo-nogit-") as tmp:
            root, script = self.make_tree(tmp, init_git=False)
            self.assertFalse((root / ".git").exists())

            ok = self.run_check(script, cwd=root)
            self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)

            (root / "tools/dirty.rs").write_text(
                f"// {MARKER}: unmerged\n", encoding="utf-8"
            )
            bad = self.run_check(script, cwd=root)
            self.assertEqual(bad.returncode, 1, bad.stdout + bad.stderr)
            self.assertIn("unmerged", bad.stderr)

    @unittest.skipIf(shutil.which("rg") is None, "rg is required on PATH")
    def test_rg_operational_error_fails_closed(self):
        for init_git in (True, False):
            with self.subTest(init_git=init_git):
                with tempfile.TemporaryDirectory(prefix="zc-todo-rgerr-") as t:
                    root, script = self.make_tree(t, init_git=init_git)
                    bad = self.run_check(script, "nonexistent.rs", cwd=root)
                    self.assertNotEqual(bad.returncode, 0, bad.stdout)
                    self.assertIn("nonexistent.rs", bad.stderr)

                    empty = self.run_check(script, "", cwd=root)
                    self.assertNotEqual(empty.returncode, 0, empty.stdout)
                    self.assertIn("must not be empty", empty.stderr)

    @unittest.skipIf(shutil.which("rg") is None, "rg is required on PATH")
    def test_git_operational_errors_fail_closed(self):
        with tempfile.TemporaryDirectory(prefix="zc-todo-giterr-") as tmp:
            root, script = self.make_tree(tmp, init_git=True)
            outside = Path(tmp) / "outside.txt"
            outside.write_text("clean external file\n", encoding="utf-8")

            bad_grep = self.run_check(script, str(outside), cwd=root)
            self.assertNotEqual(bad_grep.returncode, 0, bad_grep.stdout)
            self.assertIn("outside repository", bad_grep.stderr)

            # Corrupt `git log` and `git rev-parse` via shim to verify git
            # operational errors inside `.git`-present repos fail closed.
            shim_dir = Path(tmp) / "shim"
            shim_dir.mkdir()
            real_git = shutil.which("git")
            assert real_git is not None
            git_shim = shim_dir / "git"
            git_shim.write_text(
                "#!/usr/bin/env python3\n"
                "import os, subprocess, sys\n"
                "fail_cmd = os.environ.get('FAIL_GIT_CMD', '')\n"
                "if len(sys.argv) > 1 and sys.argv[1] == fail_cmd:\n"
                "    sys.stderr.write(f'simulated git {fail_cmd} failure\\n')\n"
                "    sys.exit(128)\n"
                f"sys.exit(subprocess.call([{real_git!r}, *sys.argv[1:]]))\n",
                encoding="utf-8",
            )
            git_shim.chmod(stat.S_IRWXU)
            shim_path = f"{shim_dir}:{os.environ.get('PATH', '')}"

            bad_log = self.run_check(
                script,
                cwd=root,
                extra_env={"PATH": shim_path, "FAIL_GIT_CMD": "log"},
            )
            self.assertNotEqual(bad_log.returncode, 0, bad_log.stdout)
            self.assertIn("simulated git log failure", bad_log.stderr)

            self.assertTrue((root / ".git").exists())
            bad_rev = self.run_check(
                script,
                cwd=root,
                extra_env={"PATH": shim_path, "FAIL_GIT_CMD": "rev-parse"},
            )
            self.assertNotEqual(bad_rev.returncode, 0, bad_rev.stdout)
            self.assertIn("simulated git rev-parse failure", bad_rev.stderr)

    @unittest.skipIf(shutil.which("rg") is None, "rg is required on PATH")
    def test_hermetic_git_env_isolates_sentinel_repo(self):
        with tempfile.TemporaryDirectory(prefix="zc-todo-sentinel-") as tmp:
            sentinel = Path(tmp) / "sentinel.git"
            subprocess.run(
                ["git", "init", "--bare", "-q", str(sentinel)],
                env=hermetic_git_env(),
                capture_output=True,
                text=True,
                check=True,
            )
            cfg_before = (sentinel / "config").read_text(encoding="utf-8")
            head_before = (sentinel / "HEAD").read_text(encoding="utf-8")
            refs_before = sorted(
                p.relative_to(sentinel).as_posix()
                for p in (sentinel / "refs").rglob("*")
            )

            with mock.patch.dict(
                os.environ,
                {
                    "GIT_DIR": str(sentinel),
                    "GIT_WORK_TREE": str(sentinel),
                },
            ):
                root, script = self.make_tree(tmp, init_git=True)
                ok = self.run_check(script, cwd=root)
                self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)

                (root / "tools/bad.rs").write_text(
                    f"// {MARKER}: isolated\n", encoding="utf-8"
                )
                bad = self.run_check(script, cwd=root)
                self.assertEqual(bad.returncode, 1, bad.stdout + bad.stderr)
                self.assertIn("isolated", bad.stderr)

            self.assertEqual(
                (sentinel / "config").read_text(encoding="utf-8"), cfg_before
            )
            self.assertEqual(
                (sentinel / "HEAD").read_text(encoding="utf-8"), head_before
            )
            refs_after = sorted(
                p.relative_to(sentinel).as_posix()
                for p in (sentinel / "refs").rglob("*")
            )
            self.assertEqual(refs_after, refs_before)
            cnt = run_git(root, "rev-list", "--count", "HEAD").stdout.strip()
            self.assertEqual(cnt, "1")

    @unittest.skipIf(shutil.which("rg") is None, "rg is required on PATH")
    def test_relative_args_and_vendor_exclusion(self):
        with tempfile.TemporaryDirectory(prefix="zc-todo-rel-") as tmp:
            root, script = self.make_tree(tmp, init_git=True)
            vendor = root / "zerocopy/vendor/dep.rs"
            vendor.parent.mkdir(parents=True)
            vendor.write_text(f"// {MARKER}: vendored\n", encoding="utf-8")
            run_git(root, "add", "zerocopy/vendor/dep.rs")
            run_git(root, "commit", "-qm", "Add vendored file")

            ok = self.run_check(script, cwd=root)
            self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)

            # Relative path argument from subdirectory resolves against caller.
            (root / "subdir").mkdir()
            (root / "subdir/bad.rs").write_text(
                f"// {MARKER}: subdir explicit\n", encoding="utf-8"
            )
            bad = self.run_check(script, "bad.rs", cwd=root / "subdir")
            self.assertEqual(bad.returncode, 1, bad.stdout + bad.stderr)
            self.assertIn("subdir explicit", bad.stderr)



if __name__ == "__main__":
    unittest.main()
