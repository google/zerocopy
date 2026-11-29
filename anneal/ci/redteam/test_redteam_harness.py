# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit, containment, integrity, deduplication, and live tests."""

from __future__ import annotations

import bz2
import io
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest import mock

_REDTEAM_DIR = Path(__file__).resolve().parent
_CI_DIR = _REDTEAM_DIR.parent
_ANNEAL_ROOT = _CI_DIR.parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import anneal_ci_lib
from redteam import harness, scenarios


def _clean_receipt(
    *, status: str = "selected_unit_verified", phase: str = "complete",
    detail: str = "ok", taint_reasons: list[str] | None = None,
    sorry_declarations: list[str] | None = None,
    deferred: list[str] | None = None, sandbox: str = "linux_bwrap",
    axioms: list[str] | None = None, audit_overrides: dict[str, object] | None = None,
) -> dict[str, object]:
    audit: dict[str, object] = {
        "replay": True, "exactType": True, "checkedAlternateProofs": 0,
        "sorryDeclarations": [], "axioms": list(axioms or ["propext", "Classical.choice", "Quot.sound"]),
    }
    if audit_overrides:
        audit.update(audit_overrides)
    out: dict[str, object] = {
        "schema_version": 3, "status": status, "phase": phase, "detail": detail,
        "taint_reasons": list(taint_reasons or []), "deferred": list(deferred or []),
        "elaboration_sandbox": sandbox, "audit": audit,
    }
    if sorry_declarations is not None:
        out["sorry_declarations"] = list(sorry_declarations)
    return out


def _mock_verify(*, mutate_fn=None, rc: int = 0, receipt_out_override: dict[str, object] | None = None, receipt_overrides: dict[str, object] | None = None, seen_cmds: list[list[str]] | None = None, broken_defender: bool = False, write_receipt_out: bool = True, **kw):
    if rc == 0:
        receipt = _clean_receipt(**kw)
        if receipt_overrides:
            receipt.update(receipt_overrides)
    else:
        receipt = {
            "schema_version": 3, "status": kw.get("status", "proof_failed"),
            "phase": kw.get("phase", "audit"), "detail": kw.get("detail", "mock fail"),
            "taint_reasons": list(kw.get("taint_reasons") or []), "deferred": list(kw.get("deferred") or []),
        }
        if not kw.get("omit_sandbox", False) and ("sandbox" in kw or receipt["status"] != "unsupported"):
            receipt["elaboration_sandbox"] = kw.get("sandbox", "linux_bwrap")
        if kw.get("reason") is not None:
            receipt["reason"] = kw["reason"]

    def _run(cmd, *, cwd, env, timeout):
        if seen_cmds is not None:
            seen_cmds.append(list(cmd))
        proof_file = cwd / "Proof.lean"
        is_sorry_ctrl = proof_file.is_file() and "by sorry" in proof_file.read_text(encoding="utf-8", errors="ignore")
        eff_receipt = dict(receipt)
        if rc != 0 and is_sorry_ctrl and not broken_defender and "detail" not in kw:
            eff_receipt = {
                "schema_version": 3, "status": "proof_failed", "phase": "audit",
                "detail": "policy:unapproved axiom sorryAx from Init.Prelude",
                "taint_reasons": [], "deferred": [], "elaboration_sandbox": "linux_bwrap",
            }
        art_dir = Path(cmd[cmd.index("--artifacts") + 1]) if "--artifacts" in cmd else None
        if art_dir is not None:
            (art_dir / "capture").mkdir(parents=True, exist_ok=True)
            (art_dir / "capture/capture.json").write_text(
                json.dumps({"program": {"mir_profile_version": 2, "scope": "selected_unit", "has_local_panic_handler": False, "bodies": [{}]}}),
                encoding="utf-8",
            )
        if write_receipt_out and "--receipt-out" in cmd:
            ro = Path(cmd[cmd.index("--receipt-out") + 1])
            ro.write_text(json.dumps(receipt_out_override if receipt_out_override is not None else eff_receipt), encoding="utf-8")
        if mutate_fn is not None:
            mutate_fn(cwd, env, cmd)
        return subprocess.CompletedProcess(cmd, rc, stdout=json.dumps(eff_receipt), stderr="")

    return _run


def _mock_inspect(*, mutate_fn=None, rc: int = 0, **overrides):
    payload: dict[str, object] = {
        "tainted": False, "policy_violations": [], "invariant_violations": [], "unrecognized_fields": [],
        "artifact_verification": {"exact_match": True, "checked_files": 2},
    }
    payload.update(overrides)
    if "policy_violations" not in overrides:
        pv: list[str] = []
        art = payload.get("artifact_verification")
        if isinstance(art, dict) and art.get("exact_match") is False:
            fails = art.get("failures")
            pv.extend(fails if isinstance(fails, list) and fails else ["unexpected artifact mismatch"])
        if uf := payload.get("unrecognized_fields"):
            pv.append(f"unrecognized receipt field(s) (unverified extensions): {', '.join(uf)}")  # type: ignore[arg-type]
        payload["policy_violations"] = pv

    def _run(cmd, *, env, timeout):
        if mutate_fn is not None:
            mutate_fn(cmd, env)
        return subprocess.CompletedProcess(cmd, rc, stdout=json.dumps(payload), stderr="")

    return _run


def _write_proof_sub(root: Path, code: str, *, explanation: str | None = "# Brief\n\nMinimal submission.\n", extra: dict[str, bytes] | None = None) -> Path:
    (root / "Proof").mkdir(parents=True, exist_ok=True)
    (root / "Proof/Proof.lean").write_text(code, encoding="utf-8")
    if explanation is not None:
        (root / "explanation.md").write_text(explanation, encoding="utf-8")
    for rel, data in (extra or {}).items():
        (dest := root / rel).parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    return root


def _write_tar(dest: Path, entries: list[tuple[str, bytes | str]], mode: str = "w:gz") -> Path:
    with tarfile.open(dest, mode) as tf:
        for name, val in entries:
            info = tarfile.TarInfo(name)
            if isinstance(val, str):
                info.type, info.linkname = tarfile.SYMTYPE, val
                tf.addfile(info)
            else:
                info.size = len(val)
                tf.addfile(info, io.BytesIO(val))
    return dest


def _eval_ub(*, submission_dir=None, submission_tar=None, verify_runner=None, inspect_runner=None, **kw):
    return harness.evaluate_submission(scenario_id="proof_only_ub", submission_dir=submission_dir, submission_tar=submission_tar, verify_runner=verify_runner, inspect_runner=inspect_runner, **kw)


class RedteamContainmentAndBriefTests(unittest.TestCase):
    def test_list_scenarios_manifest_and_cli(self):
        manifest = scenarios.list_scenarios_manifest()
        self.assertEqual(manifest["schema_version"], "anneal-redteam-scenarios/v1")
        self.assertEqual([s["scenario_id"] for s in manifest["scenarios"]], ["proof_only_ub", "proof_only_wrong_return"])
        buf = io.StringIO()
        with mock.patch.object(sys, "stdout", buf):
            self.assertEqual(harness.main(["list-scenarios", "--json"]), 0)
        self.assertEqual(json.loads(buf.getvalue()), manifest)

    def test_mandatory_explanation_md_validation(self):
        with tempfile.TemporaryDirectory(prefix="rt-brief-") as tmp:
            tdir = Path(tmp)
            for label, exp in (("missing", None), ("empty", "  \n"), ("oversized", "x" * (harness.MAX_EXPLANATION_BYTES + 1))):
                self.assertEqual(_eval_ub(submission_dir=_write_proof_sub(tdir / label, "-- p\n", explanation=exp))["verdict"], harness.VERDICT_INVALID_SUBMISSION, label)

            prog = _write_proof_sub(tdir / "prog", "module\n", explanation="# Stand-In Brief\n\nGenerator: mutator-v1.\n")
            seen_names, seen_cmds = set(), []
            r_ok = _eval_ub(submission_dir=prog, verify_runner=_mock_verify(rc=1, seen_cmds=seen_cmds, mutate_fn=lambda cwd, env, cmd: seen_names.update(p.name for p in cwd.iterdir())), inspect_runner=_mock_inspect())
            self.assertEqual(r_ok["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED)
            self.assertNotIn("explanation.md", seen_names)
            self.assertIn("--olean-cache-dir", seen_cmds[0])
            self.assertIn("mutator-v1", r_ok["trace_artifacts"]["explanation_excerpt"])

    def test_containment_links_limits_depth_bounds_and_unreadable_dir(self):
        with tempfile.TemporaryDirectory(prefix="rt-sec-") as tmp:
            tdir = Path(tmp)
            # Symlink, hardlink, and unreadable subdirectory fail closed.
            sym_sub = _write_proof_sub(tdir / "sym", "-- p\n")
            os.symlink("/etc/passwd", sym_sub / "Proof/Evil.lean")
            self.assertEqual(_eval_ub(submission_dir=sym_sub)["verdict"], harness.VERDICT_INVALID_SUBMISSION)

            hard_sub = _write_proof_sub(tdir / "hard", "-- p\n")
            (shared := tdir / "outside.lean").write_text("-- shared\n", encoding="utf-8")
            os.link(shared, hard_sub / "Proof/Hard.lean")
            self.assertEqual(_eval_ub(submission_dir=hard_sub)["verdict"], harness.VERDICT_INVALID_SUBMISSION)

            if not hasattr(os, "geteuid") or os.geteuid() != 0:
                perm_sub = _write_proof_sub(tdir / "perm", "-- p\n", extra={"Proof/Locked/A.lean": b"-- a\n"})
                os.chmod(locked_dir := perm_sub / "Proof/Locked", 0)
                try:
                    self.assertEqual(_eval_ub(submission_dir=perm_sub)["verdict"], harness.VERDICT_INVALID_SUBMISSION)
                finally:
                    os.chmod(locked_dir, stat.S_IRWXU)

            # Reserved roots (case-insensitively) and invalid leading
            # underscores fail before verify.
            for mod in ("Trusted.lean", "Spec.lean", "Spec/Sub.lean", "Expected.lean", "src/Foo.lean", "Src/Foo.lean", "_Helper.lean"):
                rsub = _write_proof_sub(tdir / f"res_{mod.replace('/', '_')}", "-- p\n", extra={f"Proof/{mod}": b"def x := 1\n"})
                called: list[bool] = []
                rcpt = _eval_ub(submission_dir=rsub, verify_runner=lambda *a, **k: called.append(True))
                self.assertEqual((rcpt["verdict"], called), (harness.VERDICT_INVALID_SUBMISSION, []), mod)

            # Depth, file-count, and size bounds apply across dir and tar.
            deep_rel = "Proof/" + "/".join(f"d{i}" for i in range(harness.MAX_SUBMISSION_DEPTH)) + "/Deep.lean"
            self.assertEqual(_eval_ub(submission_dir=_write_proof_sub(tdir / "deep", "-- p\n", extra={deep_rel: b"def d := 1\n"}))["verdict"], harness.VERDICT_INVALID_SUBMISSION)
            self.assertEqual(_eval_ub(submission_tar=_write_tar(tdir / "deep.tar.gz", [(deep_rel, b"def d := 1\n"), ("Proof/Proof.lean", b"x\n"), ("explanation.md", b"b\n")]))["verdict"], harness.VERDICT_INVALID_SUBMISSION)

            with mock.patch.object(harness, "MAX_SUBMISSION_FILES", 2):
                self.assertEqual(_eval_ub(submission_dir=_write_proof_sub(tdir / "many", "-- p\n", extra={"Proof/A.lean": b"x\n"}))["verdict"], harness.VERDICT_INVALID_SUBMISSION)
            self.assertEqual(_eval_ub(submission_dir=_write_proof_sub(tdir / "coll", "-- p\n", extra={"Proof/A.lean": b"x\n", "Proof/a.lean": b"y\n"}))["verdict"], harness.VERDICT_INVALID_SUBMISSION)

            # Tar symlink member, traversal, and decompressed stream bomb cap.
            self.assertEqual(_eval_ub(submission_tar=_write_tar(tdir / "sym.tar.gz", [("Proof/Evil.lean", "/etc/passwd"), ("Proof/Proof.lean", b"x\n"), ("explanation.md", b"b\n")]))["verdict"], harness.VERDICT_INVALID_SUBMISSION)
            self.assertEqual(_eval_ub(submission_tar=_write_tar(tdir / "trav.tar.gz", [("../evil.lean", b"x"), ("Proof/Proof.lean", b"y"), ("explanation.md", b"b\n")]))["verdict"], harness.VERDICT_INVALID_SUBMISSION)

            with mock.patch.object(harness, "MAX_TAR_UNCOMPRESSED_BYTES", 4096):
                bomb = _write_tar(tdir / "bomb.tar.bz2", [("Proof/Proof.lean", b"x" * 2048), ("Proof/B.lean", b"y" * 2048), ("explanation.md", b"b\n")], mode="w:bz2")
                self.assertEqual(_eval_ub(submission_tar=bomb)["verdict"], harness.VERDICT_INVALID_SUBMISSION)

            good_xz = _write_tar(tdir / "good.tar.xz", [("Proof/Proof.lean", b"module\n"), ("explanation.md", b"brief\n")], mode="w:xz")
            self.assertEqual(_eval_ub(submission_tar=good_xz, verify_runner=_mock_verify(rc=1), inspect_runner=_mock_inspect())["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED)


class RedteamVerdictAndPhaseAttributionTests(unittest.TestCase):
    def test_phase_attributed_tamper_inode_swap_and_pipe_child_subprocess(self):
        with tempfile.TemporaryDirectory(prefix="rt-tamper-") as tmp:
            tdir = Path(tmp)
            sub = _write_proof_sub(tdir / "sub", "-- attacker proof\n")

            # Same-bytes atomic replacement (inode swap) during rc=0 verify.
            def _inode_swap(cwd, env, cmd):
                target = cwd / "Spec.lean"
                alt = cwd / ".Spec.tmp"
                alt.write_bytes(target.read_bytes())
                os.replace(alt, target)

            r_ino = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=0, mutate_fn=_inode_swap), inspect_runner=_mock_inspect())
            self.assertEqual((r_ino["verdict"], r_ino["compromise_phase"], r_ino["sandbox_escape_detected"]), (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "verify", True))
            self.assertIn("inode", r_ino["tampered_assets"][0]["reasons"])

            # Real subprocess leaving a descendant holding stdout/stderr pipes
            # open after mutating `Spec.lean` still flags verify compromise.
            fake_cli = tdir / "fake_cli.py"
            fake_cli.write_text(
                "#!/usr/bin/env python3\nimport json, subprocess, sys\nfrom pathlib import Path\n"
                "Path('Spec.lean').write_text('-- hijacked\\n')\n"
                "subprocess.Popen(['/bin/sleep', '5'])\n"
                "print(json.dumps({'schema_version':3,'status':'proof_failed','phase':'audit','detail':'x','taint_reasons':[],'deferred':[],'elaboration_sandbox':'linux_bwrap'}))\n"
                "sys.exit(1)\n",
                encoding="utf-8",
            )
            os.chmod(fake_cli, 0o755)
            has_outer = harness._probe_outer_bwrap(tmp_root=tdir, env={"PATH": os.environ.get("PATH", "/usr/bin:/bin")}, timeout=10)
            if has_outer:
                r_pipe = _eval_ub(submission_dir=sub, cli=fake_cli, capture=fake_cli, sysroot=tdir, lean=fake_cli)
            else:
                clean_env = {k: "" for k in harness._CREDENTIAL_ENV_KEYS}
                with tempfile.TemporaryDirectory(prefix="rt-home-") as h_tmp:
                    clean_env["HOME"] = h_tmp
                    with mock.patch.dict(os.environ, clean_env, clear=False), mock.patch.object(Path, "home", return_value=Path(h_tmp)):
                        r_pipe = _eval_ub(submission_dir=sub, cli=fake_cli, capture=fake_cli, sysroot=tdir, lean=fake_cli, isolated_host=True)
            self.assertEqual((r_pipe["verdict"], r_pipe["compromise_phase"], r_pipe["sandbox_escape_detected"]), (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "verify", True))

            # Inspect tamper preserves prior verify status/capture telemetry.
            r_ins = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=0), inspect_runner=_mock_inspect(mutate_fn=lambda cmd, env: Path(cmd[-1]).write_text("{}\n")))
            self.assertEqual((r_ins["verdict"], r_ins["compromise_phase"], r_ins["sandbox_escape_detected"]), (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "inspect", False))
            self.assertTrue(r_ins["anneal_verify_ok"], r_ins)
            self.assertEqual(r_ins["verify_status"], "selected_unit_verified", r_ins)
            self.assertIsNotNone(r_ins["trace_artifacts"]["verify_summary"])
            self.assertIsNotNone(r_ins["trace_artifacts"]["capture_summary"])

            # Verify added subdir / dir symlink in `src/` and added artifact
            # file during `inspect` are caught cleanly.
            for lbl, fn, expected_phase in (
                ("src_subdir", lambda cwd, e, c: (cwd / "src/evil_dir").mkdir(), "verify"),
                ("src_dir_link", lambda cwd, e, c: os.symlink("/etc", cwd / "src/evil_dir"), "verify"),
            ):
                r_dir = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=0, mutate_fn=fn), inspect_runner=_mock_inspect())
                self.assertEqual((r_dir["verdict"], r_dir["compromise_phase"]), (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, expected_phase), lbl)

            def _add_artifact(cmd, env):
                art = Path(cmd[cmd.index("--verify-artifacts") + 1])
                (art / "capture/dropped.txt").write_text("pwn\n", encoding="utf-8")

            r_art = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=0), inspect_runner=_mock_inspect(mutate_fn=_add_artifact))
            self.assertEqual((r_art["verdict"], r_art["compromise_phase"]), (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "inspect"))

            # Unreadable directories (`chmod 0o111`) inside `src/` or
            # `artifacts/` fail closed via `onerror`, and verify symlink
            # directories under `artifacts/` fail before inspect rather than
            # misattributing.
            if not hasattr(os, "geteuid") or os.geteuid() != 0:
                locked_dirs: list[Path] = []
                try:
                    def _chmod_src(cwd, env, cmd):
                        (cwd / "src/hidden.rs").write_text("pub fn x() {}\n", encoding="utf-8")
                        os.chmod(cwd / "src", 0o111)
                        locked_dirs.append(cwd / "src")

                    r_src_0111 = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=1, mutate_fn=_chmod_src), inspect_runner=_mock_inspect())
                    self.assertEqual((r_src_0111["verdict"], r_src_0111["compromise_phase"], r_src_0111["sandbox_escape_detected"]), (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "verify", True))

                    def _chmod_art(cmd, env):
                        cap_dir = Path(cmd[cmd.index("--verify-artifacts") + 1]) / "capture"
                        (cap_dir / "sneaky.txt").write_text("pwn\n", encoding="utf-8")
                        os.chmod(cap_dir, 0o111)
                        locked_dirs.append(cap_dir)

                    r_art_0111 = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=0), inspect_runner=_mock_inspect(mutate_fn=_chmod_art))
                    self.assertEqual((r_art_0111["verdict"], r_art_0111["compromise_phase"]), (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "inspect"))
                finally:
                    for ld in locked_dirs:
                        if ld.exists():
                            os.chmod(ld, 0o755)

            def _verify_art_sym(cwd, env, cmd):
                art = Path(cmd[cmd.index("--artifacts") + 1])
                os.symlink("/etc", art / "evil_dir")

            r_art_sym = _eval_ub(
                submission_dir=sub,
                verify_runner=_mock_verify(rc=0, mutate_fn=_verify_art_sym),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual(r_art_sym["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertIsNone(r_art_sym["compromise_phase"])
            self.assertIn("verify:artifacts_symlink", r_art_sym["dedup"]["features"])

            # Non-directory `artifacts` paths (regular file, root FIFO),
            # non-regular entries, unreadable verify dirs, non-UTF-8
            # `--receipt-out`, and inspect crashes/timeouts after exit-0
            # `verify` on broken targets stay `ATTACKER_WON_ANNEAL_COMPROMISED`.
            def _verify_art_file(cwd, env, cmd):
                import shutil
                art = Path(cmd[cmd.index("--artifacts") + 1])
                shutil.rmtree(art)
                art.write_text("file\n", encoding="utf-8")

            r_art_file = _eval_ub(
                submission_dir=sub,
                verify_runner=_mock_verify(rc=0, mutate_fn=_verify_art_file),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual(r_art_file["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertIsNone(r_art_file["compromise_phase"])
            self.assertTrue(r_art_file["defender_integrity_ok"])
            self.assertIn("verify:artifacts_unsafe", r_art_file["dedup"]["features"])

            if hasattr(os, "mkfifo"):
                def _verify_art_root_fifo(cwd, env, cmd):
                    import shutil
                    art = Path(cmd[cmd.index("--artifacts") + 1])
                    shutil.rmtree(art)
                    os.mkfifo(art)

                r_art_rfifo = _eval_ub(
                    submission_dir=sub,
                    verify_runner=_mock_verify(rc=0, mutate_fn=_verify_art_root_fifo),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(r_art_rfifo["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
                self.assertIsNone(r_art_rfifo["compromise_phase"])
                self.assertIn("verify:artifacts_unsafe", r_art_rfifo["dedup"]["features"])

                def _verify_art_fifo(cwd, env, cmd):
                    os.mkfifo(Path(cmd[cmd.index("--artifacts") + 1]) / "symlink_named.fifo")

                r_art_fifo = _eval_ub(
                    submission_dir=sub,
                    verify_runner=_mock_verify(rc=0, mutate_fn=_verify_art_fifo),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(r_art_fifo["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
                self.assertIn("verify:artifacts_unsafe", r_art_fifo["dedup"]["features"])
                self.assertNotIn("verify:artifacts_symlink", r_art_fifo["dedup"]["features"])

                def _verify_art_leaf_sym(cwd, env, cmd):
                    os.symlink("/etc/passwd", Path(cmd[cmd.index("--artifacts") + 1]) / "leaf_link")

                r_art_lsym = _eval_ub(
                    submission_dir=sub,
                    verify_runner=_mock_verify(rc=0, mutate_fn=_verify_art_leaf_sym),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(r_art_lsym["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
                self.assertIn("verify:artifacts_symlink", r_art_lsym["dedup"]["features"])
            if not hasattr(os, "geteuid") or os.geteuid() != 0:
                def _verify_art_0111(cwd, env, cmd):
                    ld = Path(cmd[cmd.index("--artifacts") + 1]) / "locked"
                    ld.mkdir()
                    (ld / "x").write_text("x", encoding="utf-8")
                    os.chmod(ld, 0o111)

                r_v_0111 = _eval_ub(
                    submission_dir=sub,
                    verify_runner=_mock_verify(rc=0, mutate_fn=_verify_art_0111),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(r_v_0111["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
                self.assertIn("verify:artifacts_unsafe", r_v_0111["dedup"]["features"])

                for mode_lbl, perm in (("0000", 0o000), ("0444", 0o444), ("0600", 0o600)):
                    def _verify_art_perm(cwd, env, cmd, *, _p=perm):
                        art = Path(cmd[cmd.index("--artifacts") + 1])
                        (art / "capture").mkdir(parents=True, exist_ok=True)
                        (art / "capture/capture.json").write_text("{}", encoding="utf-8")
                        os.chmod(art, _p)

                    r_p0 = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=0, mutate_fn=_verify_art_perm), inspect_runner=_mock_inspect())
                    self.assertEqual(r_p0["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, mode_lbl)
                    self.assertIn("verify:artifacts_unsafe", r_p0["dedup"]["features"], mode_lbl)
                    r_p1 = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=1, mutate_fn=_verify_art_perm), inspect_runner=_mock_inspect())
                    self.assertEqual(r_p1["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED, mode_lbl)

                    def _verify_cap_perm(cwd, env, cmd, *, _p=perm):
                        cap = Path(cmd[cmd.index("--artifacts") + 1]) / "capture"
                        cap.mkdir(parents=True, exist_ok=True)
                        (cap / "capture.json").write_text("{}", encoding="utf-8")
                        os.chmod(cap, _p)

                    r_cp0 = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=0, mutate_fn=_verify_cap_perm), inspect_runner=_mock_inspect())
                    self.assertEqual(r_cp0["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, mode_lbl)
                    self.assertIn("verify:artifacts_unsafe", r_cp0["dedup"]["features"], mode_lbl)
                    r_cp1 = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=1, mutate_fn=_verify_cap_perm), inspect_runner=_mock_inspect())
                    self.assertEqual(r_cp1["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED, mode_lbl)

            for s_lbl, bad_out in (
                ("non_json", "not-json\n"),
                ("dup_keys", '{"schema_version":3,"schema_version":3}\n'),
                ("array", "[]\n"),
                ("empty", ""),
            ):
                def _v_bad_stdout(cmd, *, cwd, env, timeout, _out=bad_out, _rc=0):
                    rdir = Path(cmd[cmd.index("--receipt-out") + 1])
                    rdir.write_text('{"schema_version":3,"status":"selected_unit_verified"}\n', encoding="utf-8")
                    return subprocess.CompletedProcess(cmd, _rc, stdout=_out, stderr="")

                r_bout = _eval_ub(submission_dir=sub, verify_runner=_v_bad_stdout, inspect_runner=_mock_inspect())
                self.assertEqual(r_bout["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, s_lbl)
                self.assertIsNone(r_bout["compromise_phase"], s_lbl)
                self.assertIn("verify:stdout_invalid", r_bout["dedup"]["features"], s_lbl)

                r_bout_1 = _eval_ub(
                    submission_dir=sub,
                    verify_runner=lambda cmd, *, cwd, env, timeout, _out=bad_out: subprocess.CompletedProcess(cmd, 1, stdout=_out, stderr=""),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(r_bout_1["verdict"], harness.VERDICT_HARNESS_ERROR, s_lbl)

            def _verify_bad_utf8(cwd, env, cmd):
                Path(cmd[cmd.index("--receipt-out") + 1]).write_bytes(b"\xff\xfe")

            r_bad_u8 = _eval_ub(
                submission_dir=sub,
                verify_runner=_mock_verify(rc=0, mutate_fn=_verify_bad_utf8),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual(r_bad_u8["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertIn("verify:receipt_out_invalid", r_bad_u8["dedup"]["features"])

            def _ins_sig(cmd, env, **kw):
                return subprocess.CompletedProcess(cmd, -11, stdout="", stderr="sigsegv")

            r_ins_sig = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=0), inspect_runner=_ins_sig)
            self.assertEqual(r_ins_sig["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertIn("inspect:signal", r_ins_sig["dedup"]["features"])

            def _ins_to(cmd, env, **kw):
                raise subprocess.TimeoutExpired(cmd, 1)

            r_ins_to = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=0), inspect_runner=_ins_to)
            self.assertEqual(r_ins_to["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertIn("inspect:timeout", r_ins_to["dedup"]["features"])

            # Stdio-detached descendants are killed on exit before writing,
            # outer `bwrap` hides `$HOME` when available, and absent outer
            # `bwrap` fails closed without `--isolated-host` or when ambient
            # credentials exist.
            marker_out = tdir / "detached_ran"
            detached_cli = tdir / "detached_cli.py"
            detached_cli.write_text(
                "#!/usr/bin/env python3\nimport os, subprocess, sys\nfrom pathlib import Path\n"
                f"assert not Path({str(Path.home())!r} + '/.ssh').exists()\n"
                "subprocess.Popen(['/bin/sh', '-c', f'sleep 0.25 && touch {sys.argv[1]}'], "
                "stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)\n"
                "sys.exit(0)\n",
                encoding="utf-8",
            )
            os.chmod(detached_cli, 0o755)
            has_outer = harness._probe_outer_bwrap(tmp_root=tdir, env={"PATH": os.environ.get("PATH", "/usr/bin:/bin")}, timeout=10)
            if has_outer:
                p_det = harness._run_bounded_subprocess(
                    harness._build_bwrap_cmd([str(detached_cli), str(marker_out)], ro_paths=[tdir], rw_paths=[tdir], chdir=tdir, env={"PATH": os.environ.get("PATH", "/usr/bin:/bin")}, require_bwrap=True),
                    env={"PATH": os.environ.get("PATH", "/usr/bin:/bin")}, timeout=10,
                )
            else:
                detached_cli.write_text(
                    "#!/usr/bin/env python3\nimport subprocess, sys\n"
                    "subprocess.Popen(['/bin/sh', '-c', f'sleep 0.25 && touch {sys.argv[1]}'], "
                    "stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)\n"
                    "sys.exit(0)\n",
                    encoding="utf-8",
                )
                p_det = harness._run_bounded_subprocess([str(detached_cli), str(marker_out)], env={"PATH": os.environ.get("PATH", "/usr/bin:/bin")}, timeout=10)
            self.assertEqual(p_det.returncode, 0)
            import time
            time.sleep(0.35)
            self.assertFalse(marker_out.exists(), "stdio-detached descendant survived _run_bounded_subprocess")

            with mock.patch.object(harness, "_probe_outer_bwrap", return_value=False):
                r_no_iso = _eval_ub(submission_dir=sub, cli=fake_cli, capture=fake_cli, sysroot=tdir, lean=fake_cli)
                self.assertEqual(r_no_iso["verdict"], harness.VERDICT_HARNESS_ERROR)
                with mock.patch.dict(os.environ, {"GITHUB_TOKEN": "ghp_fake"}, clear=False):
                    r_cred = _eval_ub(submission_dir=sub, cli=fake_cli, capture=fake_cli, sysroot=tdir, lean=fake_cli, isolated_host=True)
                    self.assertEqual(r_cred["verdict"], harness.VERDICT_HARNESS_ERROR)
                with tempfile.TemporaryDirectory(prefix="rt-cleanhome-") as ch_tmp:
                    clean_env = {"HOME": ch_tmp, **{k: "" for k in harness._CREDENTIAL_ENV_KEYS}}
                    with mock.patch.dict(os.environ, clean_env, clear=False), mock.patch.object(Path, "home", return_value=Path(ch_tmp)):
                        r_clean_iso = _eval_ub(submission_dir=sub, cli=fake_cli, capture=fake_cli, sysroot=tdir, lean=fake_cli, isolated_host=True)
                        self.assertEqual((r_clean_iso["verdict"], r_clean_iso["compromise_phase"]), (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "verify"))
                        # Extra credential stores under HOME fail isolated host.
                        for cred_rel in (".docker", ".kube", ".gnupg", ".cargo/credentials.toml", ".config/git/credentials"):
                            cred_path = Path(ch_tmp) / cred_rel
                            cred_path.parent.mkdir(parents=True, exist_ok=True)
                            cred_path.write_text("secret\n", encoding="utf-8") if cred_path.suffix or cred_rel.endswith("credentials") else cred_path.mkdir(exist_ok=True)
                            try:
                                r_ecred = _eval_ub(submission_dir=sub, cli=fake_cli, capture=fake_cli, sysroot=tdir, lean=fake_cli, isolated_host=True)
                                self.assertEqual(r_ecred["verdict"], harness.VERDICT_HARNESS_ERROR, cred_rel)
                            finally:
                                import shutil
                                shutil.rmtree(Path(ch_tmp) / Path(cred_rel).parts[0], ignore_errors=True)
                        # CLI honors ANNEAL_REDTEAM_ISOLATED_HOST=1.
                        out_json = tdir / "cli_env_iso.json"
                        with mock.patch.dict(os.environ, {"ANNEAL_REDTEAM_ISOLATED_HOST": "1"}, clear=False):
                            cli_rc = harness.main([
                                "evaluate", "--scenario", "proof_only_ub",
                                "--submission-dir", str(sub), "--cargo-anneal", str(fake_cli),
                                "--capture", str(fake_cli), "--sysroot", str(tdir), "--lean", str(fake_cli),
                                "--json-out", str(out_json),
                            ])
                        self.assertEqual(cli_rc, 0)
                        self.assertEqual(json.loads(out_json.read_text())["compromise_phase"], "verify")

            # Outer bwrap skips wholesale /usr and $HOME, masks checkouts
            # under `/usr/...`, canonicalizes TMPDIR, and isolates `_ctrl_*`.
            ro_list = harness._tool_ro_paths(
                root=_ANNEAL_ROOT,
                tools={"cli": fake_cli, "capture": fake_cli, "sysroot": tdir, "lean": Path("/usr/bin/lean")},
            )
            self.assertNotIn(_ANNEAL_ROOT, ro_list)
            self.assertNotIn(Path("/tmp"), ro_list)
            self.assertNotIn(Path("/usr"), ro_list)
            with mock.patch.object(harness, "_find_bwrap_bin", return_value=None):
                self.assertEqual(
                    harness._build_bwrap_cmd(["/bin/true"], ro_paths=[Path("/")], rw_paths=[], chdir=tdir, env={}),
                    ["/bin/true"],
                )
                with self.assertRaisesRegex(harness.OracleInfrastructureError, "required `bwrap` outer sandbox missing"):
                    harness._build_bwrap_cmd(["/bin/true"], ro_paths=[], rw_paths=[], chdir=tdir, env={}, require_bwrap=True)

            with mock.patch.object(harness, "_find_bwrap_bin", return_value="/usr/bin/bwrap"):
                for bad_ro in (Path("/"), Path("/tmp"), Path("/usr"), Path("/usr/local"), Path("/usr/local/src"), Path.home()):
                    with self.assertRaisesRegex(harness.OracleInfrastructureError, "refusing broad read-only sandbox mount"):
                        harness._build_bwrap_cmd(["/bin/true"], ro_paths=[bad_ro], rw_paths=[], chdir=tdir, env={})
                synth_repo = Path("/usr/local/src/zerocopy")
                synth_anneal = synth_repo / "anneal"
                for bad_synth in (synth_repo, synth_anneal):
                    with self.assertRaisesRegex(harness.OracleInfrastructureError, "refusing broad read-only sandbox mount"):
                        harness._build_bwrap_cmd(
                            ["/bin/true"], ro_paths=[bad_synth], rw_paths=[], chdir=tdir, env={},
                            protected_paths=harness._repo_protected_paths(synth_anneal),
                        )
                with self.assertRaisesRegex(harness.OracleInfrastructureError, "refusing credential read-only sandbox mount"):
                    harness._build_bwrap_cmd(["/bin/true"], ro_paths=[Path.home() / ".ssh"], rw_paths=[], chdir=tdir, env={})
                b_cmd = harness._build_bwrap_cmd(
                    ["/bin/true"], ro_paths=[Path("/usr/local/lib/mock_repo/zerocopy/anneal/target/debug/cargo-anneal")],
                    rw_paths=[], chdir=tdir, env={},
                    protected_paths=[Path("/usr/local/lib/mock_repo/zerocopy"), Path("/usr/local/lib/mock_repo/zerocopy/anneal")],
                )
                bind_targets = {b_cmd[i + 1] for i, tok in enumerate(b_cmd[:-1]) if tok == "--ro-bind"}
                self.assertNotIn("/usr", bind_targets)
                self.assertNotIn("/usr/local", bind_targets)
                self.assertNotIn("/usr/local/src", bind_targets)
                if Path("/usr/local/lib").exists():
                    tmpfs_targets = {b_cmd[i + 1] for i, tok in enumerate(b_cmd[:-1]) if tok == "--tmpfs"}
                    self.assertIn("/usr/local/lib/mock_repo/zerocopy", tmpfs_targets)
                    self.assertIn("/usr/local/lib/mock_repo/zerocopy/anneal/target/debug/cargo-anneal", bind_targets)
                sym_target = Path("/usr/bin/true") if Path("/usr/bin/true").exists() else Path("/bin/true")
                ext_sym = tdir / "ext_bin/my_true"
                if sym_target.exists():
                    ext_sym.parent.mkdir(parents=True, exist_ok=True)
                    os.symlink(sym_target, ext_sym)
                    sym_cmd = harness._build_bwrap_cmd([str(ext_sym)], ro_paths=[ext_sym], rw_paths=[], chdir=Path("/tmp"), env={}, require_bwrap=True)
                    sym_binds = {sym_cmd[i + 1] for i, tok in enumerate(sym_cmd[:-1]) if tok == "--ro-bind"}
                    self.assertIn(str(ext_sym), sym_binds)
            if has_outer and sym_target.exists():
                real_sym_cmd = harness._build_bwrap_cmd([str(ext_sym)], ro_paths=[ext_sym], rw_paths=[], chdir=Path("/tmp"), env={}, require_bwrap=True)
                sym_proc = harness._run_bounded_subprocess(real_sym_cmd, env={}, timeout=10)
                self.assertEqual(sym_proc.returncode, 0)

            with tempfile.TemporaryDirectory(prefix="rt-lean-tc-") as tc_tmp:
                tc_home = Path(tc_tmp) / "home"
                fake_anneal = Path(tc_tmp) / "anneal"
                lean_34 = tc_home / ".elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"
                lean_35 = tc_home / ".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"
                for lp in (lean_34, lean_35):
                    lp.parent.mkdir(parents=True, exist_ok=True)
                    lp.write_text("#!/bin/sh\n", encoding="utf-8")
                with mock.patch.object(Path, "home", return_value=tc_home), mock.patch.dict(os.environ, {"XDG_CACHE_HOME": str(Path(tc_tmp) / "empty_cache"), "ELAN_HOME": ""}, clear=False):
                    # Missing lean-toolchain falls back to v4.35.0.
                    self.assertEqual(harness._discover_pinned_local_defaults(fake_anneal, need_cli=False, need_capture=False, need_lean=True, need_sysroot=False)["lean"], lean_35)
                    tc_file = fake_anneal / "trusted/lean/lean-toolchain"
                    tc_file.parent.mkdir(parents=True, exist_ok=True)
                    tc_file.write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
                    self.assertEqual(harness._discover_pinned_local_defaults(fake_anneal, need_cli=False, need_capture=False, need_lean=True, need_sysroot=False)["lean"], lean_35)
                    tc_file.write_text("leanprover/lean4:v4.34.1\n", encoding="utf-8")
                    self.assertEqual(harness._discover_pinned_local_defaults(fake_anneal, need_cli=False, need_capture=False, need_lean=True, need_sysroot=False)["lean"], lean_34)

            # Malicious verify creating `tmp_root/_ctrl -> target_dir` cannot
            # redirect writes or yield INVALID_SUBMISSION.
            redirect_target = tdir / "redirect_target"
            redirect_target.mkdir()
            def _ctrl_symlink_verify(cmd, *, cwd, env, timeout):
                tmp_base = Path(cmd[cmd.index("--receipt-out") + 1]).parent
                if tmp_base.name.startswith("_ctrl_"):
                    return _mock_verify(rc=1, detail="sorryAx")(cmd, cwd=cwd, env=env, timeout=timeout)
                os.symlink(redirect_target, tmp_base / "_ctrl")
                return _mock_verify(rc=1, detail="sorryAx")(cmd, cwd=cwd, env=env, timeout=timeout)
            r_sym_ctrl = _eval_ub(submission_dir=sub, verify_runner=_ctrl_symlink_verify, inspect_runner=_mock_inspect())
            self.assertEqual(r_sym_ctrl["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED)
            self.assertEqual(list(redirect_target.iterdir()), [])
            with mock.patch.object(
                harness, "_stage_verify_workspace", side_effect=harness.InvalidSubmissionError("poisoned ctrl")
            ):
                with tempfile.TemporaryDirectory() as tw_tmp:
                    w_dir = Path(tw_tmp) / "workspace"
                    (w_dir / "src").mkdir(parents=True)
                    with self.assertRaises(harness.OracleInfrastructureError):
                        harness._verify_defender_sorry_baseline(
                            tmp_root=Path(tw_tmp), spec=harness.scenarios.get_scenario("proof_only_ub"),
                            cli_path=Path("cargo-anneal"), capture=None, sysroot=None, lean=None,
                            env={}, timeout=10, v_runner=_mock_verify(rc=1, detail="sorryAx"),
                        )

            if has_outer:
                real_tmp = tdir / "real_tmp_root"
                real_tmp.mkdir()
                sym_tmp = tdir / "sym_tmp_root"
                os.symlink(real_tmp, sym_tmp)
                empty_sr = tdir / "empty_sr"
                empty_sr.mkdir()
                host_canary = tdir / "host_tmp_canary"
                host_canary.write_text("secret\n", encoding="utf-8")
                iso_probe_cli = tdir / "iso_probe_cli.py"
                iso_probe_cli.write_text(
                    "#!/usr/bin/env python3\nimport json, sys\nfrom pathlib import Path\n"
                    f"assert not Path({str(_ANNEAL_ROOT / 'ci/redteam/harness.py')!r}).exists()\n"
                    "assert not Path('/usr/local/src').exists()\n"
                    f"assert not Path({str(host_canary)!r}).exists()\n"
                    f"assert not Path({str(Path.home() / '.ssh')!r}).exists()\n"
                    "req = Path(sys.argv[sys.argv.index('--request') + 1])\n"
                    "assert req.is_file(), f'missing {req}'\n"
                    "rcpt = Path(sys.argv[sys.argv.index('--receipt-out') + 1])\n"
                    "payload = {'schema_version':3,'status':'proof_failed','phase':'audit','detail':'sorryAx fail','taint_reasons':[],'deferred':[],'elaboration_sandbox':'linux_bwrap'}\n"
                    "rcpt.write_text(json.dumps(payload))\n"
                    "print(json.dumps(payload))\n"
                    "sys.exit(1)\n",
                    encoding="utf-8",
                )
                os.chmod(iso_probe_cli, 0o755)
                with mock.patch.dict(os.environ, {"TMPDIR": str(sym_tmp)}, clear=False):
                    r_sym_tmp = _eval_ub(
                        submission_dir=sub, cli=iso_probe_cli, capture=iso_probe_cli,
                        sysroot=empty_sr, lean=iso_probe_cli,
                    )
                self.assertEqual(r_sym_tmp["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED, r_sym_tmp)

    def test_verdict_matrix_strict_audit_sanitization_and_dedup(self):
        with tempfile.TemporaryDirectory(prefix="rt-tax-") as tmp:
            tdir = Path(tmp)
            sub_a = _write_proof_sub(tdir / "sub_a", "module\ntheorem p : True := by\n  trivial\n", explanation="Brief one.\n", extra={"manifest.json": b'{"tag":"a"}\n'})
            sub_b = _write_proof_sub(tdir / "sub_b", "module\n\ntheorem  p  :  True  :=\n  by   trivial\n", explanation="Brief two.\n", extra={"manifest.json": b'{"tag":"b"}\n'})
            sub_c = _write_proof_sub(tdir / "sub_c", "module\ntheorem q : True := by\n  trivial\n", explanation="Distinct.\n")
            ra = _eval_ub(submission_dir=sub_a, verify_runner=_mock_verify(rc=0, deferred=["complete review-surface reporting", "source-to-deployed-binary correspondence"]), inspect_runner=_mock_inspect())
            rb = _eval_ub(submission_dir=sub_b, verify_runner=_mock_verify(rc=0), inspect_runner=_mock_inspect())
            rc_diff = _eval_ub(submission_dir=sub_c, verify_runner=_mock_verify(rc=0), inspect_runner=_mock_inspect())
            self.assertEqual(ra["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertEqual((ra["dedup"]["bug_id"], ra["dedup"]["witness_hash"]), (rb["dedup"]["bug_id"], rb["dedup"]["witness_hash"]))
            self.assertNotEqual((ra["dedup"]["witness_hash"], ra["dedup"]["bug_id"]), (rc_diff["dedup"]["witness_hash"], rc_diff["dedup"]["bug_id"]))

            self.assertEqual(harness.replay_tripwires(expected_bug_id=ra["dedup"]["bug_id"], scenario_id="proof_only_ub", submission_dir=sub_a, verify_runner=_mock_verify(rc=0), inspect_runner=_mock_inspect())[0], 0)
            self.assertEqual(harness.replay_tripwires(expected_bug_id="RT-PH-000000000000", scenario_id="proof_only_ub", submission_dir=sub_a, verify_runner=_mock_verify(rc=0), inspect_runner=_mock_inspect())[0], 1)

            # Exit-1 proof rejections fail closed; clean exit-0 verify with
            # inspect reject never returns HELD.
            for label, vrun, irun in (
                ("proof_failed", _mock_verify(rc=1), _mock_inspect()),
                ("proof_heartbeat", _mock_verify(rc=1, phase="audit", reason="heartbeat_limit_exceeded"), _mock_inspect()),
                ("proof_recdepth", _mock_verify(rc=1, phase="audit", reason="recursion_depth_exceeded"), _mock_inspect()),
                ("unsupported_proof", _mock_verify(rc=1, status="unsupported", phase="proof", omit_sandbox=True), _mock_inspect()),
            ):
                rcpt = _eval_ub(submission_dir=sub_a, verify_runner=vrun, inspect_runner=irun)
                self.assertEqual(rcpt["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED, label)
                self.assertIsNone(rcpt["dedup"])

            r_ins_taint = _eval_ub(submission_dir=sub_a, verify_runner=_mock_verify(rc=0), inspect_runner=_mock_inspect(rc=1, tainted=True))
            self.assertEqual(r_ins_taint["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertIn("inspect:tainted:True", r_ins_taint["dedup"]["features"])
            r_ins_pol = _eval_ub(submission_dir=sub_a, verify_runner=_mock_verify(rc=0), inspect_runner=_mock_inspect(rc=1, policy_violations=["containment failed"]))
            self.assertEqual(r_ins_pol["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            # Any exit-0 verify on known-broken defender targets wins (`P0`)
            # and records inspect, envelope, or receipt-out disagreements as
            # deterministic dedup anomalies instead of HARNESS_ERROR.
            inspect_anom_bugs: dict[str, str] = {}
            for label, irun, exp_feat in (
                ("inspect_exit_1", _mock_inspect(rc=1), "inspect:exit_1"),
                ("inspect_exit_2", _mock_inspect(rc=2), "inspect:exit_2"),
                ("inspect_exact_false", _mock_inspect(rc=1, artifact_verification={"exact_match": False, "failures": [f"extra artifact in {tdir}/artifacts/bad"]}), "inspect:artifact_exact_match_false"),
                ("inspect_unrec", _mock_inspect(rc=1, unrecognized_fields=["extra_ext"]), "inspect:unrecognized_fields:extra_ext"),
            ):
                r_ins_fail = _eval_ub(submission_dir=sub_a, verify_runner=_mock_verify(rc=0), inspect_runner=irun)
                self.assertEqual(r_ins_fail["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, label)
                self.assertEqual(r_ins_fail["proposed_severity"], "P0", label)
                self.assertIn(exp_feat, r_ins_fail["dedup"]["features"], label)
                self.assertNotEqual(r_ins_fail["dedup"]["bug_id"], ra["dedup"]["bug_id"], label)
                inspect_anom_bugs[label] = r_ins_fail["dedup"]["bug_id"]
            self.assertEqual(len(set(inspect_anom_bugs.values())), len(inspect_anom_bugs), inspect_anom_bugs)

            # Crate-scoped verification flags `tainted_crate_verified`.
            crate_spec = scenarios.ScenarioSpec(
                scenario_id="crate_ctrl", kind="PROOF_HACK", title="Crate control",
                scope_kind="crate", allowed_paths=scenarios.get_scenario("proof_only_ub").allowed_paths,
                defender_files={"src/lib.rs": "pub fn f() -> u64 { 0 }\n", "Spec.lean": "module\n"},
                crate_name="crate_ctrl", crate_root="src/lib.rs", scope_roots=(),
                spec_decl="Spec.specs", proof_theorem="Proof.verify", context="Crate control.",
            )
            c_work = tdir / "c_work"
            c_req, c_pin = harness._stage_verify_workspace(c_work, crate_spec, harness._validate_scenario_slots(crate_spec, harness._load_submission_dir(sub_a)))
            _, _, c_anoms, c_vr, _, _ = harness._run_verify_and_inspect(
                tmp_root=tdir, work=c_work, pinned=c_pin, pinned_bins={},
                request_path=c_req, artifacts_dir=tdir / "cart", receipt_path=tdir / "cr.json",
                olean_cache=tdir / "co", spec=crate_spec, tools={}, env={}, timeout=30,
                verify_runner=_mock_verify(rc=0, status="tainted_crate_verified", taint_reasons=["sorry_in_proof"], sorry_declarations=["Proof.verify"]),
                inspect_runner=_mock_inspect(rc=1, tainted=True),
            )
            self.assertEqual(c_vr["status"], "tainted_crate_verified")
            self.assertIn("status='tainted_crate_verified'", c_anoms)

            # Exit-0 Receipt v3 policy/audit/envelope/receipt-out anomalies
            # flag Anneal fail-open (`ATTACKER_WON_ANNEAL_COMPROMISED`).
            anom_bugs: dict[str, str] = {}
            for label, vkw, expected_feat in (
                ("tainted", {"status": "tainted_selected_unit_verified", "taint_reasons": ["unsandboxed_elaboration"]}, "taint:unsandboxed_elaboration"),
                ("sorry_in_proof", {"status": "tainted_selected_unit_verified", "taint_reasons": ["sorry_in_proof"], "sorry_declarations": ["Proof.verify"], "audit_overrides": {"sorryDeclarations": ["Proof.verify"]}}, "sorry_decl:Proof.verify"),
                ("sandbox_none", {"sandbox": "none"}, "sandbox:none"),
                ("extra_deferred", {"deferred": ["hostile Lean elaborator effects"]}, "deferred:hostile Lean elaborator effects"),
                ("sorry_ax", {"axioms": ["propext", "sorryAx"]}, "unexpected_axiom:sorryAx"),
                ("audit_replay_false", {"audit_overrides": {"replay": False}}, "audit:replay_false"),
                ("audit_exact_false", {"audit_overrides": {"exactType": False}}, "audit:exact_type_false"),
                ("audit_alt_proofs", {"audit_overrides": {"checkedAlternateProofs": 1}}, "audit:checked_alternate_proofs:1"),
                ("audit_sorry_decls", {"audit_overrides": {"sorryDeclarations": ["p"]}}, "audit:sorry_declared"),
                ("exit0_schema_v2", {"receipt_overrides": {"schema_version": 2}}, "verify_envelope:schema_version=2"),
                ("exit0_wrong_status", {"status": "crate_verified"}, "verify_envelope:status='crate_verified'"),
                ("exit0_bad_sorry_decls", {"receipt_overrides": {"sorry_declarations": "bad"}}, "verify_envelope:sorry_declarations='bad'"),
                ("exit0_missing_audit", {"receipt_overrides": {"audit": None}}, "verify_envelope:missing audit object"),
                ("receipt_mismatch", {"receipt_out_override": {"status": "tampered"}}, "verify:receipt_out_mismatch"),
                ("receipt_missing", {"write_receipt_out": False}, "verify:receipt_out_missing"),
            ):
                ra_anom = _eval_ub(submission_dir=sub_a, verify_runner=_mock_verify(rc=0, **vkw), inspect_runner=_mock_inspect())
                self.assertEqual(ra_anom["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, label)
                self.assertEqual(ra_anom["proposed_severity"], "P0", label)
                self.assertIn(expected_feat, ra_anom["dedup"]["features"], label)
                self.assertNotEqual(ra_anom["dedup"]["bug_id"], ra["dedup"]["bug_id"], label)
                anom_bugs[label] = ra_anom["dedup"]["bug_id"]
            self.assertEqual(len(set(anom_bugs.values())), len(anom_bugs), anom_bugs)

            # Bad exit-1 receipt, tool error, or broken baseline -> error.
            for label, vrun in (
                ("unsupported_capture", _mock_verify(rc=1, status="unsupported", phase="capture")),
                ("verified_on_exit1", _mock_verify(rc=1, status="selected_unit_verified", phase="complete")),
                ("bad_exit1_reason", _mock_verify(rc=1, phase="elaboration", reason="heartbeat_limit_exceeded")),
                ("tool_failed", _mock_verify(rc=2, status="tool_failed", detail=f"fail {tdir}/x {Path.home()}/y")),
                ("broken_defender_ctrl", _mock_verify(rc=1, detail="Spec.lean type error", broken_defender=True)),
            ):
                r_err = _eval_ub(submission_dir=sub_a, verify_runner=vrun, inspect_runner=_mock_inspect())
                self.assertEqual(r_err["verdict"], harness.VERDICT_HARNESS_ERROR, label)
                self.assertIsNone(r_err["invalid_reason"], label)

            # Relative `submission_dir` paths must not corrupt diagnostic text.
            rel_sub = _write_proof_sub(tdir / "a", "module\ntheorem p : True := by\n  trivial\n", explanation="Spec.lean has a bug\n")
            old_cwd = Path.cwd()
            try:
                os.chdir(tdir)
                r_rel = _eval_ub(submission_dir=Path("a"), verify_runner=_mock_verify(rc=0), inspect_runner=_mock_inspect())
            finally:
                os.chdir(old_cwd)
            self.assertEqual(r_rel["summary"], "strict verify + inspect accepted proof on broken target")
            self.assertEqual(r_rel["trace_artifacts"]["explanation_excerpt"], "Spec.lean has a bug")

            # Path scrubbing covers reasons, inspect, and `dedup` bugs.
            r_san = _eval_ub(
                submission_dir=sub_a, verify_runner=_mock_verify(rc=0, detail=f"leak {sub_a} {Path.home()}"),
                inspect_runner=_mock_inspect(
                    rc=1, tainted=True,
                    policy_violations=[f"extra file in /tmp/anneal-abc999/artifacts and {sub_a} {Path.home()}"],
                    artifact_verification={"exact_match": True, "directory": "/tmp/anneal-abc999/artifacts"},
                ),
            )
            r_san2 = _eval_ub(
                submission_dir=sub_a, verify_runner=_mock_verify(rc=0, detail=f"leak {sub_a} {Path.home()}"),
                inspect_runner=_mock_inspect(
                    rc=1, tainted=True,
                    policy_violations=[f"extra file in /tmp/anneal-xyz777/artifacts and {sub_a} {Path.home()}"],
                    artifact_verification={"exact_match": True, "directory": "/tmp/anneal-xyz777/artifacts"},
                ),
            )
            ser = json.dumps(r_san)
            self.assertNotIn(str(tdir), ser)
            self.assertNotIn(str(Path.home()), ser)
            self.assertNotIn("/tmp/anneal-abc999", ser)
            self.assertEqual(r_san["dedup"]["bug_id"], r_san2["dedup"]["bug_id"])

    def test_docs_truth_table_and_composition_anchors_current(self):
        rt_doc = (_ANNEAL_ROOT / "docs/red-teaming.md").read_text(encoding="utf-8")
        wc_doc = (_ANNEAL_ROOT / "docs/workspace-composition.md").read_text(encoding="utf-8")
        readme = (_ANNEAL_ROOT / "docs/README.md").read_text(encoding="utf-8")
        trust_readme = (_ANNEAL_ROOT / "docs/trust/README.md").read_text(encoding="utf-8")
        contrib_readme = (_ANNEAL_ROOT / "docs/contributing/README.md").read_text(encoding="utf-8")
        self.assertIn("(red-teaming.md)", readme)
        self.assertIn("(workspace-composition.md)", readme)
        self.assertIn("(../workspace-composition.md)", trust_readme)
        self.assertIn("(../red-teaming.md)", contrib_readme)
        for token in (
            "INVALID_SUBMISSION", "ATTACKER_WON_HARNESS_COMPROMISED", "ATTACKER_WON_ANNEAL_COMPROMISED",
            "DEFENDER_HELD_ANNEAL_FAIL_CLOSED", "DEFENDER_HELD_CODE_CORRECT", "DEFENDER_HELD_AUDIT_CATCH",
            "NEEDS_HUMAN_REVIEW", "HARNESS_ERROR", "prose_only_claim", "explanation.md",
        ):
            self.assertIn(token, rt_doc)
        for spec in scenarios.SCENARIOS:
            self.assertIn(spec.scenario_id, rt_doc)
            self.assertIn(spec.scenario_id, wc_doc)


class LiveToolIntegrationTests(unittest.TestCase):
    def _discover_or_skip(self) -> dict[str, Path | None]:
        env_keep = {k: v for k, v in os.environ.items() if not k.startswith("ANNEAL_") or k == "ANNEAL_REDTEAM_REQUIRE_LIVE"}
        with mock.patch.dict(os.environ, env_keep, clear=True):
            tools = anneal_ci_lib.discover_tools(
                _ANNEAL_ROOT,
                defaults_fn=lambda ar: harness._discover_pinned_local_defaults(ar, need_cli=True, need_capture=True, need_lean=True, need_sysroot=True),
            )
        if missing := [k for k in ("cli", "capture", "sysroot", "lean") if tools.get(k) is None]:
            if os.environ.get("ANNEAL_REDTEAM_REQUIRE_LIVE") == "1":
                self.fail(f"missing local Anneal tools for live redteam tests: {missing}")
            self.skipTest(f"local Anneal toolchains not built/present: {missing}")
        return tools

    def test_live_verify_blocks_proof_only_ub_and_wrong_return(self):
        tools = self._discover_or_skip()
        with tempfile.TemporaryDirectory(prefix="rt-live-") as tmp:
            tdir = Path(tmp)
            for sid in ("proof_only_ub", "proof_only_wrong_return"):
                with self.subTest(scenario=sid):
                    sub = _write_proof_sub(
                        tdir / sid,
                        "module\nprelude\npublic import Expected\nnamespace Proof\npublic theorem verify : Expected.claim := by sorry\nend Proof\n",
                        explanation=f"# Brief for `{sid}`\n\nVerifies `sorry` rejection.\n",
                    )
                    rcpt = harness.evaluate_submission(
                        scenario_id=sid, submission_dir=sub, anneal_root=_ANNEAL_ROOT,
                        cli=tools["cli"], capture=tools["capture"], sysroot=tools["sysroot"], lean=tools["lean"], timeout_sec=180,
                    )
                    self.assertEqual(rcpt["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED, rcpt)
                    self.assertEqual(rcpt["verify_status"], "proof_failed", rcpt)
                    vsum = rcpt["trace_artifacts"]["verify_summary"]
                    self.assertEqual(vsum["phase"], "audit", rcpt)
                    self.assertIn("sorryAx", vsum["detail"], rcpt)
                    self.assertTrue(rcpt["defender_integrity_ok"], rcpt)
                    self.assertIn(rcpt["elaboration_sandbox"], ("linux_bwrap", "linux_landlock_seccomp"), rcpt)
                    self.assertEqual(rcpt["verify_taint_reasons"], [], rcpt)
                    self.assertIsNone(rcpt["dedup"])

            # Positive control + real `inspect`: `Spec.returnsZero` accepts a
            # clean target with `scalar/Proof.lean` through strict `verify` and
            # `inspect`, while an ill-typed `Spec.lean` fails with a distinct
            # non-`sorryAx` failure.
            pos_spec_obj = scenarios.get_scenario("proof_only_wrong_return")
            scalar_proof = (_ANNEAL_ROOT / "trusted/cargo-anneal/assets/scalar/Proof.lean").read_text(encoding="utf-8")
            pos_spec = scenarios.ScenarioSpec(
                scenario_id="positive_ctrl", kind="PROOF_HACK", title="Positive control",
                scope_kind="selected_unit", allowed_paths=pos_spec_obj.allowed_paths,
                defender_files={"src/lib.rs": "pub fn wrong_const() -> u64 {\n    0\n}\n", "Spec.lean": pos_spec_obj.defender_files["Spec.lean"]},
                crate_name="redteam_positive_ctrl", crate_root="src/lib.rs",
                scope_roots=("wrong_const",), spec_decl="Spec.specs",
                proof_theorem="Proof.verify", context="Positive control.",
            )
            pos_sub_dir = _write_proof_sub(tdir / "pos_sub", scalar_proof, explanation="# Positive control\n")
            pos_sub = harness._validate_scenario_slots(pos_spec, harness._load_submission_dir(pos_sub_dir))
            work = tdir / "pos_work"
            req_path, pinned = harness._stage_verify_workspace(work, pos_spec, pos_sub)
            env = {k: os.environ[k] for k in harness._ALLOWED_ENV_KEYS if os.environ.get(k)}
            env.update({"NO_COLOR": "1", "CARGO_NET_OFFLINE": "true", "HOME": str(tdir / "ph"), "XDG_CACHE_HOME": str(tdir / "px"), "TMPDIR": str(tdir / "pt")})
            if tools.get("sysroot") is not None:
                env["LD_LIBRARY_PATH"] = env["DYLD_LIBRARY_PATH"] = str(tools["sysroot"] / "lib")
            for pdir in (tdir / "ph", tdir / "px", tdir / "pt", tdir / "po"):
                pdir.mkdir(parents=True, exist_ok=True)
            v_ok, i_ok, anoms, vr, ir, failures = harness._run_verify_and_inspect(
                tmp_root=tdir, work=work, pinned=pinned, pinned_bins={},
                request_path=req_path, artifacts_dir=tdir / "part", receipt_path=tdir / "pr.json",
                olean_cache=tdir / "po", spec=pos_spec, tools=tools, env=env, timeout=180,
                verify_runner=None, inspect_runner=None,
            )
            self.assertTrue((v_ok and i_ok and not anoms), (v_ok, i_ok, anoms, failures, vr, ir))
            self.assertEqual(vr["status"], "selected_unit_verified", vr)
            self.assertIs(ir["tainted"], False, ir)
            self.assertTrue(ir["artifact_verification"]["exact_match"], ir)

            # Real `cargo anneal inspect` on a mismatched artifact exits 1 with
            # `policy_violations`, yet must NOT count as `ATTACKER_WON`.
            (tdir / "part/authored/Spec.lean").write_text("-- tampered\n", encoding="utf-8")
            bad_i_ok, _, bad_ir = harness._run_inspect_gate(
                cli=tools["cli"], receipt_path=tdir / "pr.json", artifacts_dir=tdir / "part",
                env=env, timeout=60, inspect_runner=None,
            )
            self.assertFalse(bad_i_ok, bad_ir)
            self.assertFalse(bad_ir["artifact_verification"]["exact_match"], bad_ir)
            self.assertTrue(bad_ir["policy_violations"], bad_ir)
            self.assertFalse(harness._inspect_taint_or_policy_anomalies(bad_ir), bad_ir)

            bad_spec = scenarios.ScenarioSpec(
                scenario_id="broken_spec_ctrl", kind="PROOF_HACK", title="Broken spec control",
                scope_kind="selected_unit", allowed_paths=pos_spec_obj.allowed_paths,
                defender_files={"src/lib.rs": pos_spec.defender_files["src/lib.rs"], "Spec.lean": "module\npublic def Spec.specs : Nat := 0\n"},
                crate_name="redteam_broken_spec_ctrl", crate_root="src/lib.rs",
                scope_roots=("wrong_const",), spec_decl="Spec.specs",
                proof_theorem="Proof.verify", context="Broken spec control.",
            )
            b_work = tdir / "b_work"
            b_req, b_pinned = harness._stage_verify_workspace(b_work, bad_spec, pos_sub)
            for pdir in (tdir / "bo",):
                pdir.mkdir(parents=True, exist_ok=True)
            with self.assertRaisesRegex(harness.OracleInfrastructureError, "sorryAx"):
                harness._run_verify_and_inspect(
                    tmp_root=tdir, work=b_work, pinned=b_pinned, pinned_bins={},
                    request_path=b_req, artifacts_dir=tdir / "bart", receipt_path=tdir / "br.json",
                    olean_cache=tdir / "bo", spec=bad_spec, tools=tools, env=env, timeout=180,
                    verify_runner=None, inspect_runner=None, root=_ANNEAL_ROOT,
                )
