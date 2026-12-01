#!/usr/bin/env python3
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""End-to-end tests for `anneal-clang-dump --tsa-hints-output`.

Run with:
  python3 anneal/tools/anneal-clang-dump/tests/test_tsa_hints.py \
    --bin /path/to/anneal-clang-dump

Alternatively, set `ANNEAL_CLANG_DUMP=/path/to/anneal-clang-dump`.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

FIXTURE = Path(__file__).resolve().parent / "tsa_fixture.cc"
COMPILER_FLAGS = ["-std=c++20", "-fno-exceptions", "-Wthread-safety", "-Werror"]
CLANG_DUMP_BIN: str = ""
FORBIDDEN_BUNDLE_KEYS = {
    "trust_level", "capabilities", "guarded_decls", "function_locks",
    "guarded_by", "pt_guarded_by", "exclusive_locks_required",
    "shared_locks_required", "locks_excluded",
}


def run_dump(args: list[str]) -> subprocess.CompletedProcess[str]:
  cmd = [CLANG_DUMP_BIN, *args, str(FIXTURE), "--", *COMPILER_FLAGS]
  return subprocess.run(cmd, capture_output=True, text=True, check=False)


def walk_json(obj: object, keys: set[str], kinds: set[str]) -> None:
  if isinstance(obj, dict):
    for k, v in obj.items():
      keys.add(k)
      if k == "kind" and isinstance(v, str):
        kinds.add(v)
      walk_json(v, keys, kinds)
  elif isinstance(obj, list):
    for item in obj:
      walk_json(item, keys, kinds)


class TsaHintsSidecarTest(unittest.TestCase):
  """Verify sidecar extraction, isolation, determinism, and CLI errors."""

  def test_extracts_all_five_tsa_attributes_and_capabilities(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      bundle_path = Path(tmp) / "bundle.json"
      hints_path = Path(tmp) / "hints.json"
      res = run_dump(
          [f"--output={bundle_path}", f"--tsa-hints-output={hints_path}"]
      )
      self.assertEqual(res.returncode, 0, msg=res.stderr)
      hints = json.loads(hints_path.read_text(encoding="utf-8"))

      self.assertEqual(hints["schema_version"], 1)
      self.assertEqual(hints["trust_level"], "untrusted_hint_sidecar")
      self.assertIn("RawCppBundle", hints["note"])
      self.assertIn("Trusted.CppAst", hints["note"])
      self.assertEqual(hints["tu_main_file"], "tsa_fixture.cc")

      caps = {c["qualified_name"]: c for c in hints["capabilities"]}
      self.assertEqual(caps["Mutex"]["record_id"], "struct.Mutex")
      self.assertEqual(caps["Mutex"]["capability_name"], "mutex")
      self.assertFalse(caps["Mutex"]["is_shared_capability"])
      self.assertFalse(caps["Mutex"]["is_scoped_lockable"])
      self.assertEqual(caps["ScopedLock"]["record_id"], "struct.ScopedLock")
      self.assertIsNone(caps["ScopedLock"]["capability_name"])
      self.assertTrue(caps["ScopedLock"]["is_scoped_lockable"])

      guarded = {
          (g["decl_kind"], g["qualified_name"], g["attr_kind"]): g
          for g in hints["guarded_decls"]
      }
      expected_guarded = {
          ("field", "Counter::value_", "guarded_by"): (
              "struct.Counter", "Counter", "mu_"
          ),
          ("field", "Counter::ptr_", "pt_guarded_by"): (
              "struct.Counter", "Counter", "mu_"
          ),
          ("field", "Counter::dual_", "guarded_by"): (
              "struct.Counter", "Counter", "mu_"
          ),
          ("field", "Counter::dual_", "pt_guarded_by"): (
              "struct.Counter", "Counter", "g_mu"
          ),
          ("static_member", "Counter::shared_count_", "guarded_by"): (
              "struct.Counter", "Counter", "g_mu"
          ),
          ("global", "g_total", "guarded_by"): (None, "", "g_mu"),
          ("global", "g_slot", "pt_guarded_by"): (None, "", "g_mu"),
      }
      for key, (rec_id, scope, lock_expr) in expected_guarded.items():
        self.assertIn(key, guarded, msg=f"missing guarded decl {key}")
        entry = guarded[key]
        self.assertEqual(entry["owner_record_id"], rec_id)
        self.assertEqual(entry["owner_scope"], scope)
        self.assertEqual(entry["lock_expr"], lock_expr)
        self.assertEqual(entry["location"]["file"], "tsa_fixture.cc")
        self.assertGreater(entry["location"]["line"], 0)

      fn_locks = {f["qualified_name"]: f for f in hints["function_locks"]}
      expected_fns = {
          "Counter::inc": (["mu_"], [], []),
          "Counter::read": ([], ["mu_"], []),
          "Counter::sync_add": (["g_mu", "mu_"], [], []),
          "Counter::reset": ([], [], ["mu_"]),
          "Counter::read_via_scoped_lock": ([], [], ["mu_"]),
          "bump_global": (["g_mu"], [], []),
          "free_unlocked": ([], [], ["g_mu"]),
      }
      for qname, (excl, shared, excluded) in expected_fns.items():
        self.assertIn(qname, fn_locks, msg=f"missing function_locks {qname}")
        entry = fn_locks[qname]
        self.assertTrue(entry["symbol"])
        self.assertEqual(entry["exclusive_locks_required"], excl)
        self.assertEqual(entry["shared_locks_required"], shared)
        self.assertEqual(entry["locks_excluded"], excluded)
        self.assertEqual(entry["location"]["file"], "tsa_fixture.cc")

  def test_raw_cpp_bundle_byte_identical_and_tsa_free(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      b_without = Path(tmp) / "bundle_without.json"
      b_with = Path(tmp) / "bundle_with.json"
      hints = Path(tmp) / "hints.json"

      r_without = run_dump([f"--output={b_without}"])
      r_with = run_dump([f"--output={b_with}", f"--tsa-hints-output={hints}"])
      self.assertEqual(r_without.returncode, 0, msg=r_without.stderr)
      self.assertEqual(r_with.returncode, 0, msg=r_with.stderr)
      self.assertEqual(b_without.read_bytes(), b_with.read_bytes())

      keys: set[str] = set()
      kinds: set[str] = set()
      walk_json(json.loads(b_with.read_text(encoding="utf-8")), keys, kinds)
      self.assertTrue(keys.isdisjoint(FORBIDDEN_BUNDLE_KEYS))
      self.assertNotIn("unsupported_stmt", kinds)
      self.assertNotIn("unsupported_expr", kinds)

  def test_deterministic_and_stdout_routing(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      b1, b2, b3 = Path(tmp) / "b1", Path(tmp) / "b2", Path(tmp) / "b3"
      h1, h2 = Path(tmp) / "h1", Path(tmp) / "h2"

      r1 = run_dump([f"--output={b1}", f"--tsa-hints-output={h1}"])
      r2 = run_dump([f"--output={b2}", f"--tsa-hints-output={h2}"])
      r3 = run_dump([f"--output={b3}", "--tsa-hints-output=-"])
      for r in (r1, r2, r3):
        self.assertEqual(r.returncode, 0, msg=r.stderr)
      self.assertEqual(h1.read_bytes(), h2.read_bytes())
      self.assertEqual(r3.stdout.encode("utf-8"), h1.read_bytes())
      self.assertEqual(b1.read_bytes(), b3.read_bytes())

  def test_entry_reachability_scopes_tsa_hints(self) -> None:
    with tempfile.TemporaryDirectory() as tmp:
      bundle = Path(tmp) / "bundle.json"
      hints_path = Path(tmp) / "hints.json"
      res = run_dump([
          "--entry=bump_global",
          f"--output={bundle}",
          f"--tsa-hints-output={hints_path}",
      ])
      self.assertEqual(res.returncode, 0, msg=res.stderr)
      hints = json.loads(hints_path.read_text(encoding="utf-8"))
      self.assertEqual(
          {f["qualified_name"] for f in hints["function_locks"]},
          {"bump_global"},
      )
      self.assertEqual(
          {g["qualified_name"] for g in hints["guarded_decls"]},
          {"g_total", "g_slot"},
      )
      self.assertEqual(
          {c["qualified_name"] for c in hints["capabilities"]}, {"Mutex"}
      )

  def test_rejects_conflicting_or_unwritable_output_paths(self) -> None:
    for bad_args in (
        ["--tsa-hints-output=-"],
        ["--output=-", "--tsa-hints-output=-"],
    ):
      res = run_dump(bad_args)
      self.assertNotEqual(res.returncode, 0)
      self.assertIn("cannot both be", res.stderr)

    with tempfile.TemporaryDirectory() as tmp:
      same = Path(tmp) / "shared.json"
      r_same = run_dump([f"--output={same}", f"--tsa-hints-output={same}"])
      self.assertNotEqual(r_same.returncode, 0)
      self.assertIn("distinct path", r_same.stderr)
      self.assertFalse(same.exists())

      # Unwritable sidecar with stdout bundle must fail without stdout output.
      bad = Path(tmp) / "missing_dir" / "hints.json"
      r_bad = run_dump([f"--tsa-hints-output={bad}"])
      self.assertNotEqual(r_bad.returncode, 0)
      self.assertIn("cannot open", r_bad.stderr)
      self.assertEqual(r_bad.stdout, "")


def main() -> int:
  parser = argparse.ArgumentParser(description=__doc__)
  parser.add_argument(
      "--bin",
      default=os.environ.get("ANNEAL_CLANG_DUMP", ""),
      help="Path to the compiled anneal-clang-dump binary.",
  )
  args = parser.parse_args()
  if not args.bin:
    parser.error(
        "pass --bin /path/to/anneal-clang-dump or set ANNEAL_CLANG_DUMP"
    )
  global CLANG_DUMP_BIN
  CLANG_DUMP_BIN = args.bin
  suite = unittest.defaultTestLoader.loadTestsFromTestCase(TsaHintsSidecarTest)
  result = unittest.TextTestRunner(verbosity=2).run(suite)
  return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
  raise SystemExit(main())
