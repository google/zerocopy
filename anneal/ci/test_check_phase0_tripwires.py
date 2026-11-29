# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for the modular Phase-0 tripwire CI and Git-history checker."""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))

from tripwire_checker import (
    FilesystemRepoView, check_phase0_diff, check_phase1_cleanup,
    check_tree, load_known_bugs,
)


REPO_ROOT = Path(__file__).resolve().parents[2]
LIVE_TRIPWIRES = REPO_ROOT / "anneal/trusted/rustc-capture/src/tripwires.rs"
LIVE_PHASE0_TESTS = REPO_ROOT / "anneal/tests/rustc-capture/tests/phase0_tripwires.rs"
LIVE_CARGO_TOML = REPO_ROOT / "anneal/tests/rustc-capture/Cargo.toml"
_BUG_ID = "ITREE-REALBUG-deadbeefcafe"
_ACTIVE_ENTRY = (
    f'    PHASE0_TRIPWIRE! {{ bug_id: "{_BUG_ID}", '
    'issue: "https://github.com/google/zerocopy/issues/4415", owner: "anneal", '
    'added_date: "2026-11-28", scope: "Refuse buggy cast", rationale: "Contain", '
    'regression_test: "anneal/tests/rustc-capture/tests/phase0_bug.rs::repro_cast_bug", '
    "activation: TripwireActivation::Always, predicate: TripwirePredicate::AnyBody },\n"
)
_PHASE0_RUST_TEST = f'#[test]\nfn repro_cast_bug() {{ assert!("[PHASE0_TRIPWIRE:{_BUG_ID}] unsupported".contains("{_BUG_ID}")); }}\n'
_SLICE_RE = re.compile(
    r"pub(?:\(crate\))?\s+const\s+ACTIVE_PHASE0_TRIPWIRES\s*:\s*&\s*\[\s*Phase0Tripwire\s*\]\s*=\s*&\[.*?\];",
    re.DOTALL,
)
_FENCE_RE = re.compile(
    r"// === PHASE 0 MUTABLE REGISTRY START ===.*?// === PHASE 0 MUTABLE REGISTRY END ===",
    re.DOTALL,
)


def _git(repo: Path, *args: str) -> str:
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    return subprocess.run(["git", "-C", str(repo), *args], capture_output=True, text=True, check=True, env=env).stdout.strip()


def _wr(root: Path, rel: str, txt: str) -> Path:
    p = root / rel; p.parent.mkdir(parents=True, exist_ok=True); p.write_text(txt, encoding="utf-8"); return p


def _with_active_slice(tw_text: str, active_entry: str = "") -> str:
    body = f"\n{active_entry}" if active_entry else ""
    rep = f"pub(crate) const ACTIVE_PHASE0_TRIPWIRES: &[Phase0Tripwire] = &[{body}];"
    out, n = _SLICE_RE.subn(rep, tw_text, count=1)
    assert n == 1, "missing ACTIVE_PHASE0_TRIPWIRES"
    return out


def _with_mutable_fence(tw_text: str, active_entry: str = "", helpers: str = "") -> str:
    body = f"\n{active_entry}" if active_entry else ""
    h_block = f"{helpers.rstrip()}\n" if helpers.strip() else ""
    rep = (
        "// === PHASE 0 MUTABLE REGISTRY START ===\n"
        f"{h_block}"
        f"pub(crate) const ACTIVE_PHASE0_TRIPWIRES: &[Phase0Tripwire] = &[{body}];\n"
        "// === PHASE 0 MUTABLE REGISTRY END ==="
    )
    out, n = _FENCE_RE.subn(rep, tw_text, count=1)
    assert n == 1, "missing PHASE 0 MUTABLE REGISTRY fences"
    return out


def _init_mini_repo(root: Path, *, active_entry: str = "", simulated_live_entry: str = "", simulated_live_helpers: str = "", helpers: str = "") -> None:
    txt = LIVE_TRIPWIRES.read_text(encoding="utf-8")
    if simulated_live_entry or simulated_live_helpers:
        txt = _with_mutable_fence(txt, simulated_live_entry, simulated_live_helpers)
    _wr(root, "anneal/trusted/rustc-capture/src/tripwires.rs", _with_mutable_fence(txt, active_entry, helpers))
    _wr(root, "anneal/tests/rustc-capture/tests/phase0_tripwires.rs", LIVE_PHASE0_TESTS.read_text(encoding="utf-8"))
    _wr(root, "anneal/Cargo.toml", '[workspace]\nmembers = ["tests/rustc-capture"]\n')
    _wr(root, "anneal/tests/rustc-capture/Cargo.toml", LIVE_CARGO_TOML.read_text(encoding="utf-8"))
    _wr(root, "anneal/trusted/lean/Trusted/MirSemantics/Step.lean", "def okStep : Nat := 0\n")
    (root / "anneal/ci").mkdir(parents=True, exist_ok=True)


class CheckPhase0TripwiresTests(unittest.TestCase):
    def test_live_repo_passes_and_cli_runs_isolated(self) -> None:
        report = check_tree(REPO_ROOT)
        self.assertTrue(report.ok, report.errors)
        self.assertEqual(report.synthetic_selftest_tripwires, ("ITREE-DEMO-000000000001", "ITREE-DEMO_CRATE-000000000001"))
        proc = subprocess.run(
            [sys.executable, "-I", "-B", "./ci/check_phase0_tripwires.py", "--mode", "tree", "--json"],
            cwd=REPO_ROOT / "anneal", capture_output=True, text=True, check=True,
        )
        payload = json.loads(proc.stdout)
        self.assertTrue(payload["ok"] and payload["mode"] == "tree", payload)
        with tempfile.TemporaryDirectory() as tmp:
            sim_pred = "fn simulated_gate(_: &CrateFacts<'_>) -> bool { true }"
            sim_entry = _ACTIVE_ENTRY.replace("TripwirePredicate::AnyBody", "TripwirePredicate::Crate(simulated_gate)")
            _init_mini_repo(Path(tmp), simulated_live_entry=sim_entry, simulated_live_helpers=sim_pred)
            sim_rep = check_tree(Path(tmp), known_bugs_path=None)
            self.assertTrue(sim_rep.ok, sim_rep.errors)
            self.assertEqual(sim_rep.active_production_tripwires, ())
            self.assertEqual(sim_rep.synthetic_selftest_tripwires, ("ITREE-DEMO-000000000001", "ITREE-DEMO_CRATE-000000000001"))

    def test_rejects_raw_struct_disabled_cfg_stubs_and_unused_helpers(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); _init_mini_repo(root)
            tw = root / "anneal/trusted/rustc-capture/src/tripwires.rs"
            orig, fence = tw.read_text(encoding="utf-8"), "// === PHASE 0 MUTABLE REGISTRY START ==="
            cases = [
                (orig.replace(fence, "const DECOY: Phase0Tripwire = Phase0Tripwire {};\n" + fence), "raw Phase0Tripwire"),
                (orig.replace(fence, "type Alias = Phase0Tripwire;\n" + fence), "alias referencing Phase0Tripwire"),
                (orig.replace(fence, "use crate::tripwires::Phase0Tripwire as P;\n" + fence), "alias referencing Phase0Tripwire"),
                (_with_active_slice(orig, "    SYNTHETIC_DEMO_TRIPWIRE,\n"), "only PHASE0_TRIPWIRE! invocations"),
                (_with_mutable_fence(orig, "    Phase0Tripwire::hidden(),\n", "impl Phase0Tripwire { const fn hidden() -> Self { Self { bug_id: \"x\", issue: \"y\", owner: \"o\", added_date: \"2026-11-28\", scope: \"s\", rationale: \"r\", regression_test: \"t\", activation: TripwireActivation::Always, predicate: TripwirePredicate::AnyBody } } }"), "impl for Phase0Tripwire forbidden"),
                (_with_mutable_fence(orig, "    Phase0Tripwire::hidden(),\n", "impl Phase0Tripwire { const fn hidden() -> Self { Self { bug_id: \"x\", issue: \"y\", owner: \"o\", added_date: \"2026-11-28\", scope: \"s\", rationale: \"r\", regression_test: \"t\", activation: TripwireActivation::Always, predicate: TripwirePredicate::AnyBody } } }"), "raw Self struct literal"),
                (_with_mutable_fence(orig, "    wrap(),\n", "const fn wrap() -> Phase0Tripwire { SYNTHETIC_DEMO_TRIPWIRE }"), "only PHASE0_TRIPWIRE! invocations"),
                (orig + "\nconst AFTER: u8 = 0;\n", "production code after #[cfg(test)]"),
                (orig.replace(fence, "fn leftover_helper() -> bool { leftover_helper() }\n" + fence), "unreferenced helper `leftover_helper`"),
                (orig.replace(fence, "#[allow(dead_code)] fn attr_leftover() -> bool { true }\n" + fence), "unreferenced helper `attr_leftover`"),
                (orig.replace(fence, "#[allow(dead_code)] pub(crate) const fn attr_cfn() -> bool { true }\n" + fence), "unreferenced helper `attr_cfn`"),
                (orig.replace(fence, 'const unsafe fn unsafe_cfn() -> bool { true }\nconst extern "C" fn ext_cfn() -> bool { true }\n' + fence), "unreferenced helper `unsafe_cfn`"),
                (orig.replace(fence, 'const extern "C" fn ext_cfn() -> bool { true }\n' + fence), "unreferenced helper `ext_cfn`"),
                (orig.replace(fence, "static mut LEFTOVER_MUT: u8 = 0;\n" + fence), "unreferenced helper `LEFTOVER_MUT`"),
                (orig.replace(fence, '#[cfg(target_os = "windows")]\n' + fence), "forbidden in tripwires.rs"),
                (orig.replace(fence, fence + f'\n/// PHASE0_TRIPWIRE! {{ bug_id: "{_BUG_ID}" }}'), "commented-out tripwire stub"),
                (_with_active_slice(orig, _ACTIVE_ENTRY.replace("scope:", "bogus:")), "unexpected or invalid tripwire field 'bogus'"),
            ]
            for mutated, needle in cases:
                with self.subTest(needle=needle):
                    tw.write_text(mutated, encoding="utf-8")
                    self.assertIn(needle, " ".join(check_tree(root).errors))

    def test_validates_metadata_namespaces_and_rust_python_test_bindings(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); _init_mini_repo(root, active_entry=_ACTIVE_ENTRY)
            test_rs = _wr(root, "anneal/tests/rustc-capture/tests/phase0_bug.rs", _PHASE0_RUST_TEST)
            rep = check_tree(root)
            self.assertTrue(rep.ok and rep.active_production_tripwires == (_BUG_ID,), rep.errors)

            tw = root / "anneal/trusted/rustc-capture/src/tripwires.rs"
            tw_txt = tw.read_text(encoding="utf-8")
            tw.write_text(tw_txt.replace("https://github.com/google/zerocopy/issues/4415", "embargoed"), encoding="utf-8")
            self.assertIn("invalid issue", " ".join(check_tree(root).errors))
            tw.write_text(tw_txt, encoding="utf-8")

            for good_rs in (
                "#[test]\npub fn repro_cast_bug() {\n"
                f'    assert!("[PHASE0_TRIPWIRE:{_BUG_ID}] unsupported".contains("{_BUG_ID}"));\n}}\n',
                "#[test]\npub(crate) unsafe async fn repro_cast_bug() {\n"
                f'    assert!("[PHASE0_TRIPWIRE:{_BUG_ID}] unsupported".contains("{_BUG_ID}"));\n}}\n',
            ):
                with self.subTest(good_rs=good_rs[:36]):
                    test_rs.write_text(good_rs, encoding="utf-8")
                    self.assertTrue(check_tree(root).ok, check_tree(root).errors)

            for bad_rs, needle in [
                ("#[ignore]\n" + _PHASE0_RUST_TEST, "forbidden #[ignore]"),
                ("#[r#ignore]\n" + _PHASE0_RUST_TEST, "forbidden #[ignore]"),
                ("#[cfg(any())]\nmod off {\n" + _PHASE0_RUST_TEST + "}\n", "enclosed by #[cfg(any())]"),
                ("#[cfg(any())]\n#[test]\npub fn repro_cast_bug() { assert!(true); }\n", "enclosed by #[cfg(any())]"),
                ("#[cfg(any())]\npub fn generic_wrap<T: Copy, U: Eq>() {\n" + _PHASE0_RUST_TEST + "}\n", "enclosed by #[cfg(any())]"),
                (
                    '#[test]\nfn repro_cast_bug() {\n    #[cfg(any())] {\n'
                    f'        assert!("[PHASE0_TRIPWIRE:{_BUG_ID}] unsupported".contains("{_BUG_ID}"));\n'
                    "    }\n}\n",
                    "body contains conditional #[cfg(any())]",
                ),
                ("fn outer() {\n" + _PHASE0_RUST_TEST + "}\n", "non-mod block"),
                ("gone!(\n" + _PHASE0_RUST_TEST + ");\n", "enclosed by `(`"),
                (f'#[test]\nfn repro_cast_bug() {{ let _ = "{_BUG_ID} unsupported assert!(true)"; }}\n', "zero active assertions"),
            ]:
                with self.subTest(needle=needle):
                    test_rs.write_text(bad_rs, encoding="utf-8")
                    self.assertIn(needle, " ".join(check_tree(root).errors))

            test_rs.write_text(_PHASE0_RUST_TEST, encoding="utf-8")
            ws_toml = root / "anneal/Cargo.toml"
            ws_orig = ws_toml.read_text(encoding="utf-8")
            ws_toml.unlink()
            self.assertIn("missing or unreadable workspace manifest", " ".join(check_tree(root).errors))
            ws_toml.write_text(ws_orig, encoding="utf-8")

            cargo = root / "anneal/tests/rustc-capture/Cargo.toml"
            cargo_orig = cargo.read_text(encoding="utf-8")
            for bad_cargo, needle in [
                ('[package]\nname = "t"\nautotests = false\n', "not registered"),
                (cargo_orig + '\n[[test]]\nname = "alias"\npath = "./tests//phase0_bug.rs"\ntest = false\n', "test=false"),
                (cargo_orig + '\n[[test]]\nname = "phase0_bug"\nrequired-features = ["x"]\n', "required-features"),
                ("[broken", "invalid TOML"),
            ]:
                with self.subTest(needle=needle):
                    cargo.write_text(bad_cargo, encoding="utf-8")
                    self.assertIn(needle, " ".join(check_tree(root).errors))
            cargo.write_text(cargo_orig, encoding="utf-8")

            # Verify subdir `tests/<name>/main.rs` layout and CI config wiring.
            sub_entry = _ACTIVE_ENTRY.replace(
                "anneal/tests/rustc-capture/tests/phase0_bug.rs::repro_cast_bug",
                "anneal/tests/rustc-capture/tests/phase0_sub/main.rs::repro_cast_bug",
            )
            tw.write_text(_with_active_slice(tw_txt, sub_entry), encoding="utf-8")
            sub_main = _wr(root, "anneal/tests/rustc-capture/tests/phase0_sub/main.rs", _PHASE0_RUST_TEST)
            self.assertTrue(check_tree(root).ok, check_tree(root).errors)
            for bad_sub, needle in (
                (cargo_orig + '\n[[test]]\nname = "phase0_sub"\ntest = false\n', "test=false"),
                (cargo_orig + '\n[[test]]\nname = "phase0_sub"\nrequired-features = ["x"]\n', "required-features"),
                (cargo_orig + '\n[[test]]\nname = "phase0_sub"\npath = "tests/other.rs"\n', "not registered"),
            ):
                with self.subTest(sub_needle=needle):
                    cargo.write_text(bad_sub, encoding="utf-8")
                    self.assertIn(needle, " ".join(check_tree(root).errors))
            cargo.write_text(cargo_orig, encoding="utf-8")

            ci_toml = _wr(
                root, "ci/checks.toml",
                '[[checks]]\nid = "anneal-ws-test"\n'
                'inputs = [{ kind = "glob", include = ["anneal/**"], exclude = ["anneal/target/**"] }]\n'
                'command = ["./ci/run_anneal_check.sh", "ws-test"]\n',
            )
            run_sh = _wr(root, "anneal/ci/run_anneal_check.sh", "case \"$1\" in\n  ws-test)\n    cargo nextest run --workspace\n    ;;\nesac\n")
            self.assertTrue(check_tree(root).ok, check_tree(root).errors)
            ci_toml.write_text(ci_toml.read_text().replace("anneal/target/**", "anneal/tests/**"), encoding="utf-8")
            self.assertIn("omit or exclude", " ".join(check_tree(root).errors))
            ci_toml.unlink(); run_sh.unlink(); sub_main.unlink()
            tw.write_text(tw_txt, encoding="utf-8")

    def test_comment_tripwires_and_python_unittest_guards(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); _init_mini_repo(root)
            rt_meta = 'bug_id="RT-AUDIT-abcdef012345", issue="https://github.com/google/zerocopy/issues/4415", owner="sec", added_date="2026-11-28", scope="Guard", rationale="Contain", regression_test="anneal/ci/test_phase0_rt.py::test_rt"'
            step = _wr(root, "anneal/trusted/lean/Trusted/MirSemantics/Step.lean", f"/- ignore -- PHASE0_TRIPWIRE(bad) -/\n-- PHASE0_TRIPWIRE({rt_meta})\ndef okStep : Nat := 0\n")
            py_t = _wr(root, "anneal/ci/test_phase0_rt.py", 'import unittest\nclass T(unittest.TestCase):\n    def test_rt(self):\n        self.assertIn("RT-AUDIT-abcdef012345", "unsupported RT-AUDIT-abcdef012345")\n')
            self.assertIn("requires a Cargo", " ".join(check_tree(root).errors))

            step.write_text("def okStep : Nat := 0\n", encoding="utf-8")
            rs_tw = f"// PHASE0_TRIPWIRE(\n//   {rt_meta})\n"
            audit_rs = _wr(root, "anneal/trusted/audit/verify.rs", '#[cfg(target_os = "windows")]\nmod win {\n' + rs_tw + "}\n")
            self.assertIn("inside conditional", " ".join(check_tree(root).errors))
            for allowed_cfg in (
                '#[cfg(target_os = "linux")]\nmod lin {\n' + rs_tw + "}\n",
                '#[cfg(all(\n  target_os = "linux",\n  target_arch = "x86_64",\n))]\nmod lin64 {\n' + rs_tw + "}\n",
            ):
                audit_rs.write_text(allowed_cfg, encoding="utf-8")
                self.assertTrue(check_tree(root).ok, check_tree(root).errors)
            audit_rs.write_text(rs_tw, encoding="utf-8")
            self.assertTrue(check_tree(root).ok)

            # Stripping `#[cfg(test)]` fields preserves later impl items.
            stage_like = (
                "struct Checker {\n"
                "    #[cfg(test)]\n    exp: Option<String>,\n"
                "    #[cfg(test)]\n    map: std::collections::BTreeMap<String, Vec<u8>>,\n"
                "    ok_field: u32,\n"
                "}\n"
                "impl Drop for Checker { fn drop(&mut self) {\n"
                "    // PHASE0_TRIPWIRE(bad_after_cfg_field)\n"
                "} }\n"
            )
            audit_rs.write_text(stage_like, encoding="utf-8")
            self.assertIn("malformed field entry 'bad_after_cfg_field'", " ".join(check_tree(root).errors))

            # Field or match-arm cfgs must not bleed into later items.
            field_and_arm = (
                "struct Holder {\n"
                '    #[cfg(target_os = "windows")]\n    win_only: Option<String>,\n'
                "}\n"
                f"// PHASE0_TRIPWIRE(\n//   {rt_meta})\n"
                "fn check_match(x: i32) -> bool { match x {\n"
                '    #[cfg(target_os = "windows")]\n    0 => x < 1,\n'
                "    _ => false,\n} }\n"
                f"// PHASE0_TRIPWIRE(\n//   {rt_meta})\n"
            )
            audit_rs.write_text(field_and_arm, encoding="utf-8")
            self.assertTrue(check_tree(root).ok, check_tree(root).errors)

            # Control-flow cfgs stop at their closing brace without bleed.
            cfg_if_test = (
                "fn run(opt: Option<i32>) {\n"
                "    #[cfg(test)]\n    if let Some(v) = opt {\n        let _ = v;\n"
                "    } else {\n        let _ = 0;\n    }\n"
                "    // PHASE0_TRIPWIRE(bad_after_cfg_if)\n}\n"
            )
            audit_rs.write_text(cfg_if_test, encoding="utf-8")
            self.assertIn("malformed field entry 'bad_after_cfg_if'", " ".join(check_tree(root).errors))

            live_cfgs = (
                "fn run_live(a: i32, b: i32, opt: Option<Pat>, xs: &[Pat]) -> Result<(), ()> {\n"
                '    #[cfg(not(target_os = "linux"))]\n'
                "    if a > 0 && b > 0 {\n        match a { 0 => {} _ => {} }\n    }\n"
                f"    // PHASE0_TRIPWIRE(\n    //   {rt_meta})\n"
                '    #[cfg(not(unix))]\n'
                "    if let Some(Pat { x }) = opt\n        && x > 0\n    {\n        return Err(());\n    }\n"
                f"    // PHASE0_TRIPWIRE(\n    //   {rt_meta})\n"
                '    #[cfg(not(feature = "setup"))]\n'
                "    if a < b { let _ = 1; } else if b > a { let _ = 2; }\n"
                '    #[cfg(target_os = "windows")]\n'
                "    for Pat { x } in xs { let _ = x; }\n"
                '    #[cfg(target_os = "windows")]\n'
                "    'lbl: loop { break 'lbl; }\n"
                '    #[cfg(target_os = "windows")]\n'
                "    unsafe { let _ = a; }\n"
                f"    // PHASE0_TRIPWIRE(\n    //   {rt_meta})\n"
                "    Ok(())\n}\n"
            )
            audit_rs.write_text(live_cfgs, encoding="utf-8")
            self.assertTrue(check_tree(root).ok, check_tree(root).errors)

            inside_if = (
                "fn bad(opt: Option<Pat>) {\n"
                '    #[cfg(target_os = "windows")]\n'
                f"    if let Some(Pat {{ x }}) = opt {{\n        // PHASE0_TRIPWIRE(\n        //   {rt_meta})\n    }}\n}}\n"
            )
            audit_rs.write_text(inside_if, encoding="utf-8")
            self.assertIn("inside conditional", " ".join(check_tree(root).errors))
            audit_rs.write_text(rs_tw, encoding="utf-8")

            helper_meta = rt_meta.replace("::test_rt", "::helper_not_executed")
            audit_rs.write_text(f"// PHASE0_TRIPWIRE(\n//   {helper_meta})\n", encoding="utf-8")
            py_t.write_text('import unittest\nclass T(unittest.TestCase):\n    def helper_not_executed(self):\n        self.assertIn("RT-AUDIT-abcdef012345", "unsupported")\n', encoding="utf-8")
            self.assertIn("must start with `test`", " ".join(check_tree(root).errors))
            audit_rs.write_text(rs_tw, encoding="utf-8")

            for bad_py, needle in [
                ("import unittest\nclass T(unittest.TestCase):\n    @unittest.skip('x')\n    def test_rt(self): self.assertTrue(True)\n", "skip/expectedFailure"),
                ("import unittest\nclass T(unittest.TestCase):\n    @unittest.expectedFailure\n    def test_rt(self): self.assertTrue(False)\n", "skip/expectedFailure"),
                ("import unittest\nclass T(unittest.TestCase):\n    def setUp(self): self.skipTest('x')\n    def test_rt(self): self.assertTrue(True)\n", "calls skip/SkipTest"),
                ("import unittest\nclass T(unittest.TestCase):\n    __unittest_skip__ = True\n    def test_rt(self): self.assertTrue(True)\n", "__unittest_skip__"),
                ("import unittest\nclass T(unittest.TestCase):\n    def test_rt(self): self.assertIn('RT-AUDIT-abcdef012345', 'unsupported')\ndel T\n", "deleted after definition"),
                ("import unittest\nclass T(unittest.TestCase):\n    def test_rt(self): self.assertIn('RT-AUDIT-abcdef012345', 'unsupported')\nT = None\n", "reassigned or shadowed"),
                ("import unittest\ndef load_tests(l, t, p): return unittest.TestSuite()\nclass T(unittest.TestCase):\n    def test_rt(self): self.assertIn('RT-AUDIT-abcdef012345', 'unsupported')\n", "load_tests"),
                ("import unittest\ndef setUpModule(): raise unittest.SkipTest('x')\nclass T(unittest.TestCase):\n    def test_rt(self): self.assertIn('RT-AUDIT-abcdef012345', 'unsupported')\n", "setUpModule"),
                ("import unittest\nraise unittest.SkipTest('top')\nclass T(unittest.TestCase):\n    def test_rt(self): self.assertIn('RT-AUDIT-abcdef012345', 'unsupported')\n", "skip/SkipTest"),
                ("import unittest\nclass T(unittest.TestCase):\n    def test_rt(self): self.assertIn('RT-AUDIT-abcdef012345', 'unsupported')\n    test_rt = None\n", "overwritten or deleted"),
                ("import unittest\nclass T(unittest.TestCase):\n    if True:\n        __unittest_skip__ = True\n    def test_rt(self): self.assertIn('RT-AUDIT-abcdef012345', 'unsupported')\n", "__unittest_skip__"),
                ("import unittest\nclass T(unittest.TestCase):\n    if True:\n        def setUp(self): self.skipTest('x')\n    def test_rt(self): self.assertIn('RT-AUDIT-abcdef012345', 'unsupported')\n", "calls skip/SkipTest"),
                ("import unittest\nclass T(unittest.TestCase):\n    if True:\n        @unittest.skip('x')\n        def test_rt(self): self.assertTrue(True)\n", "conditionally defined"),
                ("import unittest\nclass T(unittest.TestCase):\n    def test_rt(self): self.assertIn('RT-AUDIT-abcdef012345', 'unsupported')\n    if True:\n        del test_rt\n", "overwritten or deleted"),
                ("import unittest\nclass T(unittest.TestCase):\n    def test_rt(self):\n        # unsupported\n        self.assertIn('RT-AUDIT-abcdef012345', 'RT-AUDIT-abcdef012345')\n", "capture/audit refusal"),
            ]:
                with self.subTest(needle=needle):
                    py_t.write_text(bad_py, encoding="utf-8")
                    self.assertIn(needle, " ".join(check_tree(root).errors))

            # Clean Phase-1 cleanup accepts Python tests without --base/layer.
            audit_rs.write_text("pub fn ok() {}\n", encoding="utf-8")
            py_t.write_text('import unittest\nclass T(unittest.TestCase):\n    def test_rt(self): self.assertEqual(1, 1)\n', encoding="utf-8")
            py_p1 = check_phase1_cleanup(
                root, resolved_bugs=["RT-AUDIT-abcdef012345"],
                test_refs={"RT-AUDIT-abcdef012345": "anneal/ci/test_phase0_rt.py::test_rt"},
            )
            self.assertTrue(py_p1.ok, py_p1.errors)
            kb_sc = _wr(root, "kb_sc.jsonl", '{"bug_id":"RT-AUDIT-abcdef012345","status":"fixed","layer":"static_capture","regression_test":"anneal/ci/test_phase0_rt.py::test_rt"}\n')
            self.assertIn("requires a Cargo", " ".join(check_phase1_cleanup(root, known_bugs_path=kb_sc).errors))

    def test_known_bugs_handles_json_and_single_record_jsonl(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); _init_mini_repo(root)
            kb = _wr(root, "kb.jsonl", f'{{"bug_id":"{_BUG_ID}","status":"mitigated_phase0"}}\n')
            recs, errs = load_known_bugs(kb)
            self.assertTrue(errs == [] and len(recs) == 1)
            rep = check_tree(root, known_bugs_path=kb, strict_mitigated_link=True)
            self.assertTrue(not rep.ok and "lacks active tripwire" in " ".join(rep.errors))

    def test_phase0_diff_and_phase1_cleanup_and_symlink_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); _init_mini_repo(root)
            _git(root, "init"); _git(root, "config", "user.email", "t@e.com"); _git(root, "config", "user.name", "T")
            _git(root, "add", "-A"); _git(root, "commit", "-m", "base")
            base_sha = _git(root, "rev-parse", "HEAD")

            sym = root / "anneal/trusted/bad.rs"; os.symlink("/etc/passwd", sym)
            self.assertIn("symlink", FilesystemRepoView(root).is_regular_file("anneal/trusted/bad.rs")[1] or "")
            sym.unlink()

            tw = root / "anneal/trusted/rustc-capture/src/tripwires.rs"
            tw_base = tw.read_text(encoding="utf-8")
            tw.write_text(_with_active_slice(tw_base, _ACTIVE_ENTRY), encoding="utf-8")
            test_rs = _wr(root, "anneal/tests/rustc-capture/tests/phase0_bug.rs", _PHASE0_RUST_TEST)
            p0_rep = check_phase0_diff(root, base=base_sha)
            self.assertTrue(p0_rep.ok and p0_rep.isolated_tripwire_surface, p0_rep.errors)
            _git(root, "add", "-A"); _git(root, "commit", "-m", "phase0")
            p0_sha = _git(root, "rev-parse", "HEAD")

            # Moving a trusted file into a phase0 test path must still fail.
            step = root / "anneal/trusted/lean/Trusted/MirSemantics/Step.lean"
            step.rename(root / "anneal/tests/rustc-capture/tests/phase0_rename.rs")
            self.assertFalse(check_phase0_diff(root, base=p0_sha).ok)
            (root / "anneal/tests/rustc-capture/tests/phase0_rename.rs").rename(step)

            # Deleting entries, editing predicates, or changing helpers fails.
            tw.write_text(tw_base, encoding="utf-8")
            self.assertIn("delete active tripwires", " ".join(check_phase0_diff(root, base=p0_sha).errors))
            second_id = "ITREE-OTHER-0123456789ab"
            second_entry = (
                f'    PHASE0_TRIPWIRE! {{ bug_id: "{second_id}", '
                'issue: "https://github.com/google/zerocopy/issues/4415", owner: "anneal", '
                'added_date: "2026-11-28", scope: "Sub", rationale: "Contain", '
                'regression_test: "anneal/tests/rustc-capture/tests/phase0_sub/main.rs::repro_sub", '
                "activation: TripwireActivation::Always, predicate: TripwirePredicate::AnyBody },\n"
            )
            _wr(root, "anneal/tests/rustc-capture/tests/phase0_sub/main.rs", f'#[test]\nfn repro_sub() {{ assert!("[PHASE0_TRIPWIRE:{second_id}] unsupported".contains("{second_id}")); }}\n')
            mut_pred = _ACTIVE_ENTRY.replace("TripwirePredicate::AnyBody", "TripwirePredicate::Crate(ok_helper)")
            tw.write_text(_with_mutable_fence(tw_base, mut_pred + second_entry, "fn ok_helper(_: &CrateFacts<'_>) -> bool { true }"), encoding="utf-8")
            self.assertIn("modify existing active tripwire", " ".join(check_phase0_diff(root, base=p0_sha).errors))

            # Cleanly adding a second rule + subdir tests/<name>/main.rs passes.
            tw.write_text(_with_mutable_fence(tw_base, _ACTIVE_ENTRY + second_entry, ""), encoding="utf-8")
            sub_diff_rep = check_phase0_diff(root, base=p0_sha)
            self.assertTrue(sub_diff_rep.ok and sub_diff_rep.isolated_tripwire_surface, sub_diff_rep.errors)

            # Mutating an existing mutable-fence helper fails against its base.
            tw.write_text(_with_mutable_fence(tw_base, mut_pred, "fn ok_helper(_: &CrateFacts<'_>) -> bool { true }"), encoding="utf-8")
            _git(root, "add", "-A"); _git(root, "commit", "-m", "with-helper")
            helper_sha = _git(root, "rev-parse", "HEAD")
            tw.write_text(_with_mutable_fence(tw_base, mut_pred + second_entry, "fn ok_helper(_: &CrateFacts<'_>) -> bool { false }"), encoding="utf-8")
            self.assertIn("modify existing fence helper", " ".join(check_phase0_diff(root, base=helper_sha).errors))
            _git(root, "checkout", "--force", p0_sha)

            step_orig = step.read_text(encoding="utf-8")
            mir_meta = (
                'bug_id="RT-MIR-abcdef012345", '
                'issue="https://github.com/google/zerocopy/issues/4415", '
                'owner="o", added_date="2026-11-28", scope="s", rationale="r", '
                'regression_test="anneal/tests/rustc-capture/tests/phase0_mir.rs::repro_mir"'
            )
            mir_rs = _wr(root, "anneal/tests/rustc-capture/tests/phase0_mir.rs", '#[test]\nfn repro_mir() { assert!("[PHASE0_TRIPWIRE:RT-MIR-abcdef012345] unsupported".contains("RT-MIR-abcdef012345")); }\n')
            step.write_text(f"-- PHASE0_TRIPWIRE({mir_meta})\ndef okStep : Nat := 0\n", encoding="utf-8")
            self.assertFalse(check_phase0_diff(root, base=p0_sha).ok)
            fb_rep = check_phase0_diff(root, base=p0_sha, allow_runtime_semantics_fallback=True)
            self.assertTrue(fb_rep.ok and fb_rep.requires_full_semantic_review, fb_rep.errors)

            # Unannotated second MirSemantics file alongside annotated A fails.
            step_b = _wr(root, "anneal/trusted/lean/Trusted/MirSemantics/Extra.lean", "def extra : Nat := 1\n")
            self.assertIn("annotation in", " ".join(check_phase0_diff(root, base=p0_sha, allow_runtime_semantics_fallback=True).errors))

            # Multi-file Runbook B under one shared bug_id passes tree + diff.
            step_b.write_text(f"-- PHASE0_TRIPWIRE({mir_meta})\ndef extra : Nat := 1\n", encoding="utf-8")
            two_file_rep = check_phase0_diff(root, base=p0_sha, allow_runtime_semantics_fallback=True)
            self.assertTrue(two_file_rep.ok and two_file_rep.requires_full_semantic_review, two_file_rep.errors)
            self.assertEqual(two_file_rep.active_production_tripwires, (_BUG_ID, "RT-MIR-abcdef012345"))

            # Conflicting metadata on a repeated bug_id fails closed.
            bad_mir_meta = mir_meta.replace('scope="s"', 'scope="other"')
            step_b.write_text(f"-- PHASE0_TRIPWIRE({bad_mir_meta})\ndef extra : Nat := 1\n", encoding="utf-8")
            self.assertIn("conflicting metadata", " ".join(check_tree(root).errors))
            step_b.unlink()

            # Pre-existing base annotation does not waive new edits.
            _git(root, "add", "-A"); _git(root, "commit", "-m", "mir-base")
            mir_base_sha = _git(root, "rev-parse", "HEAD")
            step.write_text(f"-- PHASE0_TRIPWIRE({mir_meta})\ndef okStep : Nat := 1\n", encoding="utf-8")
            self.assertIn("annotation in", " ".join(check_phase0_diff(root, base=mir_base_sha, allow_runtime_semantics_fallback=True).errors))
            step.write_text(f"-- PHASE0_TRIPWIRE({mir_meta})\ndef okStep : Nat := 0\n", encoding="utf-8")
            step_b = _wr(root, "anneal/trusted/lean/Trusted/MirSemantics/Extra.lean", "def extra : Nat := 1\n")
            self.assertIn("annotation in", " ".join(check_phase0_diff(root, base=mir_base_sha, allow_runtime_semantics_fallback=True).errors))
            step_b.unlink()

            # Unbound tests, symlinks, and CI Python paths fail phase0-diff.
            _git(root, "checkout", "--force", p0_sha)
            unbound_rs = _wr(root, "anneal/tests/rustc-capture/tests/phase0_unbound.rs", "#[test]\nfn f() { assert!(true); }\n")
            ub_rep = check_phase0_diff(root, base=p0_sha)
            self.assertTrue(not ub_rep.ok and not ub_rep.isolated_tripwire_surface)
            self.assertIn("unbound test file", " ".join(ub_rep.errors))
            unbound_rs.unlink()

            sym_p0 = root / "anneal/tests/rustc-capture/tests/phase0_sym.rs"
            os.symlink("/etc/passwd", sym_p0)
            sym_rep = check_phase0_diff(root, base=p0_sha)
            self.assertTrue(not sym_rep.ok and not sym_rep.isolated_tripwire_surface)
            sym_p0.unlink()

            ci_py = _wr(root, "anneal/ci/test_phase0_x.py", "import unittest\n")
            py_diff_rep = check_phase0_diff(root, base=p0_sha)
            self.assertTrue(not py_diff_rep.ok and not py_diff_rep.isolated_tripwire_surface)
            self.assertIn("forbids non-tripwire file edits", " ".join(py_diff_rep.errors))
            ci_py.unlink()

            step.write_text(step_orig, encoding="utf-8")
            _git(root, "checkout", "-b", "phase1-unrelated", base_sha)
            for unflipped_rs, needle in (
                (f'#[test]\nfn repro_cast_bug() {{ assert!("[PHASE0_TRIPWIRE:{_BUG_ID}]".contains("{_BUG_ID}")); }}\n', "still asserts"),
                ('#[test]\nfn repro_cast_bug() { assert_eq!(status, "unsupported"); }\n', "unsupported refusal"),
                ('#[test]\nfn repro_cast_bug() {\n    assert_eq!(\n        status,\n        "unsupported",\n    );\n}\n', "unsupported refusal"),
                ('#[test]\nfn repro_cast_bug() { let _ = FaultKind::Unsupported; assert!(true); }\n', "unsupported refusal"),
                ('#[test]\nfn repro_cast_bug() { assert!("StepResult.fault .unsupported".contains("fault")); }\n', "unsupported refusal"),
                ('#[test]\nfn repro_cast_bug() { assert!("FaultKind.unsupported".contains("Fault")); }\n', "unsupported refusal"),
            ):
                with self.subTest(unflipped_needle=needle):
                    test_rs.write_text(unflipped_rs, encoding="utf-8")
                    _git(root, "add", "-A"); _git(root, "commit", "-m", "unflipped")
                    self.assertIn(needle, " ".join(check_phase1_cleanup(root, base=p0_sha, head="HEAD").errors))

            test_rs.write_text('#[test]\nfn repro_cast_bug() { assert_ne!(1, 2); assert_ne!("ok", "unsupported"); }\n', encoding="utf-8")
            _git(root, "add", "-A"); _git(root, "commit", "-m", "phase1")
            self.assertTrue(check_phase1_cleanup(root, base=p0_sha, head="HEAD").ok)
            self.assertIn("invalid regression_test", " ".join(check_phase1_cleanup(root, resolved_bugs=[_BUG_ID], test_refs={_BUG_ID: "malformed"}).errors))

            bad_ref_tree = check_tree(root, rev="nonexistent-ref-xyz")
            self.assertTrue(not bad_ref_tree.ok and bad_ref_tree.errors)
            bad_ref_p1 = check_phase1_cleanup(root, base=p0_sha, head="nonexistent-ref-xyz")
            self.assertTrue(not bad_ref_p1.ok and bad_ref_p1.errors)

            tw.write_text(tw_base + f"\n// {_BUG_ID}\n", encoding="utf-8")
            self.assertIn("residual reference", " ".join(check_phase1_cleanup(root, base=p0_sha).errors))
            tw.write_text(tw_base, encoding="utf-8")


if __name__ == "__main__":
    unittest.main()
