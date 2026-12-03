# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for ci/scripts/anneal_pin.py, Anneal CI pin, Dockerfile, and workflows."""

from __future__ import annotations

import hashlib
import importlib.util
import io
import json
from pathlib import Path
import re
import sys
import tarfile
import tempfile
import tomllib
import unittest
from unittest import mock


REPO_ROOT = Path(__file__).resolve().parent.parent
PIN_PATH = REPO_ROOT / "ci" / "pins" / "anneal-pin.toml"
CHECKS_TOML = REPO_ROOT / "ci" / "checks.toml"
DOCKER_DIR = REPO_ROOT / "ci" / "docker"
ROLL_WORKFLOW = REPO_ROOT / ".github" / "workflows" / "roll-anneal-pin.yml"
CANARY_WORKFLOW = REPO_ROOT / ".github" / "workflows" / "anneal-head-canary.yml"

DOCKERFILE_INSTRUCTIONS = frozenset({
    "ADD", "ARG", "CMD", "COPY", "ENTRYPOINT", "ENV", "EXPOSE", "FROM",
    "HEALTHCHECK", "LABEL", "MAINTAINER", "ONBUILD", "RUN", "SHELL",
    "STOPSIGNAL", "USER", "VOLUME", "WORKDIR",
})


def _load_mod():
    spec = importlib.util.spec_from_file_location(
        "anneal_pin", REPO_ROOT / "ci" / "scripts" / "anneal_pin.py"
    )
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


MOD = _load_mod()


def _parse_dockerfile_instructions(text: str) -> list[tuple[int, str]]:
    """Parse Dockerfile logical instructions following BuildKit line-continuation rules."""
    instructions: list[tuple[int, str]] = []
    continuing = False
    for lineno, raw in enumerate(text.splitlines(), start=1):
        stripped = raw.strip()
        if not continuing:
            if not stripped or stripped.startswith("#"):
                continue
            keyword = stripped.split(None, 1)[0].upper()
            instructions.append((lineno, keyword))
            continuing = raw.rstrip().endswith("\\")
        else:
            if stripped.startswith("#"):
                continue
            continuing = raw.rstrip().endswith("\\")
    return instructions


def _make_crate_tarball(version: str, toolchain_url: str, toolchain_sha256: str) -> bytes:
    buf = io.BytesIO()
    cargo_toml = (
        '[package]\n'
        'name = "cargo-anneal"\n'
        f'version = "{version}"\n'
        '[[package.metadata.exocrate]]\n'
        'os = "linux"\n'
        'arch = "x86_64"\n'
        f'sha256 = "{toolchain_sha256}"\n'
        f'url = "{toolchain_url}"\n'
    ).encode("utf-8")
    with tarfile.open(fileobj=buf, mode="w:gz") as tf:
        info = tarfile.TarInfo(name=f"cargo-anneal-{version}/Cargo.toml")
        info.size = len(cargo_toml)
        tf.addfile(info, io.BytesIO(cargo_toml))
    return buf.getvalue()


class _FakeResponse:
    def __init__(self, payload: bytes, headers: dict[str, str] | None = None) -> None:
        self._buf = io.BytesIO(payload)
        self.headers = headers or {}

    def read(self, size: int = -1) -> bytes:
        return self._buf.read(size)

    def __enter__(self) -> _FakeResponse:
        return self

    def __exit__(self, *_exc) -> None:
        return None


def _valid_pin_dict() -> dict[str, str]:
    tc_sha = "4f6a2996db53b8dd" + ("a" * 48)
    return {
        "version": "0.2.0-alpha.15",
        "release-tag": "anneal-v0.2.0-alpha.15",
        "crate-sha256": "b" * 64,
        "toolchain-tag": "anneal-toolchain-73de4b1f8979-4f6a2996db53b8dd",
        "toolchain-asset": "anneal-toolchain-linux-x86_64.tar.zst",
        "toolchain-sha256": tc_sha,
    }


def _valid_pin_toml_text() -> str:
    d = _valid_pin_dict()
    return (
        "# Copyright 2026 The Fuchsia Authors\n"
        "# Fixture pin file.\n\n"
        f'version = "{d["version"]}"\n'
        f'release-tag = "{d["release-tag"]}"\n'
        f'crate-sha256 = "{d["crate-sha256"]}"\n'
        f'toolchain-tag = "{d["toolchain-tag"]}"\n'
        f'toolchain-asset = "{d["toolchain-asset"]}"\n'
        f'toolchain-sha256 = "{d["toolchain-sha256"]}"\n'
    )


class PinValidationTests(unittest.TestCase):
    def test_live_pin_file_is_valid(self) -> None:
        pin = MOD.load_pin(PIN_PATH)
        self.assertEqual(pin.release_tag, f"anneal-v{pin.version}")
        self.assertTrue(pin.toolchain_tag.endswith(f"-{pin.toolchain_sha256[:16]}"))
        self.assertFalse((REPO_ROOT / "anneal.toml").exists())
        self.assertFalse((REPO_ROOT / "ci" / "anneal.toml").exists())

    def test_rejects_extra_or_unstable_keys(self) -> None:
        data = _valid_pin_dict()
        data["unstable"] = {"features": ["foo"]}  # type: ignore[assignment]
        with self.assertRaises(MOD.PinError):
            MOD.validate_pin_data(data)

    def test_rejects_mismatched_release_tag(self) -> None:
        data = _valid_pin_dict()
        data["release-tag"] = "anneal-v0.2.0-alpha.16"
        with self.assertRaises(MOD.PinError):
            MOD.validate_pin_data(data)

    def test_rejects_mismatched_toolchain_tag_prefix(self) -> None:
        data = _valid_pin_dict()
        data["toolchain-sha256"] = "c" * 64
        with self.assertRaises(MOD.PinError):
            MOD.validate_pin_data(data)

    def test_rejects_zero_sha256(self) -> None:
        data = _valid_pin_dict()
        data["crate-sha256"] = "0" * 64
        with self.assertRaises(MOD.PinError):
            MOD.validate_pin_data(data)

    def test_semver_ordering(self) -> None:
        ordered = [
            "0.2.0-alpha.2",
            "0.2.0-alpha.10",
            "0.2.0-alpha.15",
            "0.2.0-alpha.16",
            "0.2.0-beta.1",
            "0.2.0",
            "0.2.1-alpha.1",
            "0.2.1",
            "0.3.0-alpha.1",
        ]
        keys = [MOD.parse_semver(v) for v in ordered]
        self.assertEqual(keys, sorted(keys))
        self.assertEqual(len(set(keys)), len(keys))


class DownloadAndRollTests(unittest.TestCase):
    def test_download_sha256_pass_fail_closed_and_https_only(self) -> None:
        payload = b"anneal-toolchain-bytes"
        sha = hashlib.sha256(payload).hexdigest()
        opener = lambda req, timeout: _FakeResponse(payload)
        with tempfile.TemporaryDirectory() as tmp:
            dst = Path(tmp) / "archive.tar.zst"
            MOD.download_and_verify_sha256(
                "https://example.invalid/archive.tar.zst",
                sha,
                dst,
                opener=opener,
            )
            self.assertEqual(dst.read_bytes(), payload)

            bad_dst = Path(tmp) / "bad.tar.zst"
            with self.assertRaises(MOD.PinError):
                MOD.download_and_verify_sha256(
                    "https://example.invalid/archive.tar.zst",
                    "f" * 64,
                    bad_dst,
                    opener=opener,
                )
            self.assertFalse(bad_dst.exists())
            self.assertFalse(bad_dst.with_suffix(".zst.part").exists())

            with self.assertRaises(MOD.PinError):
                MOD.download_and_verify_sha256(
                    "http://example.invalid/archive.tar.zst",
                    sha,
                    bad_dst,
                    opener=opener,
                )

    def test_corrupt_crate_tarball_raises_pin_error(self) -> None:
        with self.assertRaises(MOD.PinError):
            MOD.extract_exocrate_linux_x86_64(b"not-a-tarball", "0.2.0-alpha.15")

    def test_resolve_latest_pin_with_pagination_and_apply_pin(self) -> None:
        tc_sha = "1234567890abcdef" + ("9" * 48)
        tc_tag = "anneal-toolchain-abcdef012345-1234567890abcdef"
        tc_asset = "anneal-toolchain-linux-x86_64.tar.zst"
        tc_url = f"https://github.com/google/anneal/releases/download/{tc_tag}/{tc_asset}"
        crate_bytes = _make_crate_tarball("0.2.0-alpha.16", tc_url, tc_sha)
        crate_sha = hashlib.sha256(crate_bytes).hexdigest()

        page1_url = f"{MOD.ANNEAL_RELEASES_API}?per_page=100"
        page2_url = f"{MOD.ANNEAL_RELEASES_API}?per_page=100&page=2"
        page1_json = json.dumps(
            [
                {"tag_name": "anneal-v0.2.0-alpha.99", "draft": True},
                {"tag_name": tc_tag, "draft": False},
                {"tag_name": "anneal-v0.2.0-alpha.15", "draft": False},
            ]
        ).encode("utf-8")
        page2_json = json.dumps(
            [
                {"tag_name": "anneal-v0.2.0-alpha.16", "draft": False},
            ]
        ).encode("utf-8")
        index_bytes = (
            json.dumps({"vers": "0.2.0-alpha.15", "cksum": "b" * 64, "yanked": False})
            + "\n"
            + json.dumps({"vers": "0.2.0-alpha.16", "cksum": crate_sha, "yanked": False})
            + "\n"
        ).encode("utf-8")
        tc_release_json = json.dumps(
            {
                "tag_name": tc_tag,
                "draft": False,
                "assets": [
                    {
                        "name": tc_asset,
                        "state": "uploaded",
                        "digest": f"sha256:{tc_sha}",
                    }
                ],
            }
        ).encode("utf-8")

        routes: dict[str, tuple[bytes, dict[str, str]]] = {
            page1_url: (page1_json, {"Link": f'<{page2_url}>; rel="next"'}),
            page2_url: (page2_json, {}),
            MOD.CRATES_INDEX_URL: (index_bytes, {}),
            MOD.CRATES_DOWNLOAD_TEMPLATE.format(version="0.2.0-alpha.16"): (crate_bytes, {}),
            f"{MOD.ANNEAL_RELEASES_API}/tags/{tc_tag}": (tc_release_json, {}),
        }

        def fake_opener(req, _timeout):
            if req.full_url not in routes:
                raise AssertionError(f"unexpected URL: {req.full_url}")
            body, headers = routes[req.full_url]
            return _FakeResponse(body, headers=headers)

        resolved = MOD.resolve_latest_pin(opener=fake_opener)
        self.assertEqual(resolved.version, "0.2.0-alpha.16")
        self.assertEqual(resolved.crate_sha256, crate_sha)
        self.assertEqual(resolved.toolchain_sha256, tc_sha)

        with tempfile.TemporaryDirectory() as tmp:
            pin_copy = Path(tmp) / "anneal-pin.toml"
            pin_copy.write_text(_valid_pin_toml_text(), encoding="utf-8")
            rc = MOD.main(
                [
                    "apply-pin",
                    "--pin",
                    str(pin_copy),
                    "--version",
                    resolved.version,
                    "--release-tag",
                    resolved.release_tag,
                    "--crate-sha256",
                    resolved.crate_sha256,
                    "--toolchain-tag",
                    resolved.toolchain_tag,
                    "--toolchain-asset",
                    resolved.toolchain_asset,
                    "--toolchain-sha256",
                    resolved.toolchain_sha256,
                ]
            )
            self.assertEqual(rc, 0)
            self.assertIn("# Copyright 2026 The Fuchsia Authors", pin_copy.read_text(encoding="utf-8"))
            self.assertEqual(MOD.load_pin(pin_copy), resolved)

    def test_roll_rejects_mismatched_release_asset_digest(self) -> None:
        tc_sha = "1234567890abcdef" + ("9" * 48)
        tc_tag = "anneal-toolchain-abcdef012345-1234567890abcdef"
        tc_asset = "anneal-toolchain-linux-x86_64.tar.zst"
        tc_url = f"https://github.com/google/anneal/releases/download/{tc_tag}/{tc_asset}"
        crate_bytes = _make_crate_tarball("0.2.0-alpha.16", tc_url, tc_sha)
        crate_sha = hashlib.sha256(crate_bytes).hexdigest()

        routes = {
            f"{MOD.ANNEAL_RELEASES_API}?per_page=100": json.dumps(
                [{"tag_name": "anneal-v0.2.0-alpha.16", "draft": False}]
            ).encode("utf-8"),
            MOD.CRATES_INDEX_URL: (
                json.dumps({"vers": "0.2.0-alpha.16", "cksum": crate_sha, "yanked": False})
                + "\n"
            ).encode("utf-8"),
            MOD.CRATES_DOWNLOAD_TEMPLATE.format(version="0.2.0-alpha.16"): crate_bytes,
            f"{MOD.ANNEAL_RELEASES_API}/tags/{tc_tag}": json.dumps(
                {
                    "tag_name": tc_tag,
                    "draft": False,
                    "assets": [
                        {
                            "name": tc_asset,
                            "state": "uploaded",
                            "digest": "sha256:" + ("0" * 64),
                        }
                    ],
                }
            ).encode("utf-8"),
        }

        with self.assertRaises(MOD.PinError):
            MOD.resolve_latest_pin(opener=lambda req, _t: _FakeResponse(routes[req.full_url]))

    def test_fetch_all_releases_fails_closed_on_pagination_overflow(self) -> None:
        def infinite_opener(req, _timeout):
            next_url = f"{MOD.ANNEAL_RELEASES_API}?per_page=100&page=99"
            return _FakeResponse(b"[]", headers={"Link": f'<{next_url}>; rel="next"'})

        with self.assertRaises(MOD.PinError):
            MOD._fetch_all_releases(opener=infinite_opener)

    def test_resolve_latest_pin_rejects_null_assets_as_pin_error(self) -> None:
        tc_sha = "1234567890abcdef" + ("9" * 48)
        tc_tag = "anneal-toolchain-abcdef012345-1234567890abcdef"
        tc_asset = "anneal-toolchain-linux-x86_64.tar.zst"
        tc_url = f"https://github.com/google/anneal/releases/download/{tc_tag}/{tc_asset}"
        crate_bytes = _make_crate_tarball("0.2.0-alpha.16", tc_url, tc_sha)
        crate_sha = hashlib.sha256(crate_bytes).hexdigest()

        routes = {
            f"{MOD.ANNEAL_RELEASES_API}?per_page=100": json.dumps(
                [{"tag_name": "anneal-v0.2.0-alpha.16", "draft": False}]
            ).encode("utf-8"),
            MOD.CRATES_INDEX_URL: (
                json.dumps({"vers": "0.2.0-alpha.16", "cksum": crate_sha, "yanked": False})
                + "\n"
            ).encode("utf-8"),
            MOD.CRATES_DOWNLOAD_TEMPLATE.format(version="0.2.0-alpha.16"): crate_bytes,
            f"{MOD.ANNEAL_RELEASES_API}/tags/{tc_tag}": json.dumps(
                {"tag_name": tc_tag, "draft": False, "assets": None}
            ).encode("utf-8"),
        }

        with self.assertRaises(MOD.PinError):
            MOD.resolve_latest_pin(opener=lambda req, _t: _FakeResponse(routes[req.full_url]))

    def test_roll_refuses_downgrade_and_same_version_digest_mutation(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pin_file = Path(tmp) / "anneal-pin.toml"
            pin_file.write_text(_valid_pin_toml_text(), encoding="utf-8")
            fixture = MOD.load_pin(pin_file)
            older = MOD.validate_pin_data(
                {
                    "version": "0.2.0-alpha.14",
                    "release-tag": "anneal-v0.2.0-alpha.14",
                    "crate-sha256": "b" * 64,
                    "toolchain-tag": "anneal-toolchain-73de4b1f8979-4f6a2996db53b8dd",
                    "toolchain-asset": "anneal-toolchain-linux-x86_64.tar.zst",
                    "toolchain-sha256": "4f6a2996db53b8dd" + ("a" * 48),
                }
            )
            with mock.patch.object(MOD, "resolve_latest_pin", return_value=older):
                self.assertEqual(MOD.main(["roll", "--pin", str(pin_file), "--check-only"]), 1)

            mutated_same_ver = MOD.validate_pin_data(
                {
                    "version": fixture.version,
                    "release-tag": fixture.release_tag,
                    "crate-sha256": "f" * 64,
                    "toolchain-tag": fixture.toolchain_tag,
                    "toolchain-asset": fixture.toolchain_asset,
                    "toolchain-sha256": fixture.toolchain_sha256,
                }
            )
            with mock.patch.object(MOD, "resolve_latest_pin", return_value=mutated_same_ver):
                self.assertEqual(MOD.main(["roll", "--pin", str(pin_file), "--check-only"]), 1)


class VerifyAndCanarySchemaTests(unittest.TestCase):
    def _receipt(self, **overrides) -> str:
        base = {
            "schema_version": 3,
            "status": "selected_unit_verified",
            "taint_reasons": [],
            "deferred": [
                "complete review-surface reporting",
                "source-to-deployed-binary correspondence",
            ],
            "spec_warnings": [],
            "elaboration_sandbox": "linux_bwrap",
            "audit": {
                "canonicalRoot": "Trusted.MirSemantics.UnitTheorem",
                "axioms": ["propext"],
            },
        }
        base.update(overrides)
        return json.dumps(base)

    def test_validate_verify_receipt_fail_closed(self) -> None:
        MOD.validate_verify_receipt("u1", 0, self._receipt(), "")
        MOD.validate_verify_receipt(
            "u1", 0, self._receipt(elaboration_sandbox="linux_landlock_seccomp"), ""
        )
        bad_cases = [
            self._receipt(schema_version=99),
            self._receipt(schema_version=True),
            self._receipt(audit={"canonicalRoot": "Trusted.MirSemantics.UnitTheorem", "axioms": ["Classical.choice"]}),
            self._receipt(audit={"canonicalRoot": "Evil.Root", "axioms": ["propext"]}),
            self._receipt(taint_reasons=["custom_taint"]),
            self._receipt(tainted=True),
            self._receipt(spec_warnings=["warn"]),
            self._receipt(sorry_declarations=["Proof.verify"]),
            self._receipt(deferred=["hostile Lean elaborator effects"]),
            self._receipt(elaboration_sandbox="none"),
            self._receipt(elaboration_sandbox="disabled"),
            self._receipt(elaboration_sandbox="unsandboxed"),
            '{"schema_version": 3, "schema_version": 3, "status": "selected_unit_verified"}',
        ]
        for payload in bad_cases:
            with self.subTest(payload=payload[:120]):
                with self.assertRaises(MOD.PinError):
                    MOD.validate_verify_receipt("u1", 0, payload, "")

        missing_taints = json.loads(self._receipt())
        del missing_taints["taint_reasons"]
        with self.assertRaises(MOD.PinError):
            MOD.validate_verify_receipt("u1", 0, json.dumps(missing_taints), "")

    def test_discover_proof_units_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / "src"
            src.mkdir()
            proofs = root / "proofs"
            (proofs / "01_ok").mkdir(parents=True)
            (proofs / "01_ok" / "request.json").write_text(
                json.dumps({"compilation": {"source_root": "../../src"}}),
                encoding="utf-8",
            )
            self.assertEqual(
                [p.name for p in MOD.discover_proof_units(proofs, expected_src_dir=src)],
                ["01_ok"],
            )

            # Subdirectory lacking request.json must fail closed.
            (proofs / "02_orphan").mkdir()
            with self.assertRaises(MOD.PinError):
                MOD.discover_proof_units(proofs, expected_src_dir=src)
            (proofs / "02_orphan").rmdir()

            # Wrong compilation.source_root must fail closed.
            (proofs / "03_bad_src").mkdir()
            (proofs / "03_bad_src" / "request.json").write_text(
                json.dumps({"compilation": {"source_root": "."}}),
                encoding="utf-8",
            )
            with self.assertRaises(MOD.PinError):
                MOD.discover_proof_units(proofs, expected_src_dir=src)

    def test_verify_suite_and_canary_payloads(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "src").mkdir()
            proofs = root / "proofs"
            for name in ("01_pass", "02_fail"):
                (proofs / name).mkdir(parents=True)
                (proofs / name / "request.json").write_text(
                    json.dumps({"compilation": {"source_root": "../../src"}}),
                    encoding="utf-8",
                )

            def fake_run(cmd, cwd, **_kwargs):
                unit = Path(cwd).name
                if unit == "01_pass":
                    return mock.Mock(returncode=0, stdout=self._receipt(), stderr="")
                return mock.Mock(returncode=1, stdout="", stderr="proof failed")

            with mock.patch.object(MOD.subprocess, "run", side_effect=fake_run):
                res = MOD.verify_proofs_suite(
                    proofs, cli=Path("/fake/cargo-anneal"), jobs=2
                )
            self.assertEqual(res["status"], "fail")
            self.assertEqual(res["units_passed"], 1)
            self.assertEqual(res["units_failed"], 1)
            self.assertEqual(res["passed_units"], ["01_pass"])
            self.assertIn("02_fail", res["failed_units"])

            canary = MOD.build_canary_payload(
                zerocopy_sha="a" * 40,
                anneal_sha="b" * 40,
                run_url="https://github.com/google/zerocopy/actions/runs/1",
                result=res,
            )
            self.assertEqual(canary["schema"], "anneal_head_canary.v1")
            self.assertEqual(canary["zerocopy_sha"], "a" * 40)
            self.assertEqual(canary["anneal_sha"], "b" * 40)
            self.assertEqual(canary["status"], "fail")
            self.assertEqual(canary["units_passed"], 1)
            self.assertEqual(canary["units_failed"], 1)
            self.assertEqual(
                canary["run_url"],
                "https://github.com/google/zerocopy/actions/runs/1",
            )

            err_payload = MOD.build_canary_payload(
                zerocopy_sha="a" * 40,
                anneal_sha="b" * 40,
                run_url="https://github.com/google/zerocopy/actions/runs/2",
                result=None,
                error_message="nix build failed",
            )
            self.assertEqual(err_payload["schema"], "anneal_head_canary.v1")
            self.assertEqual(err_payload["status"], "error")
            self.assertEqual(err_payload["error"], "nix build failed")

    def test_verify_proofs_suite_resolves_dot_proofs_dir_and_relative_cli(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "src").mkdir()
            proofs = root / "proofs"
            (proofs / "01_pass").mkdir(parents=True)
            (proofs / "01_pass" / "request.json").write_text(
                json.dumps({"compilation": {"source_root": "../../src"}}),
                encoding="utf-8",
            )
            seen_cmds: list[list[str]] = []

            def fake_run(cmd, cwd, **_kwargs):
                seen_cmds.append(cmd)
                return mock.Mock(returncode=0, stdout=self._receipt(), stderr="")

            old_cwd = Path.cwd()
            try:
                import os

                os.chdir(proofs)
                with mock.patch.object(MOD.subprocess, "run", side_effect=fake_run):
                    res = MOD.verify_proofs_suite(
                        Path("."), cli=Path("./bin/cargo-anneal"), jobs=1
                    )
            finally:
                os.chdir(old_cwd)
            self.assertEqual(res["status"], "pass")
            self.assertEqual(res["units_passed"], 1)
            self.assertEqual(
                seen_cmds[0][0], str((proofs / "bin" / "cargo-anneal").resolve())
            )


class WorkflowDockerfileAndChecksHygieneTests(unittest.TestCase):
    def test_dockerfiles_have_only_valid_buildkit_instructions(self) -> None:
        dockerfiles = sorted(DOCKER_DIR.glob("zc-*.Dockerfile"))
        self.assertIn(DOCKER_DIR / "zc-anneal.Dockerfile", dockerfiles)
        for df in dockerfiles:
            instructions = _parse_dockerfile_instructions(df.read_text(encoding="utf-8"))
            self.assertTrue(instructions, f"{df.name} has no instructions")
            for lineno, kw in instructions:
                self.assertIn(
                    kw,
                    DOCKERFILE_INSTRUCTIONS,
                    f"{df.name}:{lineno}: unknown Dockerfile instruction {kw!r}",
                )

    def test_checks_toml_wires_anneal_pin_and_check(self) -> None:
        cfg = tomllib.loads(CHECKS_TOML.read_text(encoding="utf-8"))
        self.assertIn("anneal-pin", cfg["pins"])
        self.assertEqual(cfg["pins"]["anneal-pin"]["path"], "ci/pins/anneal-pin.toml")
        self.assertEqual(cfg["pins"]["anneal-pin"]["keys"], MOD.PIN_KEY_PATTERNS)
        self.assertIn("zc-anneal", cfg["images"])
        self.assertEqual(
            cfg["images"]["zc-anneal"]["dockerfile"],
            "ci/docker/zc-anneal.Dockerfile",
        )
        checks = {c["id"]: c for c in cfg["checks"]}
        self.assertIn("zc-anneal", checks)
        zc_anneal = checks["zc-anneal"]
        self.assertEqual(zc_anneal["image"], "zc-anneal")
        self.assertEqual(zc_anneal["sandbox"], "nested_bwrap")
        self.assertEqual(zc_anneal["command"], ["./ci/scripts/run_zc_anneal.sh"])
        includes = {p for inp in zc_anneal["inputs"] for p in inp.get("include", [])}
        excludes = {p for inp in zc_anneal["inputs"] for p in inp.get("exclude", [])}
        self.assertIn("zerocopy/proofs/**", includes)
        self.assertIn("zerocopy/src/**", includes)
        self.assertIn("ci/pins/anneal-pin.toml", includes)
        self.assertIn("zerocopy/proofs/**/*.md", excludes)

        sync_includes = {
            p for inp in checks["zc-check-toolchains-sync"]["inputs"] for p in inp.get("include", [])
        }
        self.assertIn("ci/scripts/anneal_pin.py", sync_includes)

    def test_workflows_pin_actions_and_enforce_permissions(self) -> None:
        sha_uses_re = re.compile(r"uses:\s+[^@\s]+@[0-9a-f]{40}\b")
        for wf in (ROLL_WORKFLOW, CANARY_WORKFLOW):
            text = wf.read_text(encoding="utf-8")
            self.assertIn("\npermissions: {}\n", text, wf.name)
            self.assertNotIn("pull_request:", text, wf.name)
            self.assertNotIn("merge_group:", text, wf.name)
            for line in text.splitlines():
                stripped = line.strip()
                if stripped.startswith("uses:") or stripped.startswith("- uses:"):
                    self.assertRegex(stripped, sha_uses_re, f"{wf.name}: {stripped}")

        roll_text = ROLL_WORKFLOW.read_text(encoding="utf-8")
        self.assertIn("verify_roll:", roll_text)
        self.assertIn("open_pr:", roll_text)
        self.assertIn("add-paths: ci/pins/anneal-pin.toml", roll_text)

        canary_text = CANARY_WORKFLOW.read_text(encoding="utf-8")
        self.assertIn("contents: read", canary_text)
        self.assertNotIn("write", canary_text)
        self.assertNotIn("create-pull-request", canary_text)
        self.assertNotIn("git push", canary_text)
        self.assertNotIn("gh pr ", canary_text)
        self.assertNotIn("gh issue ", canary_text)
        self.assertIn("name: anneal_head_canary.v1", canary_text)
        self.assertIn("retention-days: 14", canary_text)
        self.assertIn("diagnostic-endpoint: ''", canary_text)
        self.assertIn("timeout-minutes: 50", canary_text)
        self.assertNotIn("failure() && !cancelled()", canary_text)


if __name__ == "__main__":
    unittest.main()
