#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Validate, fetch, roll, and verify zerocopy's pinned Anneal release."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from datetime import datetime, timezone
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile
import time
import tomllib
from typing import Any, Callable
import urllib.error
import urllib.parse
import urllib.request


ANNEAL_REPO = "google/anneal"
ANNEAL_RELEASES_API = f"https://api.github.com/repos/{ANNEAL_REPO}/releases"
CRATES_INDEX_URL = "https://index.crates.io/ca/rg/cargo-anneal"
CRATES_DOWNLOAD_TEMPLATE = (
    "https://static.crates.io/crates/cargo-anneal/cargo-anneal-{version}.crate"
)
RELEASE_DOWNLOAD_PREFIX = f"https://github.com/{ANNEAL_REPO}/releases/download/"

_SEMVER_CORE = r"(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)(-[0-9A-Za-z-]+(\.[0-9A-Za-z-]+)*)?"
PIN_KEY_PATTERNS: dict[str, str] = {
    "version": _SEMVER_CORE,
    "release-tag": rf"anneal-v{_SEMVER_CORE}",
    "crate-sha256": r"[0-9a-f]{64}",
    "toolchain-tag": r"anneal-toolchain-[0-9a-f]{12}-[0-9a-f]{16}",
    "toolchain-asset": r"[A-Za-z0-9._-]+\.tar\.zst",
    "toolchain-sha256": r"[0-9a-f]{64}",
}
ZERO_SHA256 = "0" * 64
EXPECTED_RECEIPT_SCHEMA_VERSION = 3
ALLOWED_AXIOMS = frozenset({"propext", "Quot.sound"})
VALID_SANDBOXES = frozenset({"linux_bwrap", "linux_landlock_seccomp"})
ALLOWED_DEFERRED = frozenset({
    "complete review-surface reporting",
    "source-to-deployed-binary correspondence",
})
ALLOWED_CANONICAL_ROOTS = frozenset({
    "Trusted.MirSemantics.UnitTheorem",
    "Trusted.MirSemantics.UnitTheoremV2",
    "Trusted.Framework.UnitMirEnvelopeTheorem",
})
CANARY_SCHEMA = "anneal_head_canary.v1"
USER_AGENT = "zerocopy-anneal-pin/1.0"
MAX_RELEASE_PAGES = 10
MAX_API_RESPONSE_BYTES = 16 * 1024 * 1024
HTTP_MAX_ATTEMPTS = 3
_SEMVER_RE = re.compile(
    r"^(?P<major>0|[1-9][0-9]*)\.(?P<minor>0|[1-9][0-9]*)\.(?P<patch>0|[1-9][0-9]*)"
    r"(?:-(?P<pre>[0-9A-Za-z-]+(?:\.[0-9A-Za-z-]+)*))?$"
)
_NEXT_LINK_RE = re.compile(r'<([^>]+)>;\s*rel="next"')
_COMMIT_SHA_RE = re.compile(r"^[0-9a-f]{40}$")


class PinError(ValueError):
    """Raised when a pin manifest, release artifact, or receipt fails checks."""


@dataclass(frozen=True)
class AnnealPin:
    version: str
    release_tag: str
    crate_sha256: str
    toolchain_tag: str
    toolchain_asset: str
    toolchain_sha256: str

    @property
    def crate_url(self) -> str:
        return CRATES_DOWNLOAD_TEMPLATE.format(version=self.version)

    @property
    def toolchain_url(self) -> str:
        return (
            f"{RELEASE_DOWNLOAD_PREFIX}"
            f"{self.toolchain_tag}/{self.toolchain_asset}"
        )

    def to_toml_dict(self) -> dict[str, str]:
        return {
            "version": self.version,
            "release-tag": self.release_tag,
            "crate-sha256": self.crate_sha256,
            "toolchain-tag": self.toolchain_tag,
            "toolchain-asset": self.toolchain_asset,
            "toolchain-sha256": self.toolchain_sha256,
        }


def parse_semver(version: str) -> tuple[int, int, int, int, tuple[tuple[int, int | str], ...]]:
    """Parse SemVer 2.0.0 into a total-order comparison key (prerelease < stable)."""
    match = _SEMVER_RE.fullmatch(version)
    if match is None:
        raise PinError(f"invalid semantic version: {version!r}")
    major = int(match.group("major"))
    minor = int(match.group("minor"))
    patch = int(match.group("patch"))
    pre = match.group("pre")
    if pre is None:
        return (major, minor, patch, 1, ())
    parts: list[tuple[int, int | str]] = []
    for ident in pre.split("."):
        if ident.isdigit():
            if len(ident) > 1 and ident.startswith("0"):
                raise PinError(f"leading zero in numeric prerelease id: {version!r}")
            parts.append((0, int(ident)))
        else:
            parts.append((1, ident))
    return (major, minor, patch, 0, tuple(parts))


def validate_pin_data(data: dict[str, Any], label: str = "anneal-pin.toml") -> AnnealPin:
    """Validate flat TOML pin table fail-closed and return an `AnnealPin`."""
    if not isinstance(data, dict):
        raise PinError(f"{label}: expected top-level TOML table")
    expected_keys = set(PIN_KEY_PATTERNS)
    actual_keys = set(data)
    missing = sorted(expected_keys - actual_keys)
    extra = sorted(actual_keys - expected_keys)
    if missing or extra:
        raise PinError(
            f"{label}: key mismatch (missing={missing}, extra={extra})"
        )
    values: dict[str, str] = {}
    for key, pattern in PIN_KEY_PATTERNS.items():
        raw = data[key]
        if not isinstance(raw, str) or not re.fullmatch(pattern, raw):
            raise PinError(f"{label}: invalid {key} {raw!r}")
        values[key] = raw

    parse_semver(values["version"])
    expected_release_tag = f"anneal-v{values['version']}"
    if values["release-tag"] != expected_release_tag:
        raise PinError(
            f"{label}: release-tag {values['release-tag']!r} does not match "
            f"version {values['version']!r} (expected {expected_release_tag!r})"
        )
    if values["crate-sha256"] == ZERO_SHA256:
        raise PinError(f"{label}: crate-sha256 must not be all zeros")
    if values["toolchain-sha256"] == ZERO_SHA256:
        raise PinError(f"{label}: toolchain-sha256 must not be all zeros")
    expected_suffix = f"-{values['toolchain-sha256'][:16]}"
    if not values["toolchain-tag"].endswith(expected_suffix):
        raise PinError(
            f"{label}: toolchain-tag {values['toolchain-tag']!r} digest prefix "
            f"does not match toolchain-sha256 {values['toolchain-sha256']!r}"
        )
    if ".." in values["toolchain-asset"] or "/" in values["toolchain-asset"]:
        raise PinError(f"{label}: unsafe toolchain-asset {values['toolchain-asset']!r}")

    return AnnealPin(
        version=values["version"],
        release_tag=values["release-tag"],
        crate_sha256=values["crate-sha256"],
        toolchain_tag=values["toolchain-tag"],
        toolchain_asset=values["toolchain-asset"],
        toolchain_sha256=values["toolchain-sha256"],
    )


def load_pin(path: Path) -> AnnealPin:
    if path.is_symlink() or not path.is_file():
        raise PinError(f"{path}: expected regular pin file")
    try:
        with path.open("rb") as handle:
            data = tomllib.load(handle)
    except (OSError, tomllib.TOMLDecodeError) as exc:
        raise PinError(f"{path}: failed to read TOML: {exc}") from exc
    return validate_pin_data(data, label=str(path))


def render_updated_pin_text(original_text: str, pin: AnnealPin) -> str:
    """Update key assignments in place while preserving comments and order."""
    updates = pin.to_toml_dict()
    seen: dict[str, int] = {k: 0 for k in updates}
    out_lines: list[str] = []
    for line in original_text.splitlines(keepends=True):
        matched_key = None
        for key in updates:
            if re.match(rf"^{re.escape(key)}\s*=\s*\"[^\"]*\"\s*$", line.strip()):
                matched_key = key
                break
        if matched_key is not None:
            seen[matched_key] += 1
            ending = "\n" if line.endswith("\n") else ""
            out_lines.append(f'{matched_key} = "{updates[matched_key]}"{ending}')
        else:
            out_lines.append(line)
    bad = [k for k, count in seen.items() if count != 1]
    if bad:
        raise PinError(
            f"expected exactly one assignment per pin key, mismatch for: {sorted(bad)}"
        )
    rendered = "".join(out_lines)
    if not rendered.endswith("\n"):
        rendered += "\n"
    reparsed = validate_pin_data(tomllib.loads(rendered), label="rendered pin")
    if reparsed != pin:
        raise PinError("rendered pin round-trip mismatch")
    return rendered


def _require_https_url(url: str) -> urllib.parse.SplitResult:
    parsed = urllib.parse.urlsplit(url)
    if parsed.scheme != "https" or not parsed.netloc:
        raise PinError(f"URL must use https scheme with host: {url!r}")
    return parsed


def _http_headers(url: str, token: str | None = None) -> dict[str, str]:
    parsed = _require_https_url(url)
    headers = {"User-Agent": USER_AGENT}
    if parsed.hostname == "api.github.com":
        headers["Accept"] = "application/vnd.github+json"
        headers["X-GitHub-Api-Version"] = "2022-11-28"
        if token:
            headers["Authorization"] = f"Bearer {token}"
    return headers


def _default_urlopen(req: urllib.request.Request, timeout: int):
    return urllib.request.urlopen(req, timeout=timeout)


def _open_with_retries(
    url: str,
    *,
    timeout: int,
    token: str | None,
    opener: Callable[[urllib.request.Request, int], Any],
    max_attempts: int = HTTP_MAX_ATTEMPTS,
):
    req = urllib.request.Request(url, headers=_http_headers(url, token=token))
    last_exc: Exception | None = None
    for attempt in range(1, max_attempts + 1):
        try:
            return opener(req, timeout)
        except urllib.error.HTTPError as exc:
            last_exc = exc
            if exc.code < 500 and exc.code != 429:
                raise PinError(f"HTTP {exc.code} fetching {url}") from exc
        except (urllib.error.URLError, TimeoutError, OSError) as exc:
            last_exc = exc
        if attempt < max_attempts:
            time.sleep(min(2 * attempt, 5))
    raise PinError(f"failed to fetch {url} after {max_attempts} attempts: {last_exc}")


def _read_bounded(resp: Any, *, max_bytes: int, url: str) -> bytes:
    data = resp.read(max_bytes + 1)
    if len(data) > max_bytes:
        raise PinError(f"response from {url} exceeded {max_bytes} byte limit")
    return data


def download_and_verify_sha256(
    url: str,
    expected_sha256: str,
    dest_path: Path,
    *,
    timeout: int = 300,
    token: str | None = None,
    opener: Callable[[urllib.request.Request, int], Any] = _default_urlopen,
) -> Path:
    """Download `url` to `dest_path` and fail closed on SHA-256 mismatch."""
    _require_https_url(url)
    if not re.fullmatch(r"[0-9a-f]{64}", expected_sha256) or expected_sha256 == ZERO_SHA256:
        raise PinError(f"invalid expected sha256: {expected_sha256!r}")
    if dest_path.is_symlink():
        raise PinError(f"refusing to write to symlink destination: {dest_path}")
    dest_path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = dest_path.with_suffix(dest_path.suffix + ".part")
    digest = hashlib.sha256()
    try:
        with _open_with_retries(
            url, timeout=timeout, token=token, opener=opener
        ) as resp, tmp_path.open("wb") as out:
            while True:
                chunk = resp.read(1024 * 1024)
                if not chunk:
                    break
                digest.update(chunk)
                out.write(chunk)
        got = digest.hexdigest()
        if got != expected_sha256:
            raise PinError(
                f"SHA-256 mismatch for {url}: got {got}, expected {expected_sha256}"
            )
        tmp_path.replace(dest_path)
        return dest_path
    except Exception:
        tmp_path.unlink(missing_ok=True)
        raise


def extract_exocrate_linux_x86_64(crate_bytes: bytes, version: str) -> tuple[str, str]:
    """Read `[[package.metadata.exocrate]]` for linux/x86_64 from a `.crate` archive."""
    target_member = f"cargo-anneal-{version}/Cargo.toml"
    try:
        with tarfile.open(fileobj=io.BytesIO(crate_bytes), mode="r:gz") as tf:
            try:
                member = tf.getmember(target_member)
            except KeyError as exc:
                raise PinError(
                    f"missing {target_member} in cargo-anneal crate archive"
                ) from exc
            if not member.isfile():
                raise PinError(f"{target_member} in crate archive is not a regular file")
            extracted = tf.extractfile(member)
            if extracted is None:
                raise PinError(f"could not read {target_member} from crate archive")
            manifest = tomllib.loads(extracted.read().decode("utf-8"))
    except PinError:
        raise
    except (tarfile.TarError, OSError, UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
        raise PinError(f"failed to parse cargo-anneal-{version}.crate: {exc}") from exc

    pkg = manifest.get("package", {})
    if pkg.get("name") != "cargo-anneal" or pkg.get("version") != version:
        raise PinError(
            f"crate manifest mismatch: name={pkg.get('name')!r}, "
            f"version={pkg.get('version')!r}, expected 'cargo-anneal' {version!r}"
        )
    entries = pkg.get("metadata", {}).get("exocrate", [])
    if not isinstance(entries, list):
        raise PinError("missing [[package.metadata.exocrate]] array in crate manifest")
    matches = [
        entry
        for entry in entries
        if isinstance(entry, dict)
        and entry.get("os") == "linux"
        and entry.get("arch") == "x86_64"
    ]
    if len(matches) != 1:
        raise PinError(
            f"expected exactly 1 linux/x86_64 exocrate entry, found {len(matches)}"
        )
    url = matches[0].get("url")
    sha256 = matches[0].get("sha256")
    if not isinstance(url, str) or not isinstance(sha256, str):
        raise PinError("malformed exocrate linux/x86_64 entry")
    return url, sha256


def parse_toolchain_download_url(url: str) -> tuple[str, str]:
    """Extract `(toolchain_tag, toolchain_asset)` from a `google/anneal` release URL."""
    if not url.startswith(RELEASE_DOWNLOAD_PREFIX):
        raise PinError(
            f"toolchain URL {url!r} does not start with {RELEASE_DOWNLOAD_PREFIX!r}"
        )
    tail = url[len(RELEASE_DOWNLOAD_PREFIX) :]
    parts = tail.split("/")
    if len(parts) != 2 or not parts[0] or not parts[1]:
        raise PinError(f"malformed toolchain release URL: {url!r}")
    return parts[0], parts[1]


def verify_and_extract_crate(
    pin: AnnealPin,
    *,
    extract_dir: Path | None = None,
    timeout: int = 180,
    opener: Callable[[urllib.request.Request, int], Any] = _default_urlopen,
) -> Path | None:
    """Download `.crate`, verify `crate-sha256` & exocrate metadata, and optionally extract."""
    with tempfile.TemporaryDirectory(prefix="anneal-crate-verify-") as tmp:
        crate_path = Path(tmp) / f"cargo-anneal-{pin.version}.crate"
        download_and_verify_sha256(
            pin.crate_url,
            pin.crate_sha256,
            crate_path,
            timeout=timeout,
            opener=opener,
        )
        raw = crate_path.read_bytes()
        url, sha256 = extract_exocrate_linux_x86_64(raw, pin.version)
        if url != pin.toolchain_url or sha256 != pin.toolchain_sha256:
            raise PinError(
                "cargo-anneal crate exocrate metadata disagrees with pin file: "
                f"crate=({url!r}, {sha256!r}) vs "
                f"pin=({pin.toolchain_url!r}, {pin.toolchain_sha256!r})"
            )
        if extract_dir is None:
            return None
        extract_dir.mkdir(parents=True, exist_ok=True)
        with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as tf:
            tf.extractall(extract_dir, filter="data")
        crate_root = extract_dir / f"cargo-anneal-{pin.version}"
        if not (crate_root / "Cargo.toml").is_file():
            raise PinError(f"extracted crate missing Cargo.toml at {crate_root}")
        return crate_root


def fetch_and_setup(
    pin: AnnealPin,
    *,
    cli: Path,
    cache_dir: Path,
    verify_crate: bool = False,
    timeout: int = 600,
    opener: Callable[[urllib.request.Request, int], Any] = _default_urlopen,
) -> None:
    """Download + SHA-256-verify the pinned toolchain archive and run `setup`."""
    if verify_crate:
        verify_and_extract_crate(pin, timeout=min(timeout, 180), opener=opener)
    cache_dir.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="anneal-toolchain-dl-") as tmp:
        archive_path = Path(tmp) / pin.toolchain_asset
        download_and_verify_sha256(
            pin.toolchain_url,
            pin.toolchain_sha256,
            archive_path,
            timeout=timeout,
            opener=opener,
        )
        env = dict(os.environ)
        env["XDG_CACHE_HOME"] = str(cache_dir.resolve())
        proc = subprocess.run(
            [str(cli), "setup", "--local-archive", str(archive_path)],
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
        if proc.returncode != 0:
            raise PinError(
                f"{cli} setup failed (rc={proc.returncode}):\n"
                f"{proc.stdout}\n{proc.stderr}"
            )


def select_latest_anneal_release(releases: list[dict[str, Any]]) -> tuple[str, str]:
    """Return `(version, release_tag)` for the highest SemVer non-draft `anneal-v*` release."""
    candidates: list[tuple[tuple[Any, ...], str, str]] = []
    for rel in releases:
        if not isinstance(rel, dict) or rel.get("draft"):
            continue
        tag = rel.get("tag_name")
        if not isinstance(tag, str) or not tag.startswith("anneal-v"):
            continue
        version = tag[len("anneal-v") :]
        try:
            key = parse_semver(version)
        except PinError:
            continue
        candidates.append((key, version, tag))
    if not candidates:
        raise PinError(f"no published anneal-v* release found in {ANNEAL_REPO}")
    candidates.sort(key=lambda item: item[0])
    _, version, tag = candidates[-1]
    return version, tag


def lookup_crate_cksum(index_text: str, version: str) -> str:
    """Find the non-yanked crates.io sparse-index `cksum` for `cargo-anneal` `version`."""
    for line in index_text.splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            rec = json.loads(line)
        except json.JSONDecodeError as exc:
            raise PinError(f"malformed crates.io index line: {exc}") from exc
        if rec.get("vers") == version:
            if rec.get("yanked"):
                raise PinError(f"cargo-anneal {version} is yanked on crates.io")
            cksum = rec.get("cksum")
            if not isinstance(cksum, str) or not re.fullmatch(r"[0-9a-f]{64}", cksum):
                raise PinError(f"invalid crates.io cksum for {version}: {cksum!r}")
            return cksum
    raise PinError(f"cargo-anneal {version} not found in crates.io sparse index")


def _extract_next_link(headers: Any) -> str | None:
    if headers is None:
        return None
    link = headers.get("Link") if hasattr(headers, "get") else None
    if not isinstance(link, str):
        return None
    match = _NEXT_LINK_RE.search(link)
    if match is None:
        return None
    next_url = match.group(1)
    parsed = _require_https_url(next_url)
    if parsed.hostname != "api.github.com":
        raise PinError(f"unexpected pagination host in Link header: {next_url!r}")
    return next_url


def _fetch_json_and_next(
    url: str,
    *,
    token: str | None = None,
    timeout: int = 60,
    opener: Callable[[urllib.request.Request, int], Any] = _default_urlopen,
) -> tuple[Any, str | None]:
    with _open_with_retries(url, timeout=timeout, token=token, opener=opener) as resp:
        raw = _read_bounded(resp, max_bytes=MAX_API_RESPONSE_BYTES, url=url).decode("utf-8")
        next_url = _extract_next_link(getattr(resp, "headers", None))
    try:
        return json.loads(raw), next_url
    except json.JSONDecodeError as exc:
        raise PinError(f"invalid JSON from {url}: {exc}") from exc


def _fetch_all_releases(
    *,
    token: str | None = None,
    timeout: int = 60,
    opener: Callable[[urllib.request.Request, int], Any] = _default_urlopen,
) -> list[dict[str, Any]]:
    releases: list[dict[str, Any]] = []
    url: str | None = f"{ANNEAL_RELEASES_API}?per_page=100"
    for _ in range(MAX_RELEASE_PAGES):
        if url is None:
            break
        page, url = _fetch_json_and_next(
            url, token=token, timeout=timeout, opener=opener
        )
        if not isinstance(page, list):
            raise PinError("unexpected GitHub releases API payload")
        releases.extend(page)
    if url is not None:
        raise PinError(
            f"GitHub releases pagination exceeded {MAX_RELEASE_PAGES} pages "
            f"(next={url!r})"
        )
    return releases


def _fetch_text(
    url: str,
    *,
    token: str | None = None,
    timeout: int = 60,
    opener: Callable[[urllib.request.Request, int], Any] = _default_urlopen,
) -> str:
    with _open_with_retries(url, timeout=timeout, token=token, opener=opener) as resp:
        return _read_bounded(resp, max_bytes=MAX_API_RESPONSE_BYTES, url=url).decode("utf-8")


def resolve_latest_pin(
    *,
    token: str | None = None,
    timeout: int = 180,
    opener: Callable[[urllib.request.Request, int], Any] = _default_urlopen,
) -> AnnealPin:
    """Resolve and cryptographically cross-check the latest published Anneal release."""
    releases = _fetch_all_releases(
        token=token, timeout=min(timeout, 60), opener=opener
    )
    version, release_tag = select_latest_anneal_release(releases)

    index_text = _fetch_text(
        CRATES_INDEX_URL, timeout=min(timeout, 60), opener=opener
    )
    crate_sha256 = lookup_crate_cksum(index_text, version)

    with tempfile.TemporaryDirectory(prefix="anneal-roll-crate-") as tmp:
        crate_path = Path(tmp) / f"cargo-anneal-{version}.crate"
        download_and_verify_sha256(
            CRATES_DOWNLOAD_TEMPLATE.format(version=version),
            crate_sha256,
            crate_path,
            timeout=timeout,
            opener=opener,
        )
        toolchain_url, toolchain_sha256 = extract_exocrate_linux_x86_64(
            crate_path.read_bytes(), version
        )

    toolchain_tag, toolchain_asset = parse_toolchain_download_url(toolchain_url)
    candidate = validate_pin_data(
        {
            "version": version,
            "release-tag": release_tag,
            "crate-sha256": crate_sha256,
            "toolchain-tag": toolchain_tag,
            "toolchain-asset": toolchain_asset,
            "toolchain-sha256": toolchain_sha256,
        },
        label="resolved release",
    )

    tag_url = (
        f"{ANNEAL_RELEASES_API}/tags/"
        f"{urllib.parse.quote(toolchain_tag, safe='.-_')}"
    )
    tc_release, _ = _fetch_json_and_next(
        tag_url, token=token, timeout=min(timeout, 60), opener=opener
    )
    if not isinstance(tc_release, dict) or tc_release.get("draft"):
        raise PinError(f"toolchain release {toolchain_tag!r} missing or draft")
    raw_assets = tc_release.get("assets")
    if not isinstance(raw_assets, list):
        raise PinError(
            f"toolchain release {toolchain_tag!r} missing assets list "
            f"(got {type(raw_assets).__name__})"
        )
    assets = [
        a
        for a in raw_assets
        if isinstance(a, dict) and a.get("name") == toolchain_asset
    ]
    if len(assets) != 1:
        raise PinError(
            f"expected 1 asset named {toolchain_asset!r} on {toolchain_tag!r}, "
            f"found {len(assets)}"
        )
    asset = assets[0]
    state = asset.get("state")
    if state is not None and state != "uploaded":
        raise PinError(f"toolchain asset {toolchain_asset!r} state={state!r}")
    digest = asset.get("digest")
    if digest is not None:
        want_digest = f"sha256:{toolchain_sha256}"
        if digest != want_digest:
            raise PinError(
                f"GitHub release digest mismatch for {toolchain_tag}/{toolchain_asset}: "
                f"{digest!r} != {want_digest!r}"
            )
    else:
        with tempfile.TemporaryDirectory(prefix="anneal-roll-tc-") as tmp:
            download_and_verify_sha256(
                candidate.toolchain_url,
                candidate.toolchain_sha256,
                Path(tmp) / toolchain_asset,
                timeout=timeout,
                opener=opener,
            )

    return candidate


def discover_proof_units(
    proofs_dir: Path,
    selected_units: list[str] | None = None,
    *,
    expected_src_dir: Path | None = None,
) -> list[Path]:
    """Return sorted proof unit directories under `proofs_dir` (fail-closed)."""
    if proofs_dir.is_symlink() or not proofs_dir.is_dir():
        raise PinError(f"proofs directory does not exist: {proofs_dir}")
    resolved_src: Path | None = None
    if expected_src_dir is not None:
        if expected_src_dir.is_symlink() or not expected_src_dir.is_dir():
            raise PinError(f"src directory does not exist: {expected_src_dir}")
        resolved_src = expected_src_dir.resolve(strict=True)

    units: dict[str, Path] = {}
    for entry in sorted(proofs_dir.iterdir(), key=lambda p: p.name):
        if entry.is_symlink():
            raise PinError(f"disallowed symlink under proofs directory: {entry}")
        if not entry.is_dir():
            continue
        req = entry / "request.json"
        if req.is_symlink():
            raise PinError(f"disallowed symlink request.json: {req}")
        if not req.is_file():
            raise PinError(
                f"proofs subdirectory missing request.json: {entry}"
            )
        if resolved_src is not None:
            try:
                req_data = json.loads(req.read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError) as exc:
                raise PinError(f"{req}: failed to parse request.json: {exc}") from exc
            comp = req_data.get("compilation") if isinstance(req_data, dict) else None
            src_root = comp.get("source_root") if isinstance(comp, dict) else None
            if not isinstance(src_root, str) or not src_root:
                raise PinError(f"{req}: missing compilation.source_root")
            if Path(src_root).is_absolute():
                raise PinError(f"{req}: compilation.source_root must be relative: {src_root!r}")
            actual_src = (entry / src_root).resolve()
            if actual_src != resolved_src:
                raise PinError(
                    f"{req}: compilation.source_root {src_root!r} resolves to "
                    f"{actual_src}, expected {resolved_src}"
                )
        units[entry.name] = entry
    if not units:
        raise PinError(f"no proof units (with request.json) found in {proofs_dir}")
    if selected_units:
        unknown = sorted(set(selected_units) - set(units))
        if unknown:
            raise PinError(f"unknown proof unit(s): {unknown}")
        return [units[name] for name in selected_units]
    return [units[name] for name in sorted(units)]


def _no_duplicate_json_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for key, val in pairs:
        if key in obj:
            raise PinError(f"duplicate JSON key in receipt: {key!r}")
        obj[key] = val
    return obj


def validate_verify_receipt(
    unit_name: str, returncode: int, stdout: str, stderr: str
) -> dict[str, Any]:
    """Validate a `cargo-anneal verify --format json` Receipt v3 fail-closed."""
    if returncode != 0:
        detail = (stderr.strip() or stdout.strip())[-800:]
        raise PinError(f"{unit_name}: verify exited with code {returncode}: {detail}")
    try:
        receipt = json.loads(stdout, object_pairs_hook=_no_duplicate_json_keys)
    except json.JSONDecodeError as exc:
        raise PinError(f"{unit_name}: invalid JSON receipt: {exc}") from exc
    if not isinstance(receipt, dict):
        raise PinError(f"{unit_name}: receipt must be a JSON object")

    schema_version = receipt.get("schema_version")
    if isinstance(schema_version, bool) or schema_version != EXPECTED_RECEIPT_SCHEMA_VERSION:
        raise PinError(
            f"{unit_name}: unexpected receipt schema_version {schema_version!r} "
            f"(expected {EXPECTED_RECEIPT_SCHEMA_VERSION})"
        )
    if receipt.get("status") != "selected_unit_verified":
        raise PinError(
            f"{unit_name}: unexpected receipt status {receipt.get('status')!r}"
        )
    if receipt.get("tainted") not in (None, False):
        raise PinError(f"{unit_name}: receipt marked tainted={receipt.get('tainted')!r}")
    if "taint_reasons" not in receipt or not isinstance(receipt["taint_reasons"], list):
        raise PinError(f"{unit_name}: missing or non-list taint_reasons")
    if receipt["taint_reasons"]:
        raise PinError(
            f"{unit_name}: non-empty taint_reasons: {receipt['taint_reasons']!r}"
        )
    if "deferred" not in receipt or not isinstance(receipt["deferred"], list):
        raise PinError(f"{unit_name}: missing or non-list deferred")
    for item in receipt["deferred"]:
        if not isinstance(item, str) or item not in ALLOWED_DEFERRED:
            raise PinError(
                f"{unit_name}: disallowed deferred entry {item!r} "
                f"(allowed={sorted(ALLOWED_DEFERRED)})"
            )
    if receipt.get("spec_warnings") != []:
        raise PinError(
            f"{unit_name}: non-empty or missing spec_warnings: {receipt.get('spec_warnings')!r}"
        )
    if receipt.get("sorry_declarations") not in (None, []):
        raise PinError(
            f"{unit_name}: non-empty sorry_declarations: {receipt.get('sorry_declarations')!r}"
        )
    audit = receipt.get("audit")
    if not isinstance(audit, dict):
        raise PinError(f"{unit_name}: missing audit object in receipt")
    canonical_root = audit.get("canonicalRoot")
    if canonical_root not in ALLOWED_CANONICAL_ROOTS:
        raise PinError(
            f"{unit_name}: unexpected audit.canonicalRoot {canonical_root!r}"
        )
    if audit.get("sorryDeclarations") not in (None, []) or audit.get("sorries") not in (None, []):
        raise PinError(f"{unit_name}: non-empty audit sorry declarations")
    axioms = audit.get("axioms")
    if not isinstance(axioms, list) or not all(isinstance(a, str) for a in axioms):
        raise PinError(f"{unit_name}: invalid audit.axioms {axioms!r}")
    disallowed = sorted(set(axioms) - ALLOWED_AXIOMS)
    if disallowed:
        raise PinError(f"{unit_name}: disallowed axioms: {disallowed}")
    sandbox = receipt.get("elaboration_sandbox")
    if not isinstance(sandbox, str) or sandbox not in VALID_SANDBOXES:
        raise PinError(
            f"{unit_name}: uncontained elaboration_sandbox {sandbox!r} "
            f"(allowed={sorted(VALID_SANDBOXES)})"
        )
    return receipt


def _resolve_cli_for_subcwd(cli: Path) -> str:
    raw = str(cli)
    if os.sep in raw or (os.altsep and os.altsep in raw):
        return str(cli.resolve())
    return raw


def _verify_single_unit(
    unit_dir: Path,
    *,
    cli: Path,
    cache_dir: Path | None,
    timeout: int,
) -> tuple[str, bool, dict[str, Any] | str]:
    env = dict(os.environ)
    if cache_dir is not None:
        env["XDG_CACHE_HOME"] = str(cache_dir.resolve())
    cli_cmd = _resolve_cli_for_subcwd(cli)
    try:
        proc = subprocess.run(
            [cli_cmd, "verify", "--format", "json", "--request", "request.json"],
            cwd=unit_dir,
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return unit_dir.name, False, f"timed out after {timeout}s"
    except OSError as exc:
        return unit_dir.name, False, f"execution error: {exc}"
    try:
        receipt = validate_verify_receipt(
            unit_dir.name, proc.returncode, proc.stdout, proc.stderr
        )
    except PinError as exc:
        return unit_dir.name, False, str(exc)
    return unit_dir.name, True, {
        "status": receipt["status"],
        "canonical_root": receipt["audit"]["canonicalRoot"],
        "axioms": receipt["audit"]["axioms"],
        "elaboration_sandbox": receipt["elaboration_sandbox"],
    }


def verify_proofs_suite(
    proofs_dir: Path,
    *,
    cli: Path,
    src_dir: Path | None = None,
    cache_dir: Path | None = None,
    selected_units: list[str] | None = None,
    jobs: int = 4,
    timeout: int = 600,
) -> dict[str, Any]:
    """Run `cargo-anneal verify` across `proofs_dir` and return structured results."""
    if jobs < 1:
        raise PinError(f"--jobs must be >= 1, got {jobs}")
    if timeout < 1:
        raise PinError(f"--timeout must be >= 1, got {timeout}")
    if proofs_dir.is_symlink() or not proofs_dir.is_dir():
        raise PinError(f"proofs directory does not exist: {proofs_dir}")
    resolved_proofs = proofs_dir.resolve(strict=True)
    expected_src = src_dir if src_dir is not None else resolved_proofs.parent / "src"
    units = discover_proof_units(
        proofs_dir,
        selected_units=selected_units,
        expected_src_dir=expected_src,
    )
    workers = max(1, min(jobs, len(units)))
    passed_units: list[str] = []
    unit_details: dict[str, Any] = {}
    failed_units: dict[str, str] = {}

    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = [
            pool.submit(
                _verify_single_unit,
                unit_dir,
                cli=cli,
                cache_dir=cache_dir,
                timeout=timeout,
            )
            for unit_dir in units
        ]
        for future in futures:
            name, ok, payload = future.result()
            if ok:
                passed_units.append(name)
                unit_details[name] = payload
            else:
                failed_units[name] = str(payload)

    passed_units.sort()
    return {
        "status": "pass" if not failed_units else "fail",
        "units_passed": len(passed_units),
        "units_failed": len(failed_units),
        "passed_units": passed_units,
        "failed_units": dict(sorted(failed_units.items())),
        "unit_details": dict(sorted(unit_details.items())),
    }


def build_canary_payload(
    *,
    zerocopy_sha: str,
    anneal_sha: str,
    run_url: str,
    result: dict[str, Any] | None = None,
    error_message: str | None = None,
) -> dict[str, Any]:
    """Assemble the `anneal_head_canary.v1` JSON artifact payload."""
    if not _COMMIT_SHA_RE.fullmatch(zerocopy_sha):
        raise PinError(f"invalid zerocopy_sha: {zerocopy_sha!r}")
    if not _COMMIT_SHA_RE.fullmatch(anneal_sha):
        raise PinError(f"invalid anneal_sha: {anneal_sha!r}")
    _require_https_url(run_url)
    generated_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    if result is None:
        return {
            "schema": CANARY_SCHEMA,
            "generated_at": generated_at,
            "zerocopy_sha": zerocopy_sha,
            "anneal_sha": anneal_sha,
            "status": "error",
            "units_passed": 0,
            "units_failed": 0,
            "passed_units": [],
            "failed_units": {},
            "error": error_message or "canary failed before verification completed",
            "run_url": run_url,
        }
    return {
        "schema": CANARY_SCHEMA,
        "generated_at": generated_at,
        "zerocopy_sha": zerocopy_sha,
        "anneal_sha": anneal_sha,
        "status": result["status"],
        "units_passed": result["units_passed"],
        "units_failed": result["units_failed"],
        "passed_units": result["passed_units"],
        "failed_units": result["failed_units"],
        "run_url": run_url,
    }


def _write_kv_file(path: Path | None, values: dict[str, str]) -> None:
    if path is None:
        return
    if path.is_symlink():
        raise PinError(f"refusing to append to symlink: {path}")
    with path.open("a", encoding="utf-8") as handle:
        for key, value in values.items():
            if "\n" in value or "\r" in value:
                raise PinError(f"multiline value forbidden for {key}")
            handle.write(f"{key}={value}\n")


def _write_status_file(path: Path, serialized: str) -> None:
    if path.is_symlink():
        raise PinError(f"refusing to write status to symlink: {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(serialized, encoding="utf-8")


def cmd_validate(args: argparse.Namespace) -> int:
    pin = load_pin(args.pin)
    if args.json:
        print(json.dumps(pin.to_toml_dict(), indent=2, sort_keys=True))
    return 0


def cmd_extract_crate(args: argparse.Namespace) -> int:
    pin = load_pin(args.pin)
    crate_root = verify_and_extract_crate(
        pin, extract_dir=args.dest_dir, timeout=args.timeout
    )
    assert crate_root is not None
    print(str(crate_root))
    return 0


def cmd_fetch_and_setup(args: argparse.Namespace) -> int:
    pin = load_pin(args.pin)
    fetch_and_setup(
        pin,
        cli=args.cli,
        cache_dir=args.cache_dir,
        verify_crate=args.verify_crate,
        timeout=args.timeout,
    )
    return 0


def cmd_verify(args: argparse.Namespace) -> int:
    result = verify_proofs_suite(
        args.proofs_dir,
        cli=args.cli,
        cache_dir=args.cache_dir,
        selected_units=args.unit or None,
        jobs=args.jobs,
        timeout=args.timeout,
    )
    if args.canary_schema:
        payload = build_canary_payload(
            zerocopy_sha=args.zerocopy_sha,
            anneal_sha=args.anneal_sha,
            run_url=args.run_url,
            result=result,
        )
    else:
        payload = result
    serialized = json.dumps(payload, indent=2) + "\n"
    if args.status_out is not None:
        _write_status_file(args.status_out, serialized)
    sys.stdout.write(serialized)
    return 0 if result["units_failed"] == 0 else 1


def cmd_canary_error(args: argparse.Namespace) -> int:
    payload = build_canary_payload(
        zerocopy_sha=args.zerocopy_sha,
        anneal_sha=args.anneal_sha,
        run_url=args.run_url,
        result=None,
        error_message=args.error,
    )
    _write_status_file(args.status_out, json.dumps(payload, indent=2) + "\n")
    return 0


def cmd_apply_pin(args: argparse.Namespace) -> int:
    current = load_pin(args.pin)
    target = validate_pin_data(
        {
            "version": args.version,
            "release-tag": args.release_tag,
            "crate-sha256": args.crate_sha256,
            "toolchain-tag": args.toolchain_tag,
            "toolchain-asset": args.toolchain_asset,
            "toolchain-sha256": args.toolchain_sha256,
        },
        label="apply-pin arguments",
    )
    cur_key = parse_semver(current.version)
    tgt_key = parse_semver(target.version)
    if tgt_key < cur_key:
        raise PinError(
            f"refusing to downgrade Anneal pin from {current.version} to {target.version}"
        )
    if tgt_key == cur_key and target != current:
        raise PinError(
            f"refusing to overwrite digests for already-pinned version {current.version}"
        )
    if target != current:
        original = args.pin.read_text(encoding="utf-8")
        args.pin.write_text(render_updated_pin_text(original, target), encoding="utf-8")
    return 0


def cmd_roll(args: argparse.Namespace) -> int:
    current = load_pin(args.pin)
    token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN") or None
    latest = resolve_latest_pin(token=token, timeout=args.timeout)

    current_key = parse_semver(current.version)
    latest_key = parse_semver(latest.version)
    if latest_key < current_key and not args.allow_downgrade:
        raise PinError(
            f"refusing to downgrade Anneal pin from {current.version} to {latest.version}"
        )
    if latest_key == current_key and latest != current:
        raise PinError(
            f"upstream digest or metadata changed for already-pinned version "
            f"{current.version}: current={current.to_toml_dict()} vs "
            f"resolved={latest.to_toml_dict()}"
        )

    updated = latest != current
    if updated and not args.check_only:
        original = args.pin.read_text(encoding="utf-8")
        args.pin.write_text(render_updated_pin_text(original, latest), encoding="utf-8")

    _write_kv_file(
        args.github_output,
        {
            "updated": "true" if updated else "false",
            "version": latest.version,
            "release_tag": latest.release_tag,
            "crate_sha256": latest.crate_sha256,
            "toolchain_tag": latest.toolchain_tag,
            "toolchain_asset": latest.toolchain_asset,
            "toolchain_sha256": latest.toolchain_sha256,
        },
    )
    print(
        json.dumps(
            {
                "updated": updated,
                "previous_version": current.version,
                "version": latest.version,
                "release_tag": latest.release_tag,
                "toolchain_tag": latest.toolchain_tag,
            },
            indent=2,
        )
    )
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)

    p_val = sub.add_parser("validate", help="Validate ci/pins/anneal-pin.toml")
    p_val.add_argument("--pin", type=Path, default=Path("ci/pins/anneal-pin.toml"))
    p_val.add_argument("--json", action="store_true")
    p_val.set_defaults(func=cmd_validate)

    p_ext = sub.add_parser(
        "extract-crate",
        help="Download, SHA-256-verify, cross-check exocrate metadata, and extract .crate",
    )
    p_ext.add_argument("--pin", type=Path, default=Path("ci/pins/anneal-pin.toml"))
    p_ext.add_argument("--dest-dir", type=Path, required=True)
    p_ext.add_argument("--timeout", type=int, default=180)
    p_ext.set_defaults(func=cmd_extract_crate)

    p_setup = sub.add_parser(
        "fetch-and-setup",
        help="Download + SHA-256-verify pinned toolchain archive and run setup",
    )
    p_setup.add_argument("--pin", type=Path, default=Path("ci/pins/anneal-pin.toml"))
    p_setup.add_argument("--cli", type=Path, required=True)
    p_setup.add_argument("--cache-dir", type=Path, required=True)
    p_setup.add_argument("--verify-crate", action="store_true")
    p_setup.add_argument("--timeout", type=int, default=600)
    p_setup.set_defaults(func=cmd_fetch_and_setup)

    p_ver = sub.add_parser("verify", help="Verify zerocopy/proofs units")
    p_ver.add_argument("--proofs-dir", type=Path, default=Path("zerocopy/proofs"))
    p_ver.add_argument("--cli", type=Path, default=Path("cargo-anneal"))
    p_ver.add_argument("--cache-dir", type=Path, default=None)
    p_ver.add_argument("--unit", action="append", default=[])
    p_ver.add_argument("--jobs", type=int, default=4)
    p_ver.add_argument("--timeout", type=int, default=600)
    p_ver.add_argument("--status-out", type=Path, default=None)
    p_ver.add_argument("--canary-schema", action="store_true")
    p_ver.add_argument("--zerocopy-sha", default="")
    p_ver.add_argument("--anneal-sha", default="")
    p_ver.add_argument("--run-url", default="")
    p_ver.set_defaults(func=cmd_verify)

    p_err = sub.add_parser(
        "canary-error",
        help="Emit an error anneal_head_canary.v1 status artifact when build fails",
    )
    p_err.add_argument("--status-out", type=Path, required=True)
    p_err.add_argument("--zerocopy-sha", required=True)
    p_err.add_argument("--anneal-sha", required=True)
    p_err.add_argument("--run-url", required=True)
    p_err.add_argument("--error", required=True)
    p_err.set_defaults(func=cmd_canary_error)

    p_apply = sub.add_parser(
        "apply-pin",
        help="Validate and apply an already-verified release pin to ci/pins/anneal-pin.toml",
    )
    p_apply.add_argument("--pin", type=Path, default=Path("ci/pins/anneal-pin.toml"))
    p_apply.add_argument("--version", required=True)
    p_apply.add_argument("--release-tag", required=True)
    p_apply.add_argument("--crate-sha256", required=True)
    p_apply.add_argument("--toolchain-tag", required=True)
    p_apply.add_argument("--toolchain-asset", required=True)
    p_apply.add_argument("--toolchain-sha256", required=True)
    p_apply.set_defaults(func=cmd_apply_pin)

    p_roll = sub.add_parser(
        "roll", help="Query latest published google/anneal release and update pin"
    )
    p_roll.add_argument("--pin", type=Path, default=Path("ci/pins/anneal-pin.toml"))
    p_roll.add_argument("--check-only", action="store_true")
    p_roll.add_argument("--allow-downgrade", action="store_true")
    p_roll.add_argument("--github-output", type=Path, default=None)
    p_roll.add_argument("--timeout", type=int, default=180)
    p_roll.set_defaults(func=cmd_roll)

    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        return args.func(args)
    except PinError as exc:
        sys.stderr.write(f"error: {exc}\n")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
