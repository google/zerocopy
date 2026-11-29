# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Read-only repository snapshots (`FilesystemRepoView`, `GitRevRepoView`)."""

from __future__ import annotations

from dataclasses import asdict, dataclass
import os
from pathlib import Path
import re
import subprocess
from typing import Protocol


TRIPWIRES_REL = "anneal/trusted/rustc-capture/src/tripwires.rs"
TRUSTED_DIR_REL = "anneal/trusted"
MIR_SEMANTICS_DIR_REL = "anneal/trusted/lean/Trusted/MirSemantics"
LEAN_MIR_SEMANTICS_ROOT_REL = "anneal/trusted/lean/Trusted/MirSemantics.lean"
PRUNE_DIRS = frozenset({".git", ".lake", "target"})
VALID_BUG_STATUSES = frozenset({"needs_human_review", "open", "triaged", "mitigated_phase0", "fixed"})
BUG_ID_RE = re.compile(r"^(?:ITREE|DIFF|RT|LMIRI|MINIRUST)-[A-Z][A-Z0-9_]*-[0-9a-f]{12}$")
BUG_ID_INNER_RE = re.compile(r"\b(?:ITREE|DIFF|RT|LMIRI|MINIRUST)-[A-Z][A-Z0-9_]*-[0-9a-f]{12}\b")
PUBLIC_ISSUE_URL_RE = re.compile(r"^https://github\.com/google/zerocopy/issues/[1-9][0-9]*$")
DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
REGRESSION_TEST_RE = re.compile(
    r"^((?:anneal/tests/[A-Za-z0-9_.-]+/[A-Za-z0-9_./-]+\.rs"
    r"|anneal/ci/test_[A-Za-z0-9_]+\.py))::([A-Za-z_][A-Za-z0-9_]*)$"
)
PHASE0_TEST_FILE_RE = re.compile(
    r"^anneal/tests/(?:rustc-capture|itree_diff)/tests/"
    r"[A-Za-z0-9_-]*?(?:tripwire|phase0)[A-Za-z0-9_-]*(?:\.rs|/main\.rs)$"
)


def is_lean_mir_semantics_rel(rel: str) -> bool:
    """Return True iff `rel` is `Trusted/MirSemantics.lean` or a submodule."""
    return rel == LEAN_MIR_SEMANTICS_ROOT_REL or (
        rel.startswith(f"{MIR_SEMANTICS_DIR_REL}/") and rel.endswith(".lean")
    )


@dataclass(frozen=True)
class TripwireEntry:
    """Parsed metadata for one Phase-0 tripwire declaration."""
    bug_id: str; issue: str; owner: str; added_date: str
    scope: str; rationale: str; regression_test: str
    layer: str; is_synthetic_selftest: bool; source_path: str
    activation: str = ""
    predicate: str = ""


@dataclass(frozen=True)
class PolicyReport:
    """Structured outcome returned by check modes."""
    ok: bool
    mode: str
    errors: tuple[str, ...]
    warnings: tuple[str, ...] = ()
    active_production_tripwires: tuple[str, ...] = ()
    synthetic_selftest_tripwires: tuple[str, ...] = ()
    isolated_tripwire_surface: bool = False
    requires_full_semantic_review: bool = False

    def to_json(self) -> dict[str, object]:
        return asdict(self)


class RepoView(Protocol):
    """Read-only abstraction over working-tree or Git-object snapshots."""
    def read_text(self, rel_path: str) -> str | None: ...
    def is_regular_file(self, rel_path: str) -> tuple[bool, str | None]: ...
    def list_files(self, prefix: str, suffixes: tuple[str, ...]) -> list[str]: ...


def validate_git_ref(rev: str) -> None:
    """Reject empty refs, option-like strings, or whitespace/control chars."""
    if not rev or rev.startswith("-") or any(c.isspace() or ord(c) < 32 or ord(c) == 127 for c in rev):
        raise RuntimeError(f"invalid Git revision specifier: {rev!r}")


def git_output(repo_root: Path, args: list[str]) -> str:
    """Run read-only `git` in `repo_root` with all `GIT_*` env vars stripped."""
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    try:
        res = subprocess.run(
            ["git", "-C", str(repo_root), *args],
            capture_output=True, text=True, encoding="utf-8", env=env,
        )
    except UnicodeDecodeError as exc:
        raise RuntimeError(f"git {' '.join(args)} returned non-UTF-8 output: {exc}") from exc
    if res.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} failed: {res.stderr.strip() or res.stdout.strip()}")
    return res.stdout


def git_changed_files(repo_root: Path, base: str, head: str | None) -> list[str]:
    """List paths changed relative to exact `base` (`--no-renames`)."""
    validate_git_ref(base)
    if head is not None:
        validate_git_ref(head)
        raw = git_output(repo_root, ["diff", "--no-renames", "-z", "--name-only", base, head, "--"])
        return sorted({p for p in raw.split("\0") if p})
    tracked = git_output(repo_root, ["diff", "--no-renames", "-z", "--name-only", base, "--"])
    untracked = git_output(repo_root, ["ls-files", "--others", "--exclude-standard", "-z"])
    return sorted({p for p in (tracked + untracked).split("\0") if p})


def find_repo_root(explicit: Path | None) -> Path:
    """Locate the repository root containing `anneal/`."""
    if explicit is not None:
        return explicit.resolve()
    for base in (Path.cwd(), Path(__file__).resolve()):
        for cand in (base, *base.parents):
            if (cand / TRIPWIRES_REL).is_file():
                return cand
    raise RuntimeError("unable to locate repository root containing anneal/")


def _is_boundary_escape(rel_path: str) -> bool:
    p = Path(rel_path)
    return ".." in p.parts or p.is_absolute()


class FilesystemRepoView:
    """RepoView reading checked-out files with strict symlink rejection."""
    def __init__(self, repo_root: Path) -> None:
        self.repo_root = repo_root

    def is_regular_file(self, rel_path: str) -> tuple[bool, str | None]:
        if _is_boundary_escape(rel_path):
            return False, f"path escapes repository boundary: {rel_path!r}"
        target = self.repo_root / rel_path
        if target.is_symlink():
            return False, f"symlink forbidden: {rel_path}"
        for ancestor in target.parents:
            if ancestor == self.repo_root:
                break
            if ancestor.is_symlink():
                return False, f"symlink ancestor component in {rel_path}"
        return (True, None) if target.is_file() else (False, f"missing regular file: {rel_path}")

    def read_text(self, rel_path: str) -> str | None:
        if not self.is_regular_file(rel_path)[0]:
            return None
        try:
            return (self.repo_root / rel_path).read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            return None

    def list_files(self, prefix: str, suffixes: tuple[str, ...]) -> list[str]:
        base = self.repo_root / prefix
        if not base.is_dir():
            return []
        found: list[str] = []
        for dirpath, dirnames, filenames in os.walk(base, followlinks=False):
            dirnames[:] = sorted(d for d in dirnames if d not in PRUNE_DIRS)
            cur = Path(dirpath)
            found.extend(str((cur / d).relative_to(self.repo_root)) for d in dirnames if (cur / d).is_symlink())
            for fn in sorted(filenames):
                fp = cur / fn
                rel = str(fp.relative_to(self.repo_root))
                if fp.is_symlink() or rel.endswith(suffixes):
                    found.append(rel)
        return sorted(found)


class GitRevRepoView:
    """RepoView reading immutable Git tree/blob objects for `rev`."""
    def __init__(self, repo_root: Path, rev: str) -> None:
        self.repo_root, self.rev, self._modes = repo_root, rev, None

    def _load_tree(self) -> dict[str, str]:
        if self._modes is None:
            validate_git_ref(self.rev)
            raw = git_output(self.repo_root, ["ls-tree", "-r", "-z", "--end-of-options", self.rev])
            self._modes = {
                path: meta.split(" ", 1)[0]
                for rec in raw.split("\0") if rec for meta, path in (rec.split("\t", 1),)
            }
        return self._modes

    def is_regular_file(self, rel_path: str) -> tuple[bool, str | None]:
        if _is_boundary_escape(rel_path):
            return False, f"path escapes repository boundary: {rel_path!r}"
        mode = self._load_tree().get(rel_path)
        if mode is None:
            return False, f"missing regular file at {self.rev}: {rel_path}"
        if mode in ("120000", "160000"):
            return False, f"forbidden symlink/submodule mode ({mode}): {rel_path}"
        return (True, None) if mode.startswith("100") else (False, f"unexpected Git mode ({mode}): {rel_path}")

    def read_text(self, rel_path: str) -> str | None:
        if not self.is_regular_file(rel_path)[0]:
            return None
        try:
            return git_output(self.repo_root, ["show", "--end-of-options", f"{self.rev}:{rel_path}"])
        except RuntimeError:
            return None

    def list_files(self, prefix: str, suffixes: tuple[str, ...]) -> list[str]:
        modes, norm = self._load_tree(), prefix.rstrip("/") + "/"
        return [p for p in sorted(modes) if p.startswith(norm) and (modes[p] in ("120000", "160000") or p.endswith(suffixes))]
