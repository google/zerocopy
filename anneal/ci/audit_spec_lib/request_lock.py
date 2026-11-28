# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Result types and baseline/mutant request locking."""

from __future__ import annotations

from dataclasses import dataclass
import os
from pathlib import Path
from typing import Any

import anneal_ci_lib

from .constants import (
    AUTHORED_ROLES,
    CASE_NAME_RE,
    COMPILATION_DEFAULTS,
    COMPILATION_PROGRAM_KEYS,
    DEFAULT_SPECIFICATION,
    DEFAULT_THEOREM,
    LEAN_IDENT_RE,
    PROOF_SOURCE_KEYS,
)


@dataclass(frozen=True)
class PoleAClassification:
    """Result of classifying a Pole A `cargo-anneal verify` invocation."""

    clean_reject: bool
    classification: str
    status: str | None
    phase: str | None
    reason: str | None
    detail: str
    returncode: int


@dataclass(frozen=True)
class LeanRefuteCheck:
    """Result of kernel-checking a Pole B or non-vacuity Lean module.

    `infrastructure_error` marks failures to stage or run the check, which say
    nothing about the specification.
    """

    passed: bool
    axioms: tuple[str, ...]
    kernel_replayed: bool
    infrastructure_error: bool
    detail: str


@dataclass(frozen=True)
class CaseResult:
    """Structured dual-polar adequacy outcome for one target/mutant case."""

    name: str
    baseline_verified: bool | None
    spec_locked: bool
    pre_non_vacuous: bool | None
    pole_a_clean_reject: bool
    pole_b_refuted: bool
    dual_polar_adequate: bool
    classification: str
    detail: str
    pole_a: dict[str, Any]
    pole_b: dict[str, Any]
    nonvacuity: dict[str, Any] | None = None


@dataclass(frozen=True)
class LockedRequest:
    """The parts of a verify request that the spec lock compares."""

    path: Path
    schema_version: Any
    scope: Any
    compilation: dict[str, Any]
    specification: str
    theorem: str
    specification_module: str
    theorem_module: str
    # module -> (role, sha256)
    sources: dict[str, tuple[str, str]]
    # Directories holding the request's inputs.
    input_dirs: tuple[Path, ...] = ()

    @property
    def scope_kind(self) -> Any:
        return self.scope.get("kind") if isinstance(self.scope, dict) else None

    def modules(self, role: str) -> tuple[str, ...]:
        return tuple(m for m, (r, _) in self.sources.items() if r == role)


def _fail_check(detail: str, *, infrastructure: bool = False) -> LeanRefuteCheck:
    return LeanRefuteCheck(
        passed=False,
        axioms=(),
        kernel_replayed=False,
        infrastructure_error=infrastructure,
        detail=detail,
    )


def _source_starts_with_module_keyword(text: str) -> bool:
    """Return whether Lean source begins with `module` (matching `stage.rs`)."""
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
            continue
        if text.startswith("--", i):
            nl = text.find("\n", i)
            i = n if nl == -1 else nl + 1
            continue
        if text.startswith("/-", i):
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            continue
        break
    return (
        text.startswith("module", i)
        and (i + 6 == n or text[i + 6].isspace())
    )


def is_lean_ident(raw: str) -> bool:
    """Return whether `raw` is a plain dotted Lean identifier."""
    return isinstance(raw, str) and LEAN_IDENT_RE.fullmatch(raw) is not None


def is_valid_case_name(raw: str) -> bool:
    """Return whether `raw` is safe to use as an artifacts subdirectory."""
    return (
        isinstance(raw, str)
        and raw not in (".", "..")
        and CASE_NAME_RE.fullmatch(raw) is not None
    )


def _module_of_decl(decl: str, label: str) -> str:
    if "." not in decl:
        raise RuntimeError(
            f"{label} must be a qualified Lean declaration name: {decl!r}"
        )
    return decl.rsplit(".", 1)[0]


def _optional_module(proof: dict[str, Any], key: str, decl: str) -> str:
    raw = proof.get(key)
    if raw is None:
        return _module_of_decl(decl, f"proof.{key.removesuffix('_module')}")
    if not is_lean_ident(raw):
        raise RuntimeError(f"invalid proof.{key}: {raw!r}")
    return raw


def _walk_without_symlinks(base: Path, rel: Path, label: str) -> Path:
    """Join `rel` onto `base`, rejecting escapes and symlinked components.

    Every component is checked before anything is resolved, so a symlink that
    happens to point back inside `base` is still rejected.
    """
    if rel.is_absolute() or not rel.parts or ".." in rel.parts:
        raise RuntimeError(f"{label} must be a relative path below its root: {rel}")
    cur = base
    for part in rel.parts:
        cur = cur / part
        if cur.is_symlink():
            raise RuntimeError(f"{label} has a symlinked path component: {cur}")
    return cur


def load_locked_request(path: Path) -> LockedRequest:
    """Parse a verify request strictly and hash its authored sources."""
    data = anneal_ci_lib.load_strict_json_object(path, "request")
    proof = data.get("proof")
    if not isinstance(proof, dict):
        raise RuntimeError(f"missing proof object in {path}")
    compilation = data.get("compilation")
    if not isinstance(compilation, dict):
        raise RuntimeError(f"missing compilation object in {path}")

    spec_decl = proof.get("specification", DEFAULT_SPECIFICATION)
    theorem_decl = proof.get("theorem", DEFAULT_THEOREM)
    for key, decl in (("specification", spec_decl), ("theorem", theorem_decl)):
        if not is_lean_ident(decl):
            raise RuntimeError(f"invalid proof.{key} in {path}: {decl!r}")
    spec_module = _optional_module(proof, "specification_module", spec_decl)
    theorem_module = _optional_module(proof, "theorem_module", theorem_decl)

    source_root = proof.get("source_root")
    if not isinstance(source_root, str) or not source_root:
        raise RuntimeError(f"invalid proof.source_root in {path}")
    req_dir = path.parent.resolve(strict=True)
    proof_root = Path(os.path.normpath(req_dir / source_root))
    if proof_root.is_symlink() or not proof_root.is_dir():
        raise RuntimeError(
            f"proof.source_root must be a regular directory: {proof_root}"
        )
    proof_root_real = proof_root.resolve(strict=True)

    raw_sources = proof.get("sources")
    if not isinstance(raw_sources, list):
        raise RuntimeError(f"invalid proof.sources in {path}")
    sources: dict[str, tuple[str, str]] = {}
    for entry in raw_sources:
        if not isinstance(entry, dict) or set(entry) != PROOF_SOURCE_KEYS:
            raise RuntimeError(f"malformed proof source entry in {path}: {entry!r}")
        mod, rel, role = entry["module"], entry["path"], entry["role"]
        if not isinstance(mod, str) or not is_lean_ident(mod):
            raise RuntimeError(f"invalid proof source module name: {mod!r}")
        if role not in AUTHORED_ROLES:
            raise RuntimeError(f"invalid role {role!r} for module {mod}")
        if not isinstance(rel, str) or not rel:
            raise RuntimeError(f"invalid path for module {mod}: {rel!r}")
        if mod in sources:
            raise RuntimeError(f"duplicate proof source module {mod} in {path}")
        src_path = _walk_without_symlinks(proof_root, Path(rel), f"source of {mod}")
        if not src_path.resolve(strict=True).is_relative_to(proof_root_real):
            raise RuntimeError(f"source of {mod} escapes proof.source_root")
        sources[mod] = (
            role,
            anneal_ci_lib.sha256_file(
                src_path, reject_symlink=True, missing_label=f"source of {mod}"
            ),
        )
    input_dirs = [req_dir, proof_root_real]
    comp_root = compilation.get("source_root")
    if isinstance(comp_root, str) and comp_root:
        input_dirs.append(Path(os.path.normpath(req_dir / comp_root)))
    locked = LockedRequest(
        path=path,
        schema_version=data.get("schema_version"),
        scope=data.get("scope"),
        compilation=_semantic_compilation(compilation),
        specification=spec_decl,
        theorem=theorem_decl,
        specification_module=spec_module,
        theorem_module=theorem_module,
        sources=sources,
        input_dirs=tuple(input_dirs),
    )
    if spec_module not in locked.modules("specification"):
        raise RuntimeError(
            f"specification module {spec_module} declaring {spec_decl} is not "
            f"a `specification` source in {path}"
        )
    if theorem_module not in locked.modules("proof"):
        raise RuntimeError(
            f"theorem module {theorem_module} is not a `proof` source in {path}"
        )
    return locked


def _semantic_compilation(compilation: dict[str, Any]) -> dict[str, Any]:
    out = {
        k: v for k, v in compilation.items() if k not in COMPILATION_PROGRAM_KEYS
    }
    for key, default in COMPILATION_DEFAULTS.items():
        out.setdefault(key, default)
    cfg = out.get("cfg")
    if isinstance(cfg, list) and all(isinstance(c, str) for c in cfg):
        out["cfg"] = sorted(set(cfg))
    return out


def lock_requests(
    baseline_request: Path | None,
    mutant_request: Path,
) -> tuple[tuple[LockedRequest, LockedRequest] | None, str]:
    """Return `(baseline, mutant)` if they only differ in the program."""
    if baseline_request is None:
        return None, "a baseline request is required to lock the spec"
    try:
        base = load_locked_request(baseline_request)
        mut = load_locked_request(mutant_request)
    except RuntimeError as exc:
        return None, f"invalid request: {exc}"
    for label, b_val, m_val in (
        ("schema_version", base.schema_version, mut.schema_version),
        ("scope", base.scope, mut.scope),
        ("semantic compilation flags", base.compilation, mut.compilation),
        ("proof.specification", base.specification, mut.specification),
        ("proof.theorem", base.theorem, mut.theorem),
        (
            "proof.specification_module",
            base.specification_module,
            mut.specification_module,
        ),
        ("proof.theorem_module", base.theorem_module, mut.theorem_module),
    ):
        if b_val != m_val:
            return None, f"{label} mismatch between baseline and mutant requests"
    base_roles = {m: r for m, (r, _) in base.sources.items()}
    mut_roles = {m: r for m, (r, _) in mut.sources.items()}
    if base_roles != mut_roles:
        return None, "authored source modules or roles differ from the baseline"
    for mod, (role, sha) in mut.sources.items():
        if base.sources[mod][1] != sha:
            what = "specification" if role == "specification" else "shipped proof"
            return None, f"{what} source SHA-256 mismatch vs baseline ({mod})"
    return (base, mut), f"spec locked against baseline ({mut.specification})"


def verify_spec_lock(
    baseline_request: Path | None,
    mutant_request: Path,
) -> tuple[bool, str]:
    """Ensure baseline and mutant agree on everything but the Rust program.

    A baseline is required: without one there is nothing to lock against.
    """
    locked, msg = lock_requests(baseline_request, mutant_request)
    return locked is not None, msg
