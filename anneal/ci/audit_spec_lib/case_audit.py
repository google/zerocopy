# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Per-case orchestration of the dual-polar audit."""

from __future__ import annotations

from dataclasses import asdict
import os
from pathlib import Path
import shutil
import subprocess
from typing import Any, Sequence

import anneal_ci_lib

from .constants import (
    ARTIFACT_MARKER,
    CLEAN_VERIFIED_STATUS,
    CONCRETE_REFUTE_MODULE,
    SEMANTIC_INADEQUATE,
)
from .sandbox import (
    LeanSandbox,
    SandboxRunner,
)
from .request_lock import (
    CaseResult,
    is_lean_ident,
    is_valid_case_name,
    lock_requests,
)
from .pole_a import (
    _pole_a,
    classify_pole_a_result,
)
from .lean_checks import (
    _render_nonvacuity_claim_module,
    run_lean_verification_module,
)


def _baseline_failures(
    proc: Any, receipt: dict[str, Any], scope_kind: Any
) -> list[str]:
    expected = CLEAN_VERIFIED_STATUS.get(scope_kind)
    if expected is None:
        return [f"unknown scope.kind {scope_kind!r}"]
    return anneal_ci_lib.validate_receipt_v3_envelope(
        receipt, returncode=proc.returncode, expected_status=expected
    )


def _check_artifacts_dir(case_art: Path, inputs: Sequence[Path]) -> None:
    """Refuse artifact directories that hold inputs or unrelated files.

    The case directory is recursively replaced on each run, so it must not
    equal or contain any request, source, or witness path, and an existing
    non-empty directory is only replaced if an earlier run marked it.
    """
    case_real = Path(os.path.realpath(case_art))
    for raw in inputs:
        inp = Path(os.path.realpath(raw))
        if inp == case_real or inp.is_relative_to(case_real):
            raise ValueError(
                f"artifacts directory {case_art} would overwrite input {raw}"
            )
    if (
        case_art.is_dir()
        and any(case_art.iterdir())
        and not (case_art / ARTIFACT_MARKER).is_file()
    ):
        raise ValueError(
            f"refusing to replace existing non-audit directory {case_art}"
        )


def default_source_roots(
    theory_root: Path, trusted_lean_root: Path | None = None
) -> tuple[Path, ...]:
    """Return `(theory_root, trusted_lean_root?)` for staging Lean deps."""
    if trusted_lean_root is None:
        cand = theory_root.parent / "trusted" / "lean"
        trusted_lean_root = cand if cand.is_dir() else None
    roots = [theory_root.resolve()]
    if trusted_lean_root is not None:
        roots.append(trusted_lean_root.resolve())
    return tuple(roots)


def audit_case(
    *,
    name: str,
    baseline_request: Path | None,
    mutant_request: Path,
    pole_b_path: Path,
    pole_b_decl: str = "PoleBRefute.refute",
    nonvacuity_path: Path | None = None,
    nonvacuity_decl: str = "NonVacuity.witness",
    cli: Path,
    capture: Path,
    sysroot: Path,
    lean: Path,
    theory_root: Path,
    artifacts_root: Path,
    trusted_lean_root: Path | None = None,
    sandbox: SandboxRunner | None = None,
    lean_memory_mb: int | None = None,
    timeout: float = 600.0,
) -> CaseResult:
    """Execute a complete dual-polar audit case and return structured result.

    Raises `SandboxUnavailable` when `sandbox` is omitted and no `bwrap`
    sandbox works: user witnesses are never elaborated unsandboxed.
    """
    if not is_valid_case_name(name):
        raise ValueError(f"invalid case name: {name!r}")
    for label, decl in (
        ("pole_b_decl", pole_b_decl),
        ("nonvacuity_decl", nonvacuity_decl),
    ):
        if not is_lean_ident(decl):
            raise ValueError(f"invalid {label}: {decl!r}")
    art_root = artifacts_root.resolve()
    case_art = artifacts_root / name
    if (
        case_art.resolve() == art_root
        or not case_art.resolve().is_relative_to(art_root)
    ):
        raise ValueError(f"case directory escapes artifacts root: {name!r}")

    def result(
        classification: str,
        detail: str,
        *,
        spec_locked: bool = True,
        baseline_verified: bool | None = None,
        pre_non_vacuous: bool | None = None,
        pole_a: dict[str, Any] | None = None,
        pole_b: dict[str, Any] | None = None,
        nonvacuity: dict[str, Any] | None = None,
        pole_a_clean: bool = False,
        pole_b_refuted: bool = False,
    ) -> CaseResult:
        return CaseResult(
            name=name,
            baseline_verified=baseline_verified,
            spec_locked=spec_locked,
            pre_non_vacuous=pre_non_vacuous,
            pole_a_clean_reject=pole_a_clean,
            pole_b_refuted=pole_b_refuted,
            dual_polar_adequate=pole_a_clean and pole_b_refuted,
            classification=classification,
            detail=detail,
            pole_a=pole_a or {},
            pole_b=pole_b or {},
            nonvacuity=nonvacuity,
        )

    if nonvacuity_path is None:
        return result(
            "nonvacuity_missing",
            "a non-vacuity witness is required for an adequacy verdict",
            spec_locked=False,
        )
    pair, lock_msg = lock_requests(baseline_request, mutant_request)
    if pair is None:
        return result("spec_unlocked", lock_msg, spec_locked=False)
    assert baseline_request is not None
    base_locked, locked = pair
    _check_artifacts_dir(
        case_art,
        (
            *base_locked.input_dirs,
            *locked.input_dirs,
            pole_b_path,
            nonvacuity_path,
        ),
    )
    if sandbox is None:
        sandbox = LeanSandbox.probe()
    source_roots = default_source_roots(theory_root, trusted_lean_root)

    allowed_user_imports = frozenset(locked.modules("specification"))
    proof_modules = tuple(
        dict.fromkeys(("Proof", locked.theorem_module, *locked.modules("proof")))
    )

    base_art = case_art / "baseline"
    mut_art = case_art / "mutant"
    if (case_art / ARTIFACT_MARKER).is_file():
        shutil.rmtree(case_art)
    case_art.mkdir(parents=True, exist_ok=True)
    (case_art / ARTIFACT_MARKER).write_text("", encoding="utf-8")

    verify_extra = ["--export-lean-lib"]
    if lean_memory_mb is not None:
        verify_extra.extend(["--lean-memory-mb", str(max(4096, lean_memory_mb))])

    try:
        proc_b, receipt_b = anneal_ci_lib.run_cargo_anneal_verify(
            cli=cli,
            request_path=baseline_request,
            cwd=baseline_request.parent,
            capture=capture,
            sysroot=sysroot,
            lean=lean,
            artifacts_dir=base_art,
            extra_flags=verify_extra,
            timeout=timeout,
            log_prefix=case_art / "baseline",
            label=f"{name}-baseline",
        )
    except (
        RuntimeError,
        OSError,
        subprocess.TimeoutExpired,
        UnicodeDecodeError,
    ) as exc:
        return result("baseline_failed", str(exc)[:400], baseline_verified=False)
    baseline_errs = _baseline_failures(proc_b, receipt_b, locked.scope_kind)
    if baseline_errs:
        return result(
            "baseline_failed",
            f"baseline verification failed: {', '.join(baseline_errs)}",
            baseline_verified=False,
        )

    pre_non_vacuous: bool | None = None
    nonvac_info: dict[str, Any] | None = None
    spec_decl = locked.specification
    spec_mod = locked.specification_module
    base_expected_path = base_art / "generated/Expected.lean"
    base_expected_text = (
        base_expected_path.read_text(encoding="utf-8")
        if base_expected_path.is_file()
        else ""
    )
    is_v2 = (
        "UnitTheoremV2" in base_expected_text
        or "CrateTheoremV2" in base_expected_text
    )
    nv_bridge = (
        "specsPreInhabitedV2_forall_getElem?"
        if is_v2
        else "specsPreInhabited_forall_getElem?"
    )
    nv_check = run_lean_verification_module(
        artifacts_dir=base_art,
        source_roots=source_roots,
        lean_bin=lean,
        sandbox=sandbox,
        user_module_file=nonvacuity_path,
        user_module_name="NonVacuity",
        user_decl=nonvacuity_decl,
        expected_claim_type="_root_.AuditSpecNvClaim.claim",
        inspector_spec=(
            "nv_claim",
            "AuditSpecNvClaim.claim@AuditSpecNvClaim",
            f"{spec_decl}@{spec_mod}",
            "Captured.program@Captured",
        ),
        allowed_user_imports=allowed_user_imports,
        extra_verify_imports=("Captured", spec_mod, CONCRETE_REFUTE_MODULE),
        check_module_name="NonVacuityVerify",
        lean_memory_mb=lean_memory_mb,
        timeout=timeout,
        claim_module_name="AuditSpecNvClaim",
        claim_module_renderer=lambda mod_mode: _render_nonvacuity_claim_module(
            is_module_mode=mod_mode,
            spec_mod=spec_mod,
            spec_decl=spec_decl,
            is_v2=is_v2,
        ),
        verify_proof_expr=(
            f"_root_.Anneal.Diag.ConcreteRefute.{nv_bridge} "
            f"_root_.{nonvacuity_decl}"
        ),
    )
    pre_non_vacuous = nv_check.passed
    nonvac_info = asdict(nv_check)
    if not nv_check.passed:
        return result(
            "nonvacuity_error" if nv_check.infrastructure_error else "pre_vacuous",
            nv_check.detail,
            baseline_verified=True,
            pre_non_vacuous=None if nv_check.infrastructure_error else False,
            nonvacuity=nonvac_info,
        )

    cmd_m = anneal_ci_lib.build_cargo_anneal_verify_cmd(
        cli=cli,
        request_path=mutant_request,
        capture=capture,
        sysroot=sysroot,
        lean=lean,
        artifacts_dir=mut_art,
        extra_flags=verify_extra,
    )
    child_env = anneal_ci_lib.strip_actions_env(None, include_oidc=True)
    try:
        proc_m = subprocess.run(
            cmd_m,
            cwd=mutant_request.parent,
            env=child_env,
            capture_output=True,
            timeout=timeout,
            check=False,
        )
    except subprocess.TimeoutExpired as exc:
        out_raw = exc.stdout if isinstance(exc.stdout, bytes) else (
            (exc.stdout or "").encode("utf-8", errors="replace")
        )
        err_raw = exc.stderr if isinstance(exc.stderr, bytes) else (
            (exc.stderr or "").encode("utf-8", errors="replace")
        )
        (case_art / "mutant.stdout").write_text(
            out_raw.decode("utf-8", errors="replace"), encoding="utf-8"
        )
        (case_art / "mutant.stderr").write_text(
            err_raw.decode("utf-8", errors="replace"), encoding="utf-8"
        )
        pole_a = _pole_a(
            False,
            "resource_limit",
            {},
            f"Pole A verification timed out after {timeout}s",
            -1,
        )
        return result(
            pole_a.classification,
            pole_a.detail,
            baseline_verified=True,
            pre_non_vacuous=pre_non_vacuous,
            pole_a=asdict(pole_a),
            nonvacuity=nonvac_info,
        )
    except OSError as exc:
        pole_a = _pole_a(
            False,
            "unexpected_failure",
            {},
            f"Pole A execution failed: {exc}"[:400],
            -1,
        )
        return result(
            pole_a.classification,
            pole_a.detail,
            baseline_verified=True,
            pre_non_vacuous=pre_non_vacuous,
            pole_a=asdict(pole_a),
            nonvacuity=nonvac_info,
        )
    (case_art / "mutant.stdout").write_text(
        proc_m.stdout.decode("utf-8", errors="replace"), encoding="utf-8"
    )
    (case_art / "mutant.stderr").write_text(
        proc_m.stderr.decode("utf-8", errors="replace"), encoding="utf-8"
    )
    try:
        m_stdout = proc_m.stdout.decode("utf-8")
        m_stderr = proc_m.stderr.decode("utf-8")
    except UnicodeDecodeError as exc:
        pole_a = _pole_a(
            False,
            "malformed_output",
            {},
            f"Pole A invalid UTF-8 output (exit {proc_m.returncode}): {exc}",
            proc_m.returncode,
        )
        return result(
            pole_a.classification,
            pole_a.detail,
            baseline_verified=True,
            pre_non_vacuous=pre_non_vacuous,
            pole_a=asdict(pole_a),
            nonvacuity=nonvac_info,
        )
    pole_a = classify_pole_a_result(proc_m.returncode, m_stdout, m_stderr)
    pole_a_dict = asdict(pole_a)
    if not pole_a.clean_reject:
        return result(
            pole_a.classification,
            pole_a.detail,
            baseline_verified=True,
            pre_non_vacuous=pre_non_vacuous,
            pole_a=pole_a_dict,
            nonvacuity=nonvac_info,
        )

    pole_b = run_lean_verification_module(
        artifacts_dir=mut_art,
        source_roots=source_roots,
        lean_bin=lean,
        sandbox=sandbox,
        user_module_file=pole_b_path,
        user_module_name="PoleBRefute",
        user_decl=pole_b_decl,
        expected_claim_type="¬ _root_.Expected.claim",
        inspector_spec=("not_claim", "Expected.claim@Expected"),
        allowed_user_imports=allowed_user_imports,
        check_module_name="PoleBVerify",
        lean_memory_mb=lean_memory_mb,
        timeout=timeout,
        forbidden_modules=proof_modules,
    )
    pole_b_dict = asdict(pole_b)
    if not pole_b.passed:
        return result(
            "pole_b_error" if pole_b.infrastructure_error else "vacuous_spec_false_kill",
            pole_b.detail,
            baseline_verified=True,
            pre_non_vacuous=pre_non_vacuous,
            pole_a=pole_a_dict,
            pole_b=pole_b_dict,
            nonvacuity=nonvac_info,
            pole_a_clean=True,
        )
    return result(
        "adequate",
        "clean Pole A rejection and kernel-replayed Pole B refutation",
        baseline_verified=True,
        pre_non_vacuous=pre_non_vacuous,
        pole_a=pole_a_dict,
        pole_b=pole_b_dict,
        nonvacuity=nonvac_info,
        pole_a_clean=True,
        pole_b_refuted=True,
    )


def matches_expectation(res: CaseResult, expect_adequate: bool) -> bool:
    """Whether `res` is the verdict a suite case expects.

    A negative expectation is only met by a semantic inadequacy verdict, so a
    negative control cannot pass because its check never ran.
    """
    if expect_adequate:
        return res.dual_polar_adequate
    return res.classification in SEMANTIC_INADEQUATE


def _abs_path(p: Path) -> Path:
    """Absolute path without resolving symlinks (they are checked later)."""
    return Path(os.path.abspath(p))


def _resolve_relative(base: Path, raw: str | None) -> Path | None:
    if raw is None:
        return None
    p = Path(raw)
    return _abs_path(p if p.is_absolute() else (base / p))
