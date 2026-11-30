# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Pole B and non-vacuity Lean kernel checks."""

from __future__ import annotations

from pathlib import Path
import secrets
import subprocess
import tempfile
from typing import Any, Sequence

from .constants import (
    ALLOWED_FOUNDATION_AXIOMS,
    AXIOM_INSPECTOR_SRC,
    COMPILED_PROOF_SUFFIXES,
    CONCRETE_REFUTE_MODULE,
    TOOLCHAIN_MODULE_ROOTS,
    USER_IMPORT_EXACT,
)
from .sandbox import (
    SandboxRunner,
    StageError,
    _LeanStage,
    _copy_regular_tree,
    _module_file,
)
from .request_lock import (
    LeanRefuteCheck,
    _fail_check,
    _source_starts_with_module_keyword,
    is_lean_ident,
)
from .pole_a import parse_inspector_output
from .lean_source import (
    _strip_lean_comments,
    lint_user_module,
    parse_lean_header,
)


def _source_imports(path: Path) -> list[str]:
    code, reason = _strip_lean_comments(
        path.read_text(encoding="utf-8"), allow_strings=True
    )
    if code is None:
        raise StageError(f"cannot parse {path}: {reason}")
    try:
        return [mod for _, mod in parse_lean_header(code).imports]
    except ValueError as exc:
        raise StageError(f"cannot parse header of {path}: {exc}") from exc


def _find_module_source(
    source_roots: Sequence[Path], module: str
) -> tuple[Path, Path] | None:
    for root in source_roots:
        src = _module_file(root, module, ".lean")
        if src.is_file() and not src.is_symlink():
            return root, src
    return None


def concrete_refute_build_plan(
    lib_dir: Path,
    source_roots: Sequence[Path],
    extra_modules: Sequence[str] = (),
) -> list[tuple[str, Path, Path]]:
    """Return `(module, root, source)` to compile, dependencies first.

    `cargo-anneal verify --export-lean-lib` prunes `Anneal.*` (and other
    bundled) modules the target's proof never imported, so any dependency of
    `Anneal.Diag.ConcreteRefute` or witness-imported `Anneal.*` / `Trusted.*`
    module missing from the export is compiled from the checked-in sources.
    `ConcreteRefute` itself is always compiled.
    """
    plan: list[tuple[str, Path, Path]] = []
    state: dict[str, str] = {}

    def visit(module: str) -> None:
        if state.get(module) == "done":
            return
        if state.get(module) == "active":
            raise StageError(f"import cycle through {module}")
        if module != CONCRETE_REFUTE_MODULE and _module_file(
            lib_dir, module, ".olean"
        ).is_file():
            state[module] = "done"
            return
        found = _find_module_source(source_roots, module)
        if found is None:
            if module.split(".")[0] in TOOLCHAIN_MODULE_ROOTS:
                state[module] = "done"
                return
            raise StageError(
                f"{module} is neither in the exported lean-lib nor under "
                f"{', '.join(str(r) for r in source_roots)}"
            )
        state[module] = "active"
        root, src = found
        for dep in _source_imports(src):
            visit(dep)
        state[module] = "done"
        plan.append((module, root, src))

    visit(CONCRETE_REFUTE_MODULE)
    for extra in extra_modules:
        visit(extra)
    return plan


def _build_concrete_refute_stage(
    *,
    stage: _LeanStage,
    artifacts_dir: Path,
    source_roots: Sequence[Path],
    forbidden_modules: tuple[str, ...],
    extra_modules: Sequence[str] = (),
) -> bool:
    """Populate `stage.lib_dir` with `lean-lib`, `ConcreteRefute`, and deps.

    Returns whether the generated `Expected.lean` uses the module system.
    Fails if any of `forbidden_modules` (the request's proof modules) left
    compiled artifacts behind, so Pole B cannot reuse a shipped proof.
    """
    lean_lib_src = artifacts_dir / "lean-lib"
    if not lean_lib_src.is_dir():
        raise StageError(f"missing exported lean-lib: {lean_lib_src}")
    for mod in forbidden_modules:
        for suffix in COMPILED_PROOF_SUFFIXES:
            leaked = _module_file(lean_lib_src, mod, suffix)
            if leaked.exists():
                raise StageError(
                    f"unexpected {leaked.name} in failed verification artifacts"
                )
    if not (lean_lib_src / "Expected.olean").is_file():
        raise StageError(f"missing exported Expected.olean in {lean_lib_src}")
    expected_src = artifacts_dir / "generated/Expected.lean"
    if expected_src.is_symlink() or not expected_src.is_file():
        raise StageError(f"missing generated/Expected.lean: {expected_src}")
    is_module_mode = _source_starts_with_module_keyword(
        expected_src.read_text(encoding="utf-8")
    )

    _copy_regular_tree(lean_lib_src, stage.lib_dir)
    for module, root, src in concrete_refute_build_plan(
        stage.lib_dir, source_roots, extra_modules=extra_modules
    ):
        err = stage.compile(module=module, src=src, root=root, overwrite=True)
        if err is not None:
            raise StageError(f"failed to compile {module}: {err}")
    return is_module_mode


def _run_axiom_inspector(
    *,
    stage: _LeanStage,
    module_name: str,
    decl: str,
    inspector_spec: tuple[str, ...],
) -> tuple[tuple[str, ...] | None, str]:
    """Check `decl`'s type, axioms, and kernel replay in a separate process.

    Returns `(axioms, "")` on success or `(None, reason)` on failure.
    """
    insp_dir = stage.stage_dir / "inspect"
    insp_dir.mkdir(exist_ok=True)
    script = insp_dir / "AuditSpecInspect.lean"
    script.write_text(AXIOM_INSPECTOR_SRC, encoding="utf-8")
    nonce = secrets.token_hex(16)
    mem = ["-M", str(stage.lean_memory_mb)] if stage.lean_memory_mb else []
    # The inspector sets its own search path (toolchain first).
    proc = stage.run(
        [
            *mem,
            "--run",
            str(script),
            str(stage.lib_dir),
            module_name,
            decl,
            nonce,
            *inspector_spec,
        ],
        cwd=insp_dir,
        ro=(stage.lib_dir, insp_dir),
        lean_path=None,
    )
    if proc.returncode != 0:
        err = (proc.stderr or proc.stdout).strip()[:400]
        return None, f"axiom inspector rejected {decl}: {err}"
    axioms = parse_inspector_output(proc.stdout, nonce)
    if axioms is None:
        return None, f"malformed axiom inspector output for {decl}"
    return axioms, ""


def _render_nonvacuity_claim_module(
    *,
    is_module_mode: bool,
    spec_mod: str,
    spec_decl: str,
    is_v2: bool,
) -> str:
    """Render `AuditSpecNvClaim.lean` strictly over `Init` + `Trusted.*`."""
    imp = "public import" if is_module_mode else "import"
    imports = "".join(
        f"{imp} {mod}\n"
        for mod in (
            "Trusted.MirAst",
            "Trusted.MirModel",
            "Trusted.MirSemantics",
            "Captured",
            spec_mod,
        )
    )
    if is_v2:
        witness_quant = (
            "    ∃ (q : _root_.Trusted.MirSemantics.Query),\n"
            "      _root_.Trusted.MirSemantics.ValidEntryArgsV2 body q ∧\n"
            "      (body.isUnsafe = _root_.Bool.true →\n"
            f"        (_root_.{spec_decl}).safety body.identity q)\n"
        )
    else:
        witness_quant = (
            "    ∃ (args : _root_.List _root_.Trusted.MirSemantics.Val),\n"
            "      _root_.Trusted.MirSemantics.ValidEntryArgs body args ∧\n"
            "      (body.isUnsafe = _root_.Bool.true →\n"
            f"        (_root_.{spec_decl}).safety body.identity args)\n"
        )
    expose = "@[expose] " if is_module_mode else ""
    return (
        ("module\n" if is_module_mode else "")
        + "prelude\n"
        + imports
        + ("\npublic section\n" if is_module_mode else "\n")
        + "namespace AuditSpecNvClaim\n"
        + f"{expose}noncomputable def claim : Prop :=\n"
        + "  ∀ (defId : _root_.Trusted.MirAst.DefId)\n"
        + "    (body : _root_.Trusted.MirAst.Body),\n"
        + "    _root_.Trusted.MirSemantics.getElem?\n"
        + "      _root_.Captured.program.bodies defId ="
        + " _root_.Option.some body →\n"
        + witness_quant
        + "end AuditSpecNvClaim\n"
        + ("end\n" if is_module_mode else "")
    )


def run_lean_verification_module(
    *,
    artifacts_dir: Path,
    source_roots: Sequence[Path],
    lean_bin: Path,
    sandbox: SandboxRunner,
    user_module_file: Path,
    user_module_name: str,
    user_decl: str,
    expected_claim_type: str,
    inspector_spec: tuple[str, ...],
    allowed_user_imports: frozenset[str] = frozenset(),
    extra_verify_imports: Sequence[str] = (),
    check_module_name: str,
    lean_memory_mb: int | None,
    timeout: float,
    forbidden_modules: tuple[str, ...] = (),
    claim_module_name: str | None = None,
    claim_module_renderer: Any = None,
    verify_proof_expr: str | None = None,
) -> LeanRefuteCheck:
    """Compile and kernel-verify a Lean witness/refutation module.

    `inspector_spec` is the out-of-process inspector's expected-type mode and
    `constant@module` origin arguments for `expected_claim_type`.
    """
    if user_module_file.is_symlink() or not user_module_file.is_file():
        raise RuntimeError(f"Lean check file must be regular: {user_module_file}")
    if not is_lean_ident(user_decl):
        raise RuntimeError(f"invalid Lean declaration name: {user_decl!r}")
    user_text = user_module_file.read_text(encoding="utf-8")
    lint_err = lint_user_module(user_text, allowed_user_imports)
    if lint_err is not None:
        return _fail_check(
            f"{user_module_name} rejected by lint: {lint_err}",
            infrastructure=True,
        )
    stripped_user, _ = _strip_lean_comments(user_text)
    assert stripped_user is not None
    user_imports = tuple(
        dict.fromkeys(mod for _, mod in parse_lean_header(stripped_user).imports)
    )
    extra_stage_modules = tuple(
        mod
        for mod in user_imports
        if mod not in USER_IMPORT_EXACT and mod not in allowed_user_imports
    )
    with tempfile.TemporaryDirectory(prefix="anneal-audit-spec-") as tmp:
        stage = _LeanStage(
            sandbox=sandbox,
            lean_bin=lean_bin,
            stage_dir=Path(tmp),
            lean_memory_mb=lean_memory_mb,
            timeout=timeout,
        )
        try:
            is_module_mode = _build_concrete_refute_stage(
                stage=stage,
                artifacts_dir=artifacts_dir,
                source_roots=source_roots,
                forbidden_modules=forbidden_modules,
                extra_modules=extra_stage_modules,
            )
            for imp_mod in user_imports:
                if not _module_file(stage.lib_dir, imp_mod, ".olean").is_file():
                    raise StageError(
                        f"missing staged {imp_mod}.olean for {user_module_name}"
                    )
        except (StageError, OSError, subprocess.TimeoutExpired) as exc:
            return _fail_check(
                f"cannot stage Lean check: {exc}", infrastructure=True
            )
        # Lean rejects importing a non-`module` file from a `module` and
        # vice versa for `public import`; report that before elaborating.
        if _source_starts_with_module_keyword(user_text) != is_module_mode:
            want = "start with `module`" if is_module_mode else "not use `module`"
            return _fail_check(
                f"{user_module_name} must {want} to match generated Expected.lean",
                infrastructure=True,
            )

        src_dir = stage.stage_dir / "src"
        src_dir.mkdir()
        if claim_module_name is not None:
            claim_src = src_dir / f"{claim_module_name}.lean"
            claim_src.write_text(
                claim_module_renderer(is_module_mode), encoding="utf-8"
            )
            try:
                c_err, _ = stage.compile_classified(
                    module=claim_module_name,
                    src=claim_src,
                    root=src_dir,
                    overwrite=False,
                )
            except (OSError, subprocess.TimeoutExpired) as exc:
                c_err = f"timed out ({exc})" if isinstance(
                    exc, subprocess.TimeoutExpired
                ) else str(exc)
            if c_err is not None:
                return _fail_check(
                    f"cannot compile {claim_module_name}: {c_err}",
                    infrastructure=True,
                )

        user_src = src_dir / f"{user_module_name}.lean"
        user_src.write_text(user_text, encoding="utf-8")
        try:
            err, is_infra = stage.compile_classified(
                module=user_module_name, src=user_src, root=src_dir, overwrite=False
            )
        except subprocess.TimeoutExpired:
            err, is_infra = "timed out", True
        except OSError as exc:
            err, is_infra = str(exc), True
        if err is not None:
            return _fail_check(
                f"{user_module_name} elaboration failed: {err}",
                infrastructure=is_infra,
            )

        imp = "public import" if is_module_mode else "import"
        verify_mods = ["Expected", *extra_verify_imports]
        if claim_module_name is not None:
            verify_mods.append(claim_module_name)
        verify_mods.append(user_module_name)
        imports = "".join(f"{imp} {mod}\n" for mod in verify_mods)
        proof_term = verify_proof_expr or f"_root_.{user_decl}"
        verify_src_text = (
            ("module\n" if is_module_mode else "")
            + "prelude\n"
            + imports
            + ("\npublic section\n" if is_module_mode else "\n")
            + f"theorem __auditSpecCheck : {expected_claim_type} :=\n"
            + f"  {proof_term}\n"
            + ("end\n" if is_module_mode else "")
        )
        verify_src = src_dir / f"{check_module_name}.lean"
        verify_src.write_text(verify_src_text, encoding="utf-8")
        try:
            err, is_infra = stage.compile_classified(
                module=check_module_name,
                src=verify_src,
                root=src_dir,
                overwrite=False,
            )
        except subprocess.TimeoutExpired:
            err, is_infra = "timed out", True
        except OSError as exc:
            err, is_infra = str(exc), True
        if err is not None:
            return _fail_check(
                f"type check failed on {user_decl}: {err}",
                infrastructure=is_infra,
            )

        try:
            axioms, inspect_err = _run_axiom_inspector(
                stage=stage,
                module_name=check_module_name,
                decl="__auditSpecCheck",
                inspector_spec=inspector_spec,
            )
        except subprocess.TimeoutExpired:
            axioms, inspect_err = None, "axiom inspector timed out"
        except OSError as exc:
            axioms, inspect_err = None, f"axiom inspector failed: {exc}"
        if axioms is None:
            return _fail_check(inspect_err, infrastructure=True)
        bad_axioms = [ax for ax in axioms if ax not in ALLOWED_FOUNDATION_AXIOMS]
        if bad_axioms:
            return LeanRefuteCheck(
                passed=False,
                axioms=axioms,
                kernel_replayed=True,
                infrastructure_error=True,
                detail=f"disallowed axiom(s) in {user_decl}: {bad_axioms}",
            )
        return LeanRefuteCheck(
            passed=True,
            axioms=axioms,
            kernel_replayed=True,
            infrastructure_error=False,
            detail=f"kernel-replayed {user_decl}",
        )
