#!/usr/bin/env python3
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Dual-polar specification adequacy audit (`0`-TCB).

Verifies specification adequacy on mutated targets using two orthogonal poles
plus a safety-precondition non-vacuity gate:

1. Baseline and non-vacuity: the baseline crate/unit passes verification
   under the locked specification (a clean Receipt v3 `crate_verified` /
   `selected_unit_verified` receipt) and, when supplied, a kernel-checked
   witness module proves `SpecsPreInhabited` / `SpecsPreInhabitedV2`. That
   predicate only constrains `specs.safety` for `unsafe` bodies; for safe
   bodies it reduces to inhabitation of the entry-argument types.
2. Pole A (clean negative pipeline rejection): running `cargo-anneal verify`
   on `(P_mut, Spec, pi_shipped)` cleanly fails verification: a Receipt v3
   envelope (`schema_version == 3`, empty `taint_reasons`, OS elaboration
   sandbox) with `exit == 1`, `status == "proof_failed"`, `phase == "audit"`,
   no resource-limit `reason`, empty stderr, and zero crash markers.
3. Pole B (discriminative kernel refutation): staging exported `Expected` and
   `Captured` `.olean` artifacts alongside `Anneal.Diag.ConcreteRefute`, a
   concrete refutation proof kernel-certifies `¬ Expected.claim` against
   `P_mut` and the locked `Spec`, rejecting vacuous (`True`) specifications
   even when Pole A fails due to proof fragility.

The baseline and mutant requests must agree on everything except the Rust
program: scope, semantic compilation flags, specification and theorem
declarations and modules, and the SHA-256 of every specification and shipped
proof source.

User-supplied witness modules are untrusted. Each is linted (restricted
header imports, no metaprogramming, meta commands, or string literals) as
defense in depth, and every Lean process runs in a `bwrap` sandbox with no
network, an allowlisted environment, read-only toolchain, library, and source
mounts, and a fresh writable output directory, so elaboration-time code can
neither reach CI credentials nor modify the staged `.olean` files. The checked
theorem's type, declaring module, and axiom closure are computed by a
separate `lean --run` inspector that only imports compiled `.olean` files and
replays the theorem's entire dependency closure through the Lean kernel in a
fresh environment, so declarations added without kernel checking are
rejected. Allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The implementation lives in the sibling `audit_spec_lib` package; this
module is the command-line entry point and re-exports every top-level
name the package defines.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict
import json
from pathlib import Path
import sys
import tempfile
from typing import Any

# `python3 -I` omits the script's directory from `sys.path`. Imported
# helper modules must not leave `__pycache__` in the source tree.
sys.dont_write_bytecode = True
_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))
import anneal_ci_lib  # noqa: E402

from audit_spec_lib.constants import (  # noqa: E402
    ALLOWED_FOUNDATION_AXIOMS,
    ARTIFACT_MARKER,
    AUTHORED_ROLES,
    AXIOM_INSPECTOR_SRC,
    BANNED_USER_ATTRIBUTE_RE,
    BANNED_USER_HASH_COMMAND_RE,
    BANNED_USER_IDENTS_RE,
    BANNED_USER_KEYWORDS_RE,
    BANNED_USER_TACTIC_FLAGS_RE,
    BWRAP_CANDIDATES,
    CASE_NAME_RE,
    CLEAN_VERIFIED_STATUS,
    COMPILATION_DEFAULTS,
    COMPILATION_PROGRAM_KEYS,
    COMPILED_PROOF_SUFFIXES,
    CONCRETE_REFUTE_MODULE,
    CRASH_MASQUERADE_MARKERS,
    DEFAULT_SPECIFICATION,
    DEFAULT_THEOREM,
    INSPECTOR_LINE_PREFIX,
    LEAN_COMPILE_INFRA_MARKERS,
    LEAN_COMPILE_NONSEMANTIC_MARKERS,
    LEAN_IDENT_RE,
    LEAN_OUTPUT_SUFFIXES,
    LEAN_WHITESPACE,
    PASSING_STATUSES,
    PROOF_SOURCE_KEYS,
    RECEIPT_SCHEMA_VERSION,
    SCHEMA_VERSION,
    SEMANTIC_INADEQUATE,
    TOOLCHAIN_MODULE_ROOTS,
    USER_IMPORT_EXACT,
    USER_IMPORT_PREFIXES,
    _BWRAP_BASE_MOUNTS,
)
from audit_spec_lib.sandbox import (  # noqa: E402
    LeanSandbox,
    SandboxRunner,
    SandboxUnavailable,
    StageError,
    _LeanStage,
    _copy_regular_tree,
    _lean_env,
    _module_file,
)
from audit_spec_lib.request_lock import (  # noqa: E402
    CaseResult,
    LeanRefuteCheck,
    LockedRequest,
    PoleAClassification,
    _fail_check,
    _module_of_decl,
    _optional_module,
    _semantic_compilation,
    _source_starts_with_module_keyword,
    _walk_without_symlinks,
    is_lean_ident,
    is_valid_case_name,
    load_locked_request,
    lock_requests,
    verify_spec_lock,
)
from audit_spec_lib.pole_a import (  # noqa: E402
    _pole_a,
    classify_pole_a_result,
    parse_inspector_output,
)
from audit_spec_lib.lean_source import (  # noqa: E402
    LeanHeader,
    _attribute_blocks,
    _next_word,
    _scan_lean_char_literal,
    _strip_lean_comments,
    lint_user_module,
    parse_lean_header,
)
from audit_spec_lib.lean_checks import (  # noqa: E402
    _build_concrete_refute_stage,
    _find_module_source,
    _render_nonvacuity_claim_module,
    _run_axiom_inspector,
    _source_imports,
    concrete_refute_build_plan,
    run_lean_verification_module,
)
from audit_spec_lib.case_audit import (  # noqa: E402
    _abs_path,
    _baseline_failures,
    _check_artifacts_dir,
    _resolve_relative,
    audit_case,
    default_source_roots,
    matches_expectation,
)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run 0-TCB dual-polar specification adequacy checks."
    )
    parser.add_argument("--name", default="case", help="case name for single run")
    parser.add_argument("--baseline-request", type=Path, help="baseline request.json")
    parser.add_argument("--mutant-request", type=Path, help="mutant request.json")
    parser.add_argument("--pole-b", type=Path, help="Pole B refutation Lean file")
    parser.add_argument(
        "--pole-b-decl",
        default="PoleBRefute.refute",
        help="Lean refutation declaration proving `¬ Expected.claim`",
    )
    parser.add_argument("--nonvacuity", type=Path, help="optional witness Lean file")
    parser.add_argument(
        "--nonvacuity-decl",
        default="NonVacuity.witness",
        help="Lean declaration witnessing precondition non-vacuity",
    )
    parser.add_argument("--suite", type=Path, help="JSON suite manifest")
    parser.add_argument("--cli", type=Path, help="path to cargo-anneal binary")
    parser.add_argument("--capture", type=Path, help="path to anneal-rustc-capture")
    parser.add_argument("--sysroot", type=Path, help="path to Rust sysroot")
    parser.add_argument("--lean", type=Path, help="path to pinned Lean binary")
    parser.add_argument("--theory-root", type=Path, help="Anneal theory/ directory")
    parser.add_argument(
        "--trusted-lean-root",
        type=Path,
        help="Trusted Lean sources (default: <theory-root>/../trusted/lean)",
    )
    parser.add_argument("--artifacts-dir", type=Path, help="retained audit artifacts dir")
    parser.add_argument("--lean-memory-mb", type=int, help="Lean `-M` limit in MiB")
    parser.add_argument("--timeout", type=float, default=600.0, help="per-step timeout")
    parser.add_argument(
        "--format",
        choices=("human", "json"),
        default="human",
        help="output format",
    )
    parser.add_argument("--json-out", type=Path, help="write JSON report to path")
    args = parser.parse_args(argv)

    anneal_root = anneal_ci_lib.default_anneal_root(__file__)
    theory_root = (args.theory_root or (anneal_root / "theory")).resolve()
    tools = anneal_ci_lib.resolve_cli_tools(
        anneal_root,
        args,
        names=("cli", "capture", "sysroot", "lean"),
    )
    for key in ("cli", "capture", "sysroot", "lean"):
        if tools[key] is None:
            print(f"audit_spec: error: could not resolve --{key}", file=sys.stderr)
            return 2
        tools[key] = tools[key].resolve()

    cases_spec: list[dict[str, Any]] = []
    if args.suite is not None:
        try:
            suite_data = anneal_ci_lib.load_strict_json_object(
                args.suite, "suite manifest"
            )
        except RuntimeError as exc:
            print(f"audit_spec: error: {exc}", file=sys.stderr)
            return 2
        suite_base = _abs_path(args.suite).parent
        raw_cases = suite_data.get("cases")
        if not isinstance(raw_cases, list) or not raw_cases:
            print("audit_spec: error: suite must have non-empty cases", file=sys.stderr)
            return 2
        for entry in raw_cases:
            if not isinstance(entry, dict):
                print("audit_spec: error: malformed suite case", file=sys.stderr)
                return 2
            cases_spec.append(
                {
                    "name": str(entry["name"]),
                    "baseline_request": _resolve_relative(
                        suite_base, entry.get("baseline_request")
                    ),
                    "mutant_request": _resolve_relative(
                        suite_base, entry["mutant_request"]
                    ),
                    "pole_b": _resolve_relative(suite_base, entry["pole_b"]),
                    "pole_b_decl": entry.get("pole_b_decl", "PoleBRefute.refute"),
                    "nonvacuity": _resolve_relative(
                        suite_base, entry.get("nonvacuity")
                    ),
                    "nonvacuity_decl": entry.get(
                        "nonvacuity_decl", "NonVacuity.witness"
                    ),
                    "expect_adequate": bool(entry.get("expect_adequate", True)),
                }
            )
    else:
        if (
            args.mutant_request is None
            or args.pole_b is None
            or args.baseline_request is None
            or args.nonvacuity is None
        ):
            print(
                "audit_spec: error: pass --suite or --baseline-request, "
                "--mutant-request, --pole-b, and --nonvacuity",
                file=sys.stderr,
            )
            return 2
        cases_spec.append(
            {
                "name": args.name,
                "baseline_request": _abs_path(args.baseline_request),
                "mutant_request": _abs_path(args.mutant_request),
                "pole_b": _abs_path(args.pole_b),
                "pole_b_decl": args.pole_b_decl,
                "nonvacuity": (
                    _abs_path(args.nonvacuity)
                    if args.nonvacuity is not None
                    else None
                ),
                "nonvacuity_decl": args.nonvacuity_decl,
                "expect_adequate": True,
            }
        )

    for item in cases_spec:
        if not is_valid_case_name(item["name"]):
            print(
                f"audit_spec: error: invalid case name {item['name']!r}",
                file=sys.stderr,
            )
            return 2
        if item["baseline_request"] is None:
            print(
                f"audit_spec: error: case {item['name']!r} needs a "
                "baseline_request",
                file=sys.stderr,
            )
            return 2
        for key in ("pole_b_decl", "nonvacuity_decl"):
            if not is_lean_ident(item[key]):
                print(
                    f"audit_spec: error: invalid {key} {item[key]!r}",
                    file=sys.stderr,
                )
                return 2

    try:
        sandbox = LeanSandbox.probe()
    except SandboxUnavailable as exc:
        print(f"audit_spec: error: {exc}", file=sys.stderr)
        return 2

    results: list[dict[str, Any]] = []
    with tempfile.TemporaryDirectory(prefix="audit-spec-art-") as tmp_art:
        art_root = (
            args.artifacts_dir.resolve()
            if args.artifacts_dir is not None
            else Path(tmp_art)
        )
        art_root.mkdir(parents=True, exist_ok=True)
        for item in cases_spec:
            res = audit_case(
                name=item["name"],
                baseline_request=item["baseline_request"],
                mutant_request=item["mutant_request"],
                pole_b_path=item["pole_b"],
                pole_b_decl=item["pole_b_decl"],
                nonvacuity_path=item["nonvacuity"],
                nonvacuity_decl=item["nonvacuity_decl"],
                cli=tools["cli"],
                capture=tools["capture"],
                sysroot=tools["sysroot"],
                lean=tools["lean"],
                theory_root=theory_root,
                trusted_lean_root=args.trusted_lean_root,
                sandbox=sandbox,
                artifacts_root=art_root,
                lean_memory_mb=args.lean_memory_mb,
                timeout=args.timeout,
            )
            row = asdict(res)
            row["expect_adequate"] = item["expect_adequate"]
            row["matched_expectation"] = matches_expectation(
                res, item["expect_adequate"]
            )
            results.append(row)

    all_matched = all(r["matched_expectation"] for r in results)
    report = {
        "schema_version": SCHEMA_VERSION,
        "all_matched": all_matched,
        "cases": results,
    }
    if args.json_out is not None:
        anneal_ci_lib.atomic_write_text(
            args.json_out,
            json.dumps(report, indent=2, sort_keys=True) + "\n",
        )
    if args.format == "json":
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        for r in results:
            print(
                f"{r['name']}: adequate={r['dual_polar_adequate']} "
                f"(expected={r['expect_adequate']}) "
                f"pole_a={r['pole_a_clean_reject']} "
                f"pole_b={r['pole_b_refuted']} "
                f"[{r['classification']}] {r['detail']}"
            )
    return 0 if all_matched else 1


if __name__ == "__main__":
    raise SystemExit(main())
