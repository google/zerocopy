#!/usr/bin/env python3
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""CLI entrypoint for two-phase soundness tripwire hygiene checks."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

# `python3 -I` omits the script's directory from `sys.path`.
_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

from tripwire_checker.checks import check_phase0_diff, check_phase1_cleanup, check_tree
from tripwire_checker.repo_view import PolicyReport, find_repo_root


def _parse_kv_pairs(raw_items: list[str], *, flag: str) -> tuple[dict[str, str], list[str]]:
    out, errors = {}, []
    for raw in raw_items:
        if "=" not in raw or not all(p := tuple(x.strip() for x in raw.split("=", 1))):
            errors.append(f"invalid {flag} value {raw!r}; expected BUG_ID=path::fn")
        elif p[0] in out:
            errors.append(f"duplicate {flag} entry for {p[0]!r}")
        else:
            out[p[0]] = p[1]
    return out, errors


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Check Phase-0 capture tripwire policy invariants.")
    ap.add_argument("--repo-root", type=Path, default=None)
    ap.add_argument("--mode", choices=("tree", "phase0-diff", "phase1-cleanup"), default="tree")
    ap.add_argument("--base", default=None)
    ap.add_argument("--head", default=None)
    ap.add_argument("--diff-files", nargs="*", default=None)
    ap.add_argument("--allow-runtime-semantics-fallback", action="store_true")
    ap.add_argument("--resolved-bug", action="append", default=[])
    ap.add_argument("--test-ref", action="append", default=[])
    ap.add_argument("--known-bugs", type=Path, default=None)
    ap.add_argument("--strict-mitigated-link", action="store_true")
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)

    repo_root = find_repo_root(args.repo_root)
    if args.mode == "tree":
        report = check_tree(repo_root, rev=args.head, known_bugs_path=args.known_bugs, strict_mitigated_link=args.strict_mitigated_link)
    elif args.mode == "phase0-diff":
        report = check_phase0_diff(
            repo_root, base=args.base, head=args.head, diff_files=args.diff_files,
            allow_runtime_semantics_fallback=args.allow_runtime_semantics_fallback,
        )
    else:
        test_refs, ref_errs = _parse_kv_pairs(args.test_ref, flag="--test-ref")
        report = (
            PolicyReport(False, "phase1-cleanup", tuple(ref_errs)) if ref_errs else
            check_phase1_cleanup(
                repo_root, base=args.base, head=args.head, resolved_bugs=args.resolved_bug,
                test_refs=test_refs, known_bugs_path=args.known_bugs,
            )
        )

    if args.json:
        print(json.dumps(report.to_json(), indent=2))
    else:
        print(
            f"check_phase0_tripwires ({report.mode}): {'OK' if report.ok else 'FAILED'} "
            f"(active={len(report.active_production_tripwires)}, selftest={len(report.synthetic_selftest_tripwires)})"
        )
        for msg in report.warnings:
            print(f"warning: {msg}", file=sys.stderr)
        for msg in report.errors:
            print(f"error: {msg}", file=sys.stderr)
    return 0 if report.ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
