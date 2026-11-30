# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Pole A receipt classification and axiom-inspector output parsing."""

from __future__ import annotations

import json
from typing import Any

import anneal_ci_lib

from .constants import (
    CRASH_MASQUERADE_MARKERS,
    INSPECTOR_LINE_PREFIX,
    PASSING_STATUSES,
    RECEIPT_SCHEMA_VERSION,
)
from .request_lock import PoleAClassification


def _pole_a(
    clean: bool,
    classification: str,
    payload: dict[str, Any],
    detail: str,
    returncode: int,
) -> PoleAClassification:
    def opt_str(key: str) -> str | None:
        val = payload.get(key)
        return val if isinstance(val, str) else None

    return PoleAClassification(
        clean_reject=clean,
        classification=classification,
        status=opt_str("status"),
        phase=opt_str("phase"),
        reason=opt_str("reason"),
        detail=detail,
        returncode=returncode,
    )


def classify_pole_a_result(
    returncode: int,
    stdout: str,
    stderr: str,
) -> PoleAClassification:
    """Classify a mutant `cargo-anneal verify` invocation for Pole A.

    Only a clean Receipt v3 `proof_failed` failure (`exit == 1`, `phase ==
    "audit"`, `reason` null, empty `taint_reasons`, OS elaboration sandbox,
    empty stderr, no crash markers) counts as a Pole A kill. Any resource-limit
    `reason` is rejected, whether or not it is a known marker.
    """
    stderr_clean = stderr.strip()
    try:
        payload = json.loads(
            stdout, object_pairs_hook=anneal_ci_lib.reject_duplicate_json_keys
        )
    except ValueError as exc:
        return _pole_a(
            False,
            "malformed_output",
            {},
            f"invalid JSON receipt stdout (exit {returncode}): {exc}",
            returncode,
        )
    if not isinstance(payload, dict):
        return _pole_a(
            False,
            "malformed_output",
            {},
            "receipt JSON root is not an object",
            returncode,
        )
    status = payload.get("status")
    reason = payload.get("reason")
    detail = str(payload.get("detail") or "")

    if not anneal_ci_lib.is_exact_int(
        payload.get("schema_version"), RECEIPT_SCHEMA_VERSION
    ):
        return _pole_a(
            False,
            "malformed_output",
            payload,
            f"expected Receipt v{RECEIPT_SCHEMA_VERSION}, got "
            f"schema_version={payload.get('schema_version')!r}",
            returncode,
        )
    if status in PASSING_STATUSES:
        if returncode == 0:
            return _pole_a(
                False,
                "mutant_verified",
                payload,
                f"mutant unexpectedly passed verification ({status})",
                returncode,
            )
        return _pole_a(
            False,
            "unexpected_failure",
            payload,
            f"passing status {status!r} with exit {returncode}",
            returncode,
        )
    if stderr_clean:
        return _pole_a(
            False,
            "crash_masquerade",
            payload,
            f"non-empty stderr on failure: {stderr_clean[:240]}",
            returncode,
        )
    if status == "proof_failed" and reason is not None:
        return _pole_a(
            False,
            "resource_limit",
            payload,
            f"proof_failed with resource-limit reason {reason!r}: {detail[:240]}",
            returncode,
        )
    combined_lower = "\n".join([detail, str(reason or "")]).lower()
    for marker in CRASH_MASQUERADE_MARKERS:
        if marker in combined_lower:
            return _pole_a(
                False,
                "crash_masquerade",
                payload,
                f"failure matched crash/resource marker `{marker}`: {detail[:240]}",
                returncode,
            )
    failures = anneal_ci_lib.validate_receipt_v3_envelope(
        payload,
        returncode=returncode,
        expected_status="proof_failed",
        expected_returncode=1,
    )
    if payload.get("phase") != "audit":
        failures.append(f"phase={payload.get('phase')!r}")
    if failures:
        return _pole_a(
            False,
            "unexpected_failure",
            payload,
            f"expected a clean audit proof_failed receipt: {', '.join(failures)}; "
            f"{detail[:240]}",
            returncode,
        )
    return _pole_a(True, "clean_proof_failed", payload, detail[:240], returncode)


def parse_inspector_output(stdout: str, nonce: str) -> tuple[str, ...] | None:
    """Parse the axiom inspector's single nonce-tagged JSON line.

    Returns the sorted axiom names, or `None` if there is not exactly one
    inspector line, the nonce differs, or the payload is malformed.
    """
    lines = [
        line
        for line in stdout.splitlines()
        if line.startswith(INSPECTOR_LINE_PREFIX)
    ]
    prefix = f"{INSPECTOR_LINE_PREFIX}{nonce}:"
    if len(lines) != 1 or not lines[0].startswith(prefix):
        return None
    try:
        data = json.loads(lines[0][len(prefix):])
    except json.JSONDecodeError:
        return None
    if not isinstance(data, list) or not all(isinstance(x, str) for x in data):
        return None
    return tuple(data)
