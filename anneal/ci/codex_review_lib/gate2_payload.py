# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Gate 2 payload validation and review-identity matching."""

import json
import re

from .constants import (
    CANONICAL_FAMILY_PREFIXES, DISALLOWED_FAMILIES, FAMILY_RE,
    GATE2_DELTA_FAMILIES, GATE2_DELTA_RISK_TIERS, GATE2_FINDING_KEYS,
    GATE2_MARKER, GATE2_OPTIONAL_KEYS, GATE2_PANEL_SEAT_KEYS,
    GATE2_PRIOR_FINDING_STATUSES, GATE2_REQUIRED_KEYS, GATE2_REVIEW_MODES,
    GATE2_SEVERITIES, GATE2_VERDICTS, MULTI_IDENTITY_RE, ONE_IDENTITY_RE,
    SHA1_RE, SHA256_RE,
)
from .evidence import timestamp, unique_object


def canonical_family(value, *, allow_human):
    """Normalize and validate a model-family token fail-closed."""
    if not isinstance(value, str) or value != value.strip():
        raise ValueError("Model family must be a trimmed string")
    token = value.casefold()
    if not FAMILY_RE.fullmatch(token) or token in DISALLOWED_FAMILIES:
        raise ValueError(f"Invalid model family: {value!r}")
    if not allow_human and token == "human":
        raise ValueError("Gate 2 reviewer_family cannot be human")
    for canonical, prefixes in CANONICAL_FAMILY_PREFIXES:
        for prefix in prefixes:
            if token == prefix or token.startswith((f"{prefix}-", f"{prefix}_", f"{prefix}.")):
                return canonical
    return token


def _is_non_empty_str(value):
    return isinstance(value, str) and bool(value.strip())


def _is_int_ge(value, minimum):
    return isinstance(value, int) and not isinstance(value, bool) and value >= minimum


def _validate_finding(entry):
    if not isinstance(entry, dict):
        raise ValueError("Gate 2 finding must be an object")
    if not {"severity", "summary"} <= set(entry) or not set(entry) <= GATE2_FINDING_KEYS:
        raise ValueError("Invalid Gate 2 finding keys")
    severity = entry["severity"]
    if not isinstance(severity, str) or severity not in GATE2_SEVERITIES:
        raise ValueError("Invalid Gate 2 finding severity")
    if not _is_non_empty_str(entry["summary"]):
        raise ValueError("Gate 2 finding summary must be non-empty")
    for str_key in ("path", "id", "fingerprint", "surface", "repro_status"):
        if str_key in entry and entry[str_key] is not None:
            if not _is_non_empty_str(entry[str_key]):
                raise ValueError(f"Gate 2 finding {str_key} must be a non-empty string or null")
    for int_key in ("line", "consensus_count"):
        if int_key in entry and entry[int_key] is not None:
            if not _is_int_ge(entry[int_key], 1):
                raise ValueError(f"Gate 2 finding {int_key} must be a positive integer or null")
    if "raised_by" in entry and entry["raised_by"] is not None:
        raised_by = entry["raised_by"]
        if not isinstance(raised_by, list) or not all(_is_non_empty_str(s) for s in raised_by):
            raise ValueError("Gate 2 finding raised_by must be a list of non-empty strings")


def _validate_panel_seats(seats):
    if not isinstance(seats, list):
        raise ValueError("Gate 2 panel_seats must be a list")
    completed_families = []
    for seat in seats:
        if not isinstance(seat, dict):
            raise ValueError("Gate 2 panel seat must be an object")
        keys = set(seat)
        if not {"seat", "family", "status", "verdict"} <= keys or not keys <= GATE2_PANEL_SEAT_KEYS:
            raise ValueError("Invalid Gate 2 panel seat keys")
        if not _is_non_empty_str(seat["seat"]) or not _is_non_empty_str(seat["status"]):
            raise ValueError("Gate 2 panel seat and status must be non-empty")
        fam = canonical_family(seat["family"], allow_human=False)
        if fam == "multi":
            raise ValueError("Gate 2 panel seat family cannot be multi")
        if not _is_non_empty_str(seat["verdict"]):
            raise ValueError("Gate 2 panel seat verdict must be non-empty")
        if seat["status"] == "completed":
            if seat["verdict"] not in GATE2_VERDICTS:
                raise ValueError("Invalid completed Gate 2 panel seat verdict")
            completed_families.append(fam)
        for opt_str in ("model_label", "role"):
            if opt_str in seat and seat[opt_str] is not None and not _is_non_empty_str(seat[opt_str]):
                raise ValueError(f"Gate 2 panel seat {opt_str} must be non-empty")
        if "findings_count" in seat and seat["findings_count"] is not None:
            if not _is_int_ge(seat["findings_count"], 0):
                raise ValueError("Gate 2 panel seat findings_count must be a non-negative integer")
        if "latency_sec" in seat and seat["latency_sec"] is not None:
            lat = seat["latency_sec"]
            if not isinstance(lat, (int, float)) or isinstance(lat, bool) or lat < 0:
                raise ValueError("Gate 2 panel seat latency_sec must be a non-negative number")
    return completed_families


def _validate_prior_findings_status(items, verdict):
    if not isinstance(items, list):
        raise ValueError("Gate 2 prior_findings_status must be a list")
    for item in items:
        if isinstance(item, dict):
            if not _is_non_empty_str(item.get("id")) or not _is_non_empty_str(item.get("status")):
                raise ValueError("Gate 2 prior_findings_status entry requires id and status")
            if verdict == "clean" and item["status"] == "still_open":
                raise ValueError("Clean Gate 2 verdict cannot retain still_open prior findings")
        elif not _is_non_empty_str(item):
            raise ValueError("Invalid Gate 2 prior_findings_status entry")


def _validate_coverage(coverage, verdict):
    if not isinstance(coverage, dict):
        raise ValueError("Gate 2 coverage must be an object")
    for key, val in coverage.items():
        if not _is_non_empty_str(key) or not _is_int_ge(val, 0):
            raise ValueError("Gate 2 coverage entries must be non-negative integers")
    if verdict == "clean" and coverage.get("blocked", 0) > 0:
        raise ValueError("Clean Gate 2 verdict cannot have blocked coverage")


def parse_gate2_payload(body, *, strict_identity_key=True):
    """Parse and validate an anneal-gate2-review:v1 structured payload."""
    markers = re.findall(r"<!-- anneal-gate2-review:.*?-->", body, re.DOTALL)
    if body.count(GATE2_MARKER) != 1 or len(markers) != 1:
        raise ValueError("Ambiguous Gate 2 review marker")
    match = re.fullmatch(r"<!-- anneal-gate2-review:v1 (.*?) -->", markers[0],
                         re.DOTALL)
    if match is None:
        raise ValueError("Unsupported Gate 2 review version")
    payload = json.loads(match[1], object_pairs_hook=unique_object)
    if not isinstance(payload, dict):
        raise ValueError("Gate 2 review payload must be an object")
    keys = set(payload)
    if not GATE2_REQUIRED_KEYS <= keys or not keys <= (GATE2_REQUIRED_KEYS | GATE2_OPTIONAL_KEYS):
        raise ValueError("Invalid Gate 2 review payload keys")
    for sha_key in ("base_sha", "head_sha", "tree_sha"):
        val = payload[sha_key]
        if not isinstance(val, str) or not SHA1_RE.fullmatch(val):
            raise ValueError(f"Invalid Gate 2 {sha_key}")
    if "parent_tree" in payload and payload["parent_tree"] is not None and (
            not isinstance(payload["parent_tree"], str)
            or not SHA1_RE.fullmatch(payload["parent_tree"])):
        raise ValueError("Invalid Gate 2 parent_tree")
    if "commit_msg_sha256" in payload and payload["commit_msg_sha256"] is not None and (
            not isinstance(payload["commit_msg_sha256"], str)
            or not SHA256_RE.fullmatch(payload["commit_msg_sha256"])):
        raise ValueError("Invalid Gate 2 commit_msg_sha256")
    if "merge_base" in payload and (
            not isinstance(payload["merge_base"], str)
            or not SHA1_RE.fullmatch(payload["merge_base"])):
        raise ValueError("Invalid Gate 2 merge_base")
    if "round" in payload and not _is_int_ge(payload["round"], 1):
        raise ValueError("Invalid Gate 2 round")
    if "risk_tier" in payload and not _is_non_empty_str(payload["risk_tier"]):
        raise ValueError("Invalid Gate 2 risk_tier")
    if "identity_key" in payload and strict_identity_key:
        ik = payload["identity_key"]
        if not _is_non_empty_str(ik):
            raise ValueError("Invalid Gate 2 identity_key")
        one_m = ONE_IDENTITY_RE.fullmatch(ik)
        multi_m = MULTI_IDENTITY_RE.fullmatch(ik)
        if one_m is not None:
            ik_parent_tree, ik_tree, ik_msg_hash = one_m.groups()
            if ik_tree != payload["tree_sha"]:
                raise ValueError("Gate 2 identity_key tree_sha mismatch")
            if payload.get("parent_tree") is not None and ik_parent_tree != payload["parent_tree"]:
                raise ValueError("Gate 2 identity_key parent_tree mismatch")
            if payload.get("commit_msg_sha256") is not None and ik_msg_hash != payload["commit_msg_sha256"]:
                raise ValueError("Gate 2 identity_key commit_msg_sha256 mismatch")
        elif multi_m is not None:
            ik_base, ik_head = multi_m.groups()
            if ik_base != payload["base_sha"] or ik_head != payload["head_sha"]:
                raise ValueError("Gate 2 identity_key base/head mismatch")
        elif ik.strip().casefold().startswith(("one:", "multi:")):
            raise ValueError("Invalid Gate 2 identity_key format")
    if "reviewed_at" in payload:
        timestamp(payload["reviewed_at"])
    reviewer_norm = canonical_family(payload["reviewer_family"], allow_human=False)
    author_norm = canonical_family(payload["author_family"], allow_human=True)
    verdict = payload["verdict"]
    if verdict not in GATE2_VERDICTS:
        raise ValueError("Invalid Gate 2 verdict")
    findings = payload["findings"]
    if not isinstance(findings, list):
        raise ValueError("Gate 2 findings must be a list")
    for entry in findings:
        _validate_finding(entry)
    if verdict == "clean" and findings:
        raise ValueError("Clean Gate 2 verdict cannot include findings")
    if verdict == "findings" and not findings:
        raise ValueError("Findings Gate 2 verdict requires non-empty findings")
    if "advisories" in payload:
        advisories = payload["advisories"]
        if not isinstance(advisories, list):
            raise ValueError("Gate 2 advisories must be a list")
        for entry in advisories:
            _validate_finding(entry)
            if entry["severity"] != "P3":
                raise ValueError("Gate 2 advisories must have severity P3")
    if "prior_findings_status" in payload:
        _validate_prior_findings_status(payload["prior_findings_status"], verdict)
    if "coverage" in payload:
        _validate_coverage(payload["coverage"], verdict)
    completed_seat_families = None
    if "panel_seats" in payload:
        completed_seat_families = _validate_panel_seats(payload["panel_seats"])
    if reviewer_norm == "multi" and (
            completed_seat_families is None or not payload["panel_seats"]):
        raise ValueError("Multi reviewer_family requires non-empty panel_seats")
    _validate_review_mode(payload)
    return payload, reviewer_norm, author_norm, completed_seat_families


def _all_seats_finished(seats):
    """Whether a validated `panel_seats` is non-empty and every seat finished.

    A finished seat completed with a `clean` or `findings` verdict; a seat
    that completed with an `incomplete` verdict did not finish its review.
    """
    return bool(seats) and all(
        seat["status"] == "completed" and seat["verdict"] in ("clean", "findings")
        for seat in seats
    )


def _validate_review_mode(payload):
    """Validate the generic shape of `review_mode` and `delta_from`.

    Only the shape is schema: a delta review that misses an eligibility
    condition still parses, so its findings keep blocking like any other
    review's. `_delta_review_problem` checks those conditions after parsing,
    where they can only keep a passing delta review pending.
    """
    mode = payload.get("review_mode", "full")
    if not isinstance(mode, str) or mode not in GATE2_REVIEW_MODES:
        raise ValueError("Invalid Gate 2 review_mode")
    if "delta_from" in payload:
        if mode != "delta":
            raise ValueError("Gate 2 delta_from requires review_mode delta")
        delta_from = payload["delta_from"]
        if not isinstance(delta_from, str) or not SHA1_RE.fullmatch(delta_from):
            raise ValueError("Invalid Gate 2 delta_from")


def _delta_payload_problem(payload, completed_seat_families):
    """Why a parsed delta review's own fields rule it out, or None."""
    delta_from = payload.get("delta_from")
    if delta_from is None:
        return "Delta Gate 2 review has no delta_from"
    if delta_from == payload["head_sha"]:
        return "Delta Gate 2 review delta_from must differ from head_sha"
    if not _is_int_ge(payload.get("round"), 2):
        return "Delta Gate 2 review requires round 2 or later"
    if payload.get("risk_tier") not in GATE2_DELTA_RISK_TIERS:
        return "Delta Gate 2 review requires a non-TCB risk_tier"
    if (not _all_seats_finished(payload.get("panel_seats"))
            or not GATE2_DELTA_FAMILIES <= set(completed_seat_families or ())):
        return ("Delta Gate 2 review requires every panel seat completed, "
                "including Claude and Gemini seats")
    audited = payload.get("prior_findings_status")
    if not isinstance(audited, list):
        return "Delta Gate 2 review requires prior_findings_status"
    ids = set()
    for item in audited:
        if (not isinstance(item, dict)
                or set(item) != {"id", "status"}
                or item["status"] not in GATE2_PRIOR_FINDING_STATUSES
                or item["id"] in ids):
            return ("Delta Gate 2 prior_findings_status needs one entry per id "
                    "with a closed, still_open, or unclear status")
        ids.add(item["id"])
    return None


def _gate2_item_timestamp(source, item):
    raw = item.get("submitted_at") if source == "review" else item.get("created_at")
    return timestamp(raw)


def _is_structured_identity_key(value):
    return isinstance(value, str) and (
        ONE_IDENTITY_RE.fullmatch(value) is not None
        or MULTI_IDENTITY_RE.fullmatch(value) is not None
    )


def _is_one_commit_identity_match(payload, head, base_sha, tree_sha,
                                  identity_key, historical_identities=None):
    if not (
        isinstance(identity_key, str)
        and ONE_IDENTITY_RE.fullmatch(identity_key) is not None
        and payload.get("identity_key") == identity_key
        and tree_sha is not None
        and payload["tree_sha"] == tree_sha
        and base_sha is not None
        and (payload.get("merge_base") is None
             or payload["merge_base"] == payload["base_sha"])
    ):
        return False
    p_head = payload["head_sha"]
    p_base = payload["base_sha"]
    if p_head == head and p_base == base_sha:
        return True
    if not isinstance(historical_identities, dict):
        return False
    return historical_identities.get((p_head, p_base)) == (tree_sha, identity_key)


def _has_verified_historical_one_commit_identity(payload, head, base_sha,
                                                 tree_sha, identity_key,
                                                 historical_identities):
    if not (
        isinstance(identity_key, str)
        and ONE_IDENTITY_RE.fullmatch(identity_key) is not None
        and tree_sha is not None
        and payload["tree_sha"] == tree_sha
        and base_sha is not None
        and isinstance(historical_identities, dict)
    ):
        return False
    p_head = payload["head_sha"]
    p_base = payload["base_sha"]
    if (p_head, p_base) == (head, base_sha):
        return False
    return historical_identities.get((p_head, p_base)) == (tree_sha, identity_key)


def _has_verified_historical_same_tree(payload, head, base_sha, tree_sha,
                                       historical_identities,
                                       historical_trees=None):
    if (
        tree_sha is None
        or payload["tree_sha"] != tree_sha
        or base_sha is None
    ):
        return False
    p_head = payload["head_sha"]
    p_base = payload["base_sha"]
    if (p_head, p_base) == (head, base_sha):
        return False
    # Caller-supplied tree_sha is head's verified tree, so p_head == head
    # confirms the tree across base_sha retargets without historical_trees.
    if p_head == head:
        return True
    if isinstance(historical_trees, dict) and historical_trees.get(p_head) == tree_sha:
        return True
    if isinstance(historical_identities, dict):
        hist = historical_identities.get((p_head, p_base))
        return hist is not None and hist[0] == tree_sha
    return False


def _matches_historical_codex_commit(commit_sha, tree_sha,
                                     historical_identities,
                                     historical_trees=None):
    if not (
        isinstance(commit_sha, str)
        and SHA1_RE.fullmatch(commit_sha) is not None
        and tree_sha is not None
    ):
        return False
    if isinstance(historical_trees, dict) and historical_trees.get(commit_sha) == tree_sha:
        return True
    if not isinstance(historical_identities, dict):
        return False
    # Block active completed legacy Codex findings whenever GitHub confirms
    # the historical commit's tree matches the current PR tree.
    return any(
        p_head == commit_sha and val is not None and val[0] == tree_sha
        for (p_head, _p_base), val in historical_identities.items()
    )


def _matches_gate2_identity(payload, head, base_sha, tree_sha,
                            identity_key=None, historical_identities=None):
    if _is_one_commit_identity_match(
        payload, head, base_sha, tree_sha, identity_key,
        historical_identities=historical_identities,
    ):
        return True
    return (
        payload["head_sha"] == head
        and (base_sha is None or payload["base_sha"] == base_sha)
        and (tree_sha is None or payload["tree_sha"] == tree_sha)
    )
