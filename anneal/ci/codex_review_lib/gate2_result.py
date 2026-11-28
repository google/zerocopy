# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Gate 2 verdict evaluation for one PR head."""

from datetime import datetime, timezone

from .constants import GATE2_DELTA_RISK_TIERS
from .evidence import (
    authentic_gate2_item, authentic_summary, _parse_codex_summary, Result,
    timestamp,
)
from .gate2_payload import (
    _all_seats_finished, canonical_family, _delta_payload_problem,
    _gate2_item_timestamp, _has_verified_historical_one_commit_identity,
    _has_verified_historical_same_tree, _is_non_empty_str,
    _is_one_commit_identity_match, _is_structured_identity_key,
    parse_gate2_payload,
)


def pr_paths(files):
    paths = set()
    for entry in files:
        if not isinstance(entry, dict) or not _is_non_empty_str(entry.get("filename")):
            raise ValueError("Invalid commit file entry")
        paths.add(entry["filename"])
        previous = entry.get("previous_filename")
        if previous is not None:
            if not _is_non_empty_str(previous):
                raise ValueError("Invalid commit file entry")
            paths.add(previous)
    return paths


def _gate2_failure_heads(comments, reviews, authorized_reviewers):
    """Heads named by authentic Gate 2 items that have findings or fail."""
    heads = set()
    for source, entries in (("comment", comments), ("review", reviews)):
        for item in entries:
            if not authentic_gate2_item(item, authorized_reviewers):
                continue
            try:
                payload, _, _, _ = parse_gate2_payload(
                    item.get("body") or "", strict_identity_key=False,
                )
            except ValueError:
                continue
            if (payload["findings"] or payload["verdict"] == "findings"
                    or _is_blocking_non_finding_failure(
                        source, item, payload["head_sha"], payload["base_sha"],
                        payload["tree_sha"])):
                heads.add(payload["head_sha"])
    return heads


def _evaluate_gate2_item(source, item, head, base_sha, tree_sha, base_changed_at,
                         identity_key=None, historical_identities=None,
                         historical_trees=None,
                         *, strict_identity_key=True,
                         allow_historical_findings=False,
                         allow_historical_failures=False):
    body = item.get("body") or ""
    # allow_historical_failures evaluates items on a GitHub-verified historical
    # commit with this one-commit identity even without a payload
    # identity_key, so callers can carry that commit's failures forward.
    try:
        payload, reviewer_norm, author_norm, completed_seat_families = parse_gate2_payload(
            body, strict_identity_key=strict_identity_key,
        )
    except ValueError as err:
        msg = str(err)
        if "Ambiguous" in msg:
            return Result("failure", "Ambiguous Gate 2 review marker"), None
        if "Unsupported" in msg:
            return Result("failure", "Unsupported Gate 2 review version"), None
        if "delta" in msg.lower():
            return Result("failure", "Malformed Gate 2 delta review payload"), None
        if "verdict" in msg.lower() or "findings" in msg.lower():
            return Result("failure", "Malformed or contradictory Gate 2 verdict or findings"), None
        return Result("failure", "Malformed Gate 2 review payload"), None
    try:
        entry_ts = _gate2_item_timestamp(source, item)
    except ValueError:
        return Result("failure", "Missing or invalid Gate 2 review timestamp"), None

    if source == "review" or "state" in item:
        review_state = item.get("state")
        if review_state == "APPROVED":
            return Result("failure", "Gate 2 review must use COMMENT, never APPROVE"), payload
    if (source == "review" or "commit_id" in item) and item.get("commit_id") != payload["head_sha"]:
        return Result("failure", "Gate 2 review commit_id does not match payload head_sha"), payload
    identity_matched = _is_one_commit_identity_match(
        payload, head, base_sha, tree_sha, identity_key,
        historical_identities=historical_identities,
    )
    has_findings = bool(payload["findings"] or payload["verdict"] == "findings")
    exact_finding_matched = (
        allow_historical_findings
        and has_findings
        and payload["head_sha"] == head
        and base_sha is not None
        and payload["base_sha"] == base_sha
        and tree_sha is not None
        and payload["tree_sha"] == tree_sha
    )
    historical_finding_matched = (
        allow_historical_findings
        and has_findings
        and (
            _has_verified_historical_one_commit_identity(
                payload, head, base_sha, tree_sha, identity_key,
                historical_identities,
            )
            or _has_verified_historical_same_tree(
                payload, head, base_sha, tree_sha,
                historical_identities, historical_trees,
            )
        )
    )
    historical_failure_matched = (
        allow_historical_failures
        and _has_verified_historical_one_commit_identity(
            payload, head, base_sha, tree_sha, identity_key,
            historical_identities,
        )
    )
    effective_identity_matched = (
        identity_matched or exact_finding_matched or historical_finding_matched
        or historical_failure_matched
    )
    if not effective_identity_matched and payload["head_sha"] != head:
        return Result("pending", "Gate 2 has not reviewed this head commit"), payload
    if reviewer_norm == author_norm:
        return Result("failure", "Gate 2 reviewer_family must differ from author_family"), payload
    if (completed_seat_families is not None
            and payload["verdict"] in ("clean", "findings")
            and not any(fam != author_norm for fam in completed_seat_families)):
        return Result("failure", "Gate 2 panel_seats requires a completed cross-family seat"), payload
    if tree_sha is None:
        return Result("failure", "Cannot verify PR head tree SHA for Gate 2 review"), payload
    if payload["tree_sha"] != tree_sha:
        return Result("failure", "Gate 2 review tree_sha does not match head commit tree"), payload
    if base_sha is None:
        return Result("failure", "Cannot verify PR base SHA for Gate 2 review"), payload
    if not effective_identity_matched:
        if payload["base_sha"] != base_sha:
            return Result("pending", "Base changed; request a new Gate 2 review"), payload
        payload_ik = payload.get("identity_key")
        if (strict_identity_key
                and isinstance(identity_key, str)
                and _is_structured_identity_key(payload_ik)
                and payload_ik != identity_key):
            return Result("failure", "Gate 2 review identity_key does not match commit identity"), payload
        if (payload.get("merge_base") is not None
                and payload["merge_base"] != payload["base_sha"]):
            return Result("failure", "Gate 2 review merge_base does not match base_sha"), payload

    if source == "review" or "state" in item:
        review_state = item.get("state")
        if review_state in ("PENDING", "DISMISSED"):
            if payload["findings"]:
                return Result("failure", f"Gate 2 review reported {len(payload['findings'])} finding(s)"), payload
            return Result("pending", f"Gate 2 review is {review_state.lower()}"), payload
        if review_state == "CHANGES_REQUESTED":
            if payload["findings"]:
                return Result("failure", f"Gate 2 review reported {len(payload['findings'])} finding(s)"), payload
            return Result("failure", "Gate 2 review must use COMMENT, not CHANGES_REQUESTED"), payload
        if review_state != "COMMENTED":
            return Result("failure", "Unsupported Gate 2 review state"), payload

    if payload["findings"] or payload["verdict"] == "findings":
        return Result("failure", f"Gate 2 review reported {len(payload['findings'])} finding(s)"), payload
    # A stable pull.base.sha does not prove which base was reviewed, so a
    # review recorded against the current base_sha must postdate the last
    # base change, with or without a matching one-commit identity. Only
    # transfers from a different, GitHub-verified base_sha skip this check.
    # It runs after every failure above, so a base change can turn a would-be
    # pass into pending but never makes a failing review stop blocking.
    if payload["base_sha"] == base_sha and base_changed_at is not None:
        try:
            changed = timestamp(base_changed_at)
        except ValueError:
            return Result("failure", "Cannot establish Gate 2 freshness after base change"), payload
        if entry_ts <= changed:
            return Result("pending", "Base changed; request a new Gate 2 review"), payload
    if payload["verdict"] == "incomplete":
        return Result("pending", "Waiting for a completed Gate 2 review"), payload
    return Result("success", f"Independent cross-family Gate 2 review passed ({payload['reviewer_family']})"), payload


def _gate2_item_sort_key(entry):
    min_utc = datetime.min.replace(tzinfo=timezone.utc)
    source, item = entry
    try:
        ts = _gate2_item_timestamp(source, item)
        invalid = False
    except ValueError:
        ts = min_utc
        invalid = True
    return (invalid, ts, 0 if source == "comment" else 1, item["id"])


def _is_blocking_non_finding_failure(source, item, p_head, p_base, p_tree):
    """Whether an item fails on its own recorded (head, base, tree).

    Mirrors _find_active_gate2_failure: malformed non-finding items and items
    with a stale merge_base never block, so they need no verification.
    """
    res, payload = _evaluate_gate2_item(
        source, item, p_head, p_base, p_tree, None,
    )
    if payload is None or res.state != "failure":
        return False
    return (payload.get("merge_base") is None
            or payload["merge_base"] == payload["base_sha"])


def _find_active_gate2_failure(entries, head, base_sha, tree_sha,
                               base_changed_at, identity_key,
                               historical_identities, historical_trees,
                               *, deleted_through=0, include_non_findings=True):
    for source, item in entries:
        prior_res, prior_payload = _evaluate_gate2_item(
            source, item, head, base_sha, tree_sha, base_changed_at,
            identity_key=identity_key,
            historical_identities=historical_identities,
            historical_trees=historical_trees,
            allow_historical_findings=True,
            allow_historical_failures=True,
        )
        strict_failed = prior_payload is None
        if strict_failed:
            prior_res, prior_payload = _evaluate_gate2_item(
                source, item, head, base_sha, tree_sha, base_changed_at,
                identity_key=identity_key,
                historical_identities=historical_identities,
                historical_trees=historical_trees,
                strict_identity_key=False,
                allow_historical_findings=True,
                allow_historical_failures=True,
            )
        if prior_payload is None or prior_res.state != "failure":
            continue
        has_findings = bool(
            prior_payload["findings"] or prior_payload["verdict"] == "findings"
        )
        if strict_failed and not has_findings:
            continue
        exact_match = (
            prior_payload["head_sha"] == head
            and (base_sha is None or prior_payload["base_sha"] == base_sha)
            and (tree_sha is None or prior_payload["tree_sha"] == tree_sha)
        )
        if has_findings:
            if (exact_match
                    or _is_one_commit_identity_match(
                        prior_payload, head, base_sha, tree_sha, identity_key,
                        historical_identities=historical_identities,
                    )
                    or _has_verified_historical_one_commit_identity(
                        prior_payload, head, base_sha, tree_sha, identity_key,
                        historical_identities,
                    )
                    or _has_verified_historical_same_tree(
                        prior_payload, head, base_sha, tree_sha,
                        historical_identities, historical_trees,
                    )):
                return prior_res, prior_payload
            continue
        if not include_non_findings or (source == "comment" and item["id"] <= deleted_through):
            continue
        # Non-findings failures (CHANGES_REQUESTED, APPROVED, same-family,
        # mismatched commit_id) remain blocking on the exact identity and on
        # any GitHub-verified historical commit with this one-commit identity
        # (the commits a clean verdict could transfer from), unless invalidated
        # by a mismatched structured identity_key or merge_base.
        identity_applicable = (
            exact_match
            or _is_one_commit_identity_match(
                prior_payload, head, base_sha, tree_sha, identity_key,
                historical_identities=historical_identities,
            )
            or _has_verified_historical_one_commit_identity(
                prior_payload, head, base_sha, tree_sha, identity_key,
                historical_identities,
            )
        )
        payload_ik = prior_payload.get("identity_key")
        ik_applicable = not (
            isinstance(identity_key, str)
            and _is_structured_identity_key(payload_ik)
            and payload_ik != identity_key
        )
        merge_base_applicable = (
            prior_payload.get("merge_base") is None
            or prior_payload["merge_base"] == prior_payload["base_sha"]
        )
        if identity_applicable and ik_applicable and merge_base_applicable:
            return prior_res, prior_payload
    return None


def review_gate2_result(head, comments, reviews=(), deleted_through=0,
                        base_changed_at=None, base_sha=None, tree_sha=None,
                        authorized_reviewers=None, identity_key=None,
                        historical_identities=None, historical_trees=None):
    """Evaluate structured anneal-gate2-review:v1 reviews and comments."""
    comment_candidates = [c for c in comments if authentic_gate2_item(c, authorized_reviewers)]
    review_candidates = [r for r in reviews if authentic_gate2_item(r, authorized_reviewers)]
    if not comment_candidates and not review_candidates:
        return None, None
    all_items = sorted(
        [("review", r) for r in review_candidates]
        + [("comment", c) for c in comment_candidates],
        key=_gate2_item_sort_key,
    )
    eligible = [
        ("review", r) for r in review_candidates
    ] + [
        ("comment", c) for c in comment_candidates if c["id"] > deleted_through
    ]
    if not eligible:
        # deleted_through only prevents older comments from approving; it must
        # never waive still-present finding comments on the active identity.
        prior_finding = _find_active_gate2_failure(
            all_items, head, base_sha, tree_sha, base_changed_at,
            identity_key, historical_identities, historical_trees,
            deleted_through=deleted_through, include_non_findings=False,
        )
        if prior_finding is not None:
            return prior_finding
        return Result("pending", "A newer Gate 2 comment was deleted; request a new review"), None

    ordered = sorted(eligible, key=_gate2_item_sort_key)
    latest_source, latest_item = ordered[-1]
    latest_res, latest_payload = _evaluate_gate2_item(
        latest_source, latest_item, head, base_sha, tree_sha, base_changed_at,
        identity_key=identity_key,
        historical_identities=historical_identities,
        historical_trees=historical_trees,
        allow_historical_findings=True,
    )
    if latest_res.state != "failure":
        # A later clean or incomplete Gate 2 review on the same identity or tree
        # cannot silently erase still-present failures (including finding
        # comments with id <= deleted_through). The latest item is included
        # too: as a failure on a verified historical commit with this identity
        # it evaluates as pending above, yet it must still block.
        # _find_active_gate2_failure returns only failures, so a clean latest
        # item never passes through it.
        active_failure = _find_active_gate2_failure(
            all_items, head, base_sha, tree_sha, base_changed_at,
            identity_key, historical_identities, historical_trees,
            deleted_through=deleted_through, include_non_findings=True,
        )
        if active_failure is not None:
            return active_failure
    if (latest_res.state == "success"
            and latest_payload.get("review_mode") == "delta"):
        problem = _delta_review_problem(
            all_items, comments, latest_item, latest_payload,
            deleted_through, historical_trees, base_sha, base_changed_at,
        )
        if problem is not None:
            return Result("pending", f"{problem}; request a full Gate 2 review"), latest_payload
    return latest_res, latest_payload


def _delta_review_problem(entries, comments, delta_item, delta_payload,
                          deleted_through, historical_trees, base_sha,
                          base_changed_at):
    """Why a passing delta review is not a complete review, or None.

    `entries` are every authentic Gate 2 item on the PR, deleted comments
    included, in `_gate2_item_sort_key` order. The anchor is the item
    immediately before the delta review, so delta reviews never chain.
    Findings from every earlier item, not only the anchor, must be audited.
    `historical_trees` maps commits to their GitHub-verified trees and must
    hold the anchor's head.
    """
    _, _, _, completed_seat_families = parse_gate2_payload(
        delta_item.get("body") or "",
    )
    problem = _delta_payload_problem(delta_payload, completed_seat_families)
    if problem is not None:
        return problem
    # A deleted Gate 2 item or Codex summary may have been the anchor, an
    # intervening item, or an unaudited finding; the journal records only
    # that a deletion happened, so the history cannot be reconstructed.
    if deleted_through:
        return "Delta Gate 2 review follows a deleted Gate 2 item or Codex summary"
    # With no deletion recorded, every authentic item is eligible, so the
    # delta review, the latest eligible item, is the latest of all and the
    # anchor and audit checks below see every other item.
    pos = next(i for i, (_, item) in enumerate(entries) if item is delta_item)
    if pos == 0:
        return "Delta Gate 2 review has no preceding full review"
    source, item = entries[pos - 1]
    # Only a PR review binds its payload to a commit (`commit_id`).
    if source != "review":
        return "Delta Gate 2 review must directly follow a full PR review"
    try:
        anchor, reviewer_norm, author_norm, _ = parse_gate2_payload(
            item.get("body") or "",
        )
    except ValueError:
        return "Delta Gate 2 review's preceding review is malformed"
    if anchor.get("review_mode", "full") != "full":
        return "Delta Gate 2 review must directly follow a full review"
    if anchor["head_sha"] != delta_payload["delta_from"]:
        return "Delta Gate 2 review delta_from is not the preceding review's head"
    if anchor["base_sha"] != delta_payload["base_sha"]:
        return "Delta Gate 2 review spans a base change"
    # Like any review recorded against the current base, the anchor must
    # postdate the last base change (see `_evaluate_gate2_item`). The delta
    # review, on the same base, passed that check, so `base_changed_at` is
    # valid, and the anchor sorts before it, so its timestamp is valid too.
    if (anchor["base_sha"] == base_sha and base_changed_at is not None
            and _gate2_item_timestamp(source, item) <= timestamp(base_changed_at)):
        return "Delta Gate 2 review spans a base change"
    if (item.get("state") != "COMMENTED"
            or item.get("commit_id") != anchor["head_sha"]
            or reviewer_norm == author_norm
            or anchor["verdict"] not in ("clean", "findings")
            or anchor.get("merge_base", anchor["base_sha"]) != anchor["base_sha"]):
        return "Delta Gate 2 review's preceding review is not a complete cross-family review"
    if (not _all_seats_finished(anchor.get("panel_seats"))
            or not any(canonical_family(seat["family"], allow_human=False) != author_norm
                       for seat in anchor["panel_seats"])
            or (anchor.get("coverage") or {}).get("blocked", 0) != 0):
        return "Delta Gate 2 review's preceding review is not a complete panel"
    if anchor.get("risk_tier") not in GATE2_DELTA_RISK_TIERS:
        return "Delta Gate 2 review's preceding review lacks a non-TCB risk_tier"
    # The anchor's recorded tree decides which earlier findings are on it,
    # so it must match the tree GitHub reports for the anchor's head.
    if (not isinstance(historical_trees, dict)
            or historical_trees.get(anchor["head_sha"]) != anchor["tree_sha"]):
        return "Cannot verify the tree of the delta Gate 2 review's preceding review"
    audited = {entry["id"] for entry in delta_payload["prior_findings_status"]}
    # One audit entry must not stand for two findings that share an id.
    seen = set()
    for _, earlier in entries[:pos]:
        try:
            payload, _, _, _ = parse_gate2_payload(earlier.get("body") or "")
        except ValueError:
            return "Delta Gate 2 review follows a malformed Gate 2 item"
        on_anchor = (payload["head_sha"] == anchor["head_sha"]
                     or payload["tree_sha"] == anchor["tree_sha"])
        for finding in payload["findings"]:
            if on_anchor and finding["severity"] in ("P0", "P1"):
                return "Delta Gate 2 review follows a P0 or P1 finding"
            if (not _is_non_empty_str(finding.get("id"))
                    or finding["id"] not in audited):
                return "Delta Gate 2 review does not audit every earlier finding"
            if finding["id"] in seen:
                return "Delta Gate 2 review follows findings that share an id"
            seen.add(finding["id"])
    for comment in comments:
        if not authentic_summary(comment):
            continue
        try:
            review = _parse_codex_summary(comment.get("body") or "")
        except ValueError:
            review = {}
        if (review.get("status") != "completed"
                or review.get("has_any_findings") is not False
                or review.get("has_unresolved_findings") is not False):
            return "Delta Gate 2 review follows a legacy Codex summary that is not clean"
    return None
