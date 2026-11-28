# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Authentic comment and review evidence: verdict records, Codex summary
parsing, and the snapshots compared across reads."""

from dataclasses import dataclass
from datetime import datetime, timezone
import json
import re

from .constants import (
    BOT_ID, BOT_LOGIN, GATE2_AUTHORIZED_ASSOCIATIONS, GATE2_MARKER, STATE,
    SUMMARY,
)


@dataclass(frozen=True)
class Result:
    """A native commit-status state and the reason shown beside it."""

    state: str
    reason: str


def unique_object(pairs):
    """Reject ambiguous JSON rather than accepting the last duplicate key."""
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"Duplicate JSON key: {key}")
        result[key] = value
    return result


def authentic_summary(comment):
    """Authenticate the comment author, independently of the event sender."""
    user = comment.get("user") or {}
    return (user.get("id") == BOT_ID and user.get("login") == BOT_LOGIN
            and user.get("type") == "Bot"
            and SUMMARY in (comment.get("body") or ""))


def authentic_gate2_item(item, authorized_reviewers=None):
    """Authenticate a structured Gate 2 review or comment."""
    user = item.get("user") or {}
    login = user.get("login")
    user_id = user.get("id")
    if (not isinstance(login, str) or not login
            or not isinstance(user_id, int) or isinstance(user_id, bool)
            or GATE2_MARKER not in (item.get("body") or "")):
        return False
    if authorized_reviewers is not None:
        allowed = {entry.casefold() if isinstance(entry, str) else entry
                   for entry in authorized_reviewers}
        return login.casefold() in allowed or (user_id, login) in allowed
    return item.get("author_association") in GATE2_AUTHORIZED_ASSOCIATIONS


def latest_summary(comments):
    """Use the same authoritative comment for policy and freshness checks."""
    return max((c for c in comments if authentic_summary(c)),
               key=lambda c: c["id"], default=None)


def summary_snapshot(comments):
    """Compare legacy Codex summary inputs, ignoring unrelated comments."""
    latest = latest_summary(comments)
    return ((latest["id"], latest.get("created_at"), latest["body"])
            if latest is not None else None)


def codex_findings_snapshot(comments):
    """Snapshot all authentic Codex summaries carrying completed findings."""
    items = []
    for comment in comments:
        if not authentic_summary(comment):
            continue
        try:
            review = _parse_codex_summary(comment.get("body") or "")
        except ValueError:
            continue
        if _codex_summary_has_completed_findings(review):
            items.append((comment.get("id"), comment.get("created_at"), comment["body"]))
    items.sort(key=lambda row: (
        0 if isinstance(row[0], int) and not isinstance(row[0], bool) else 1,
        row[0] if isinstance(row[0], int) and not isinstance(row[0], bool) else str(row[0]),
    ))
    return tuple(items)


def review_snapshot(comments, reviews=(), authorized_reviewers=None):
    """Compare Gate 2 and legacy Codex decision inputs during reconciliation."""
    gate2_items = []
    for source, entries in (("comment", comments), ("review", reviews)):
        for item in entries:
            if authentic_gate2_item(item, authorized_reviewers):
                ts_key = "submitted_at" if source == "review" else "created_at"
                gate2_items.append((
                    source, item.get("id"), item.get(ts_key),
                    item.get("state"), item.get("commit_id"), item.get("body"),
                ))
    gate2_items.sort(key=lambda row: (row[0], str(row[1])))
    # A delta review depends on every legacy Codex summary on the PR, not
    # only the latest one or those with findings, so while any Gate 2 item is
    # present an edit to any summary forces a recheck.
    all_summaries = ()
    if gate2_items:
        all_summaries = tuple(sorted(
            ((c.get("id"), c.get("created_at"), c.get("body"))
             for c in comments if authentic_summary(c)),
            key=lambda row: str(row[0]),
        ))
    return (
        summary_snapshot(comments),
        codex_findings_snapshot(comments),
        tuple(gate2_items),
        all_summaries,
    )


def timestamp(value):
    """Reject missing or naive times instead of guessing a comparison zone."""
    if not isinstance(value, str):
        raise ValueError("Expected an aware timestamp")
    parsed = datetime.fromisoformat(value.replace("Z", "+00:00"))
    if parsed.utcoffset() is None:
        raise ValueError("Expected a timezone")
    return parsed.astimezone(timezone.utc)


def _parse_codex_summary(body):
    markers = re.findall(r"<!-- codex-review-state:.*?-->", body, re.DOTALL)
    if (body.count(SUMMARY) != 1
            or "<!-- codex-pull-request-review-summary -->" not in body
            or body.count(STATE) != 1 or len(markers) != 1):
        raise ValueError("Unrecognized or ambiguous Codex summary")
    match = re.fullmatch(r"<!-- codex-review-state:v1 (.*?) -->", markers[0],
                         re.DOTALL)
    if match is None:
        raise ValueError("Unsupported Codex review-state version")
    try:
        payload = json.loads(match[1], object_pairs_hook=unique_object)
        review = payload["code_review"]
        if not isinstance(review, dict):
            raise ValueError("Code Review state is not an object")
    except (ValueError, TypeError, KeyError) as err:
        raise ValueError("Malformed Codex Code Review state") from err
    return review


def _codex_summary_has_completed_findings(review):
    return (
        review.get("status") == "completed"
        and (review.get("has_any_findings") is not False
             or review.get("has_unresolved_findings") is not False)
    )
