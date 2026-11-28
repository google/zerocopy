# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Legacy Codex summary verdicts for one PR head."""

import re

from .evidence import (
    authentic_summary, _codex_summary_has_completed_findings, latest_summary,
    _parse_codex_summary, Result, timestamp,
)
from .gate2_payload import _matches_historical_codex_commit


def _any_active_codex_findings_for_tree(comments, head, tree_sha,
                                        historical_identities,
                                        historical_trees=None):
    # Legacy Codex summaries record only a commit, so they match the current
    # head by SHA or a historical commit by its GitHub-verified tree.
    for comment in comments:
        if not authentic_summary(comment):
            continue
        try:
            review = _parse_codex_summary(comment["body"])
        except ValueError:
            continue
        if not _codex_summary_has_completed_findings(review):
            continue
        c_sha = review.get("commit_sha")
        if c_sha == head or _matches_historical_codex_commit(
            c_sha, tree_sha, historical_identities,
            historical_trees=historical_trees,
        ):
            return Result("failure", "Codex findings remain or the verdict is unknown")
    return None


def review_codex_result(head, comments, deleted_through=0, base_changed_at=None, *,
                        tree_sha=None,
                        historical_identities=None, historical_trees=None):
    """Read the latest authentic Codex summary; never fall back to an older success.

    The hidden v1 state is an observed integration format, not a documented
    OpenAI API contract. Recognize summary and state prefixes broadly enough to
    notice a replacement version, then require exactly the version understood
    here. A format change should stop merging and call for an adapter update.
    """
    latest = latest_summary(comments)
    if latest is None:
        return None
    historical_finding = _any_active_codex_findings_for_tree(
        comments, head, tree_sha,
        historical_identities, historical_trees=historical_trees,
    )
    # Comment IDs order creation. An edit to an older summary must not make it
    # supersede a newer, possibly incomplete review summary, while
    # still-present completed findings on the active identity remain blocking.
    if latest["id"] <= deleted_through:
        if historical_finding is not None:
            return historical_finding
        return Result("pending", "A newer summary was deleted; request a new summary")
    body = latest["body"]
    try:
        review = _parse_codex_summary(body)
    except ValueError as err:
        return Result("failure", str(err))

    # Security Review has an independent verdict. A clean security result,
    # emoji, or prose receipt cannot fill in a missing Code Review verdict.
    if review.get("commit_sha") != head:
        if historical_finding is not None:
            return historical_finding
        return Result("pending", "Codex has not reviewed this head commit")
    if review.get("status") != "completed":
        if historical_finding is not None:
            return historical_finding
        return Result("pending", "Waiting for a completed Codex Code Review")
    # Identity checks distinguish JSON false from null, zero, and empty strings.
    # Resolving threads by hand is insufficient: has_any_findings must also be
    # false, so Codex must publish a clean result for this revision.
    if (review.get("has_any_findings") is not False
            or review.get("has_unresolved_findings") is not False):
        return Result("failure", "Codex findings remain or the verdict is unknown")
    if historical_finding is not None:
        return historical_finding
    if base_changed_at is not None:
        # The JSON identifies only the head. After a retarget or force-push of
        # the base, require a newly created summary and a Code Review result
        # newer than that event. Merely editing an old summary, or recreating
        # it for a security-only review, must not revive an old Code Review.
        # This deliberately requires a fresh comment after a base change;
        # updated_at is not evidence that Code Review itself ran again.
        rows = [line for line in body.splitlines()
                if re.match(r"^\|[^|]*\*\*Code Review\*\*\s*\|", line)]
        completed = re.findall(r'<relative-time datetime="([^"]+)">', rows[0]) \
            if len(rows) == 1 and "**Completed**" in rows[0] else []
        try:
            changed = timestamp(base_changed_at)
            created = timestamp(latest.get("created_at"))
            if (created <= changed or len(completed) != 1
                    or timestamp(completed[0]) < created):
                return Result("pending", "Base changed; request a new Code Review summary")
        except ValueError:
            return Result("failure", "Cannot establish review freshness after base change")
    return Result("success", "Codex completed Code Review with no findings")
