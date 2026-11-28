# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Read-context snapshots and commit-status combination for reconciliation."""

from collections import defaultdict
from dataclasses import dataclass

from .evidence import Result
from .gate2_payload import parse_gate2_payload


def pull_snapshot(pulls):
    """Keep the PR identities that affect a commit's shared status."""
    return sorted((pull["number"], pull["head"]["sha"], pull["base"]["ref"],
                   pull["base"]["sha"]) for pull in pulls)


@dataclass(frozen=True)
class ReviewContext:
    """Comparable API observations, not an atomic GitHub transaction.

    Keep decision-relevant metadata together so adding another dependency also
    adds it to the final equality check. Summary bodies are rechecked separately
    so a comment read failure can block its PR without losing other verdicts.
    """

    pulls: tuple
    deleted: dict
    queues: dict
    bases: dict


def read_context(github, pulls=None):
    pulls = github.pulls() if pulls is None else pulls
    deleted = github.deleted_summaries()
    queues = github.queue_groups()
    bases = github.base_changes()
    numbers = {pull["number"] for pull in pulls}
    if set(bases) != numbers:
        raise RuntimeError("PR list and base history differ; recheck required")
    return ReviewContext(tuple(pull_snapshot(pulls)),
                         {n: deleted.get(n, 0) for n in numbers}, queues, bases)


def require_clean(results, success_reason):
    """Apply one all-members rule to shared heads and generated queue heads.

    Empty membership is unknown, never vacuous approval. Findings take
    precedence over waiting; any non-success result prevents success.
    """
    results = list(results)
    if not results:
        return Result("pending", "Unknown review membership")
    blockers = [result for result in results if result.state != "success"]
    if blockers:
        return next((r for r in blockers if r.state == "failure"), blockers[0])
    return Result("success", success_reason)


def combine_results(pulls, results):
    """Require each open PR sharing a commit to have its own clean result.

    A status belongs to a commit, not to a PR. Publishing independent answers
    under the same context lets the last PR overwrite the others. Group all
    open PRs, including drafts and stacks targeting other branches, so a clean
    review of one diff cannot supply a missing review of another diff.
    """
    groups = defaultdict(list)
    for pull in pulls:
        groups[pull["head"]["sha"]].append(pull["number"])
    combined = {}
    for head, numbers in groups.items():
        combined[head] = require_clean(
            (Result(results[n].state, f"PR #{n}: {results[n].reason}")
             for n in numbers),
            f"Clean Gate 2 review for all {len(numbers)} PR(s)")
    return combined


def publish_results(github, results, publish):
    """Use the same reporting path for normal verdicts and failed reads."""
    for head, result in sorted(results.items()):
        print(f"{head}: {result.state}: {result.reason}")
        if publish:
            github.publish(head, result)


def _parse_gate2_payload_for_reconcile(body):
    try:
        payload, _, _, _ = parse_gate2_payload(body)
        has_findings = (
            payload["verdict"] == "findings" or bool(payload.get("findings"))
        )
        return payload, has_findings
    except ValueError:
        try:
            payload, _, _, _ = parse_gate2_payload(
                body, strict_identity_key=False
            )
        except ValueError:
            return None, False
        has_findings = (
            payload["verdict"] == "findings" or bool(payload.get("findings"))
        )
        if not has_findings:
            return None, False
        return payload, True
