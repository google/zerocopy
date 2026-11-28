# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Evaluate Gate 2 cross-family reviews, legacy Codex summaries, and propose commit statuses.

The deployed workflow runs this standard-library adapter only as manually
dispatched, read-only diagnostics. The former publisher and deletion recorder
remain available for the research tracked in issue #4013. Neither write mode
runs in that workflow. PR code and comment contents are never executed.
The default mode reads live inputs and prints proposed statuses. Explicit
--publish and --record-deletion retain the former gate's two write effects.
"""

import argparse
import hashlib
import json
import io
import os
import re
import sys
from urllib.error import HTTPError
from urllib.request import Request, urlopen

# Most of the evaluator lives in the `codex_review_lib` package next to this
# file. What stays here is everything the carry-forward mutation test edits
# (`CF_MUTANTS` in `codex_review_property_tests/support.py`), plus the code
# that calls it: that test mutates and re-executes this file's source alone.
#
# `python3 -I` leaves this script's directory off `sys.path`; put it back, as
# non-isolated Python would (`-I` still ignores PYTHONPATH and user
# site-packages). Disable bytecode first so importing the package never
# writes `__pycache__` into the checkout.
sys.dont_write_bytecode = True
if os.path.dirname(os.path.abspath(__file__)) not in sys.path:
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from codex_review_lib.constants import (
    BOT_ID, BOT_LOGIN, SUMMARY, STATE, GATE2_MARKER,
    GATE2_AUTHORIZED_ASSOCIATIONS, SHA1_RE, SHA256_RE, ONE_IDENTITY_RE,
    MULTI_IDENTITY_RE, FAMILY_RE, DISALLOWED_FAMILIES,
    CANONICAL_FAMILY_PREFIXES, GATE2_VERDICTS, GATE2_SEVERITIES,
    GATE2_REQUIRED_KEYS, GATE2_OPTIONAL_KEYS, GATE2_FINDING_KEYS,
    GATE2_PANEL_SEAT_KEYS, GATE2_REVIEW_MODES, GATE2_DELTA_RISK_TIERS,
    GATE2_DELTA_FAMILIES, GATE2_PRIOR_FINDING_STATUSES,
)
from codex_review_lib.evidence import (
    Result, unique_object, authentic_summary, authentic_gate2_item,
    latest_summary, summary_snapshot, codex_findings_snapshot, review_snapshot,
    timestamp, _parse_codex_summary, _codex_summary_has_completed_findings,
)
from codex_review_lib.gate2_payload import (
    canonical_family, _is_non_empty_str, _is_int_ge, _validate_finding,
    _validate_panel_seats, _validate_prior_findings_status, _validate_coverage,
    parse_gate2_payload, _all_seats_finished, _validate_review_mode,
    _delta_payload_problem, _gate2_item_timestamp, _is_structured_identity_key,
    _is_one_commit_identity_match,
    _has_verified_historical_one_commit_identity,
    _has_verified_historical_same_tree, _matches_historical_codex_commit,
    _matches_gate2_identity,
)
from codex_review_lib.gate2_result import (
    pr_paths, _gate2_failure_heads, _evaluate_gate2_item, _gate2_item_sort_key,
    _is_blocking_non_finding_failure, _find_active_gate2_failure,
    review_gate2_result, _delta_review_problem,
)
from codex_review_lib.codex_summary import (
    _any_active_codex_findings_for_tree, review_codex_result,
)
from codex_review_lib.status_context import (
    pull_snapshot, ReviewContext, read_context, require_clean, combine_results,
    publish_results, _parse_gate2_payload_for_reconcile,
)


CONTEXT = "Codex review"
# The gate uses the standard Actions token. Repository writers and ordinary
# review of workflow changes are trusted; no separate publisher is provisioned.
PUBLISHER_LOGIN = "github-actions[bot]"
# Deletions remove evidence from the comments API. Record each deletion as an
# immutable, uniquely named commit status on Anneal's initial commit. This
# stable anchor survives branch moves without needing a database, a new ref,
# contents-write permission, or a stored copy of the deleted prose.
STATE_ANCHOR = "8950b5afa6444859c21fb4d100e21dd283afb6d6"
DELETION_CONTEXT = "Codex summary deletion/"


# Rebase-only carry-forward. A base change may touch this PR file only when
# the PR's own added and removed lines in it are unchanged: each line names
# its file and digest, so a line's meaning does not depend on its context.
CARRY_FORWARD_OVERLAP_PATHS = frozenset({"anneal/trusted/root-manifest.sha256"})
# Base changes to the rules that govern reviews (or to this evaluator)
# always need a new review: CI cannot tell whether they got stricter.
CARRY_FORWARD_POLICY_PATHS = frozenset({
    ".gemini/styleguide.md", "anneal/.gemini/styleguide.md",
    "anneal/docs/codex-review.md", "anneal/docs/review-policy-design.md",
    "anneal/docs/rustc-workarounds.md", "anneal/docs/trust-model.md",
    "anneal/ci/codex_review.py",
    "anneal/META_PRINCIPLES.md", "anneal/PRINCIPLES.md",
    "anneal/THREAT_MODEL.md",
})
# Agent instruction files anywhere in the tree.
CARRY_FORWARD_POLICY_BASENAMES = frozenset({
    "AGENTS.md", "AGENTS.override.md", "CLAUDE.md", "GEMINI.md",
})
CARRY_FORWARD_POLICY_PREFIXES = (
    ".github/", "anneal/.github/", "skills/", "anneal/skills/",
    "anneal/ci/codex_review_lib/",
)
# GitHub truncates a commit's or comparison's file list at 300 entries.
MAX_API_FILES = 300
_DIFF_HEADER_RE = re.compile(r"^diff --git a/(.*) b/(.*)$")
_DIFF_MODE_RE = re.compile(
    r"^(?:old mode|new mode|new file mode|deleted file mode) ([0-7]{6})$"
)
_DIFF_INDEX_MODE_RE = re.compile(r"^index [0-9a-f]+\.\.[0-9a-f]+ ([0-7]{6})$")


def _patch_change_lines(patch):
    """A unified diff's added, removed, and no-newline lines, in order."""
    return [line for line in patch.split("\n")
            if line.startswith(("+", "-", "\\"))]


def _file_change_key(entry, relaxed_paths):
    if not isinstance(entry, dict):
        raise ValueError("Invalid commit file entry")
    name = entry.get("filename")
    status = entry.get("status")
    patch = entry.get("patch")
    previous = entry.get("previous_filename")
    blob = entry.get("sha")
    if (not _is_non_empty_str(name) or not _is_non_empty_str(status)
            or not isinstance(patch, str)
            or (previous is not None and not _is_non_empty_str(previous))):
        # A missing patch (binary or oversized file) cannot be compared.
        raise ValueError("Uncomparable commit file entry")
    if name in relaxed_paths and status == "modified":
        # The base changed this allowlisted file, so its blob differs.
        content = None
    elif isinstance(blob, str) and SHA1_RE.fullmatch(blob) is not None:
        # The base did not touch the file, so the result must be identical.
        content = blob
    else:
        raise ValueError("Commit file entry has no blob SHA")
    return name, (status, previous, content, tuple(_patch_change_lines(patch)))


def rebase_only_patch_equivalent(old_files, new_files, relaxed_paths=frozenset()):
    """Whether two one-commit patches make exactly the same changes.

    Context lines and hunk positions may differ. The file set, statuses,
    rename sources, added and removed lines, and resulting blobs may not,
    except that `relaxed_paths` (allowlisted files the base changed) skip
    the blob comparison.
    """
    if (not isinstance(old_files, list) or not isinstance(new_files, list)
            or not old_files or len(old_files) >= MAX_API_FILES
            or len(new_files) >= MAX_API_FILES):
        return False
    try:
        old = dict(_file_change_key(f, relaxed_paths) for f in old_files)
        new = dict(_file_change_key(f, relaxed_paths) for f in new_files)
    except ValueError:
        return False
    return len(old) == len(old_files) and len(new) == len(new_files) and old == new


def _change_set(files):
    """A commit's file names and added and removed lines, base-independent.

    Returns None when a file has no comparable patch.
    """
    if not isinstance(files, list) or len(files) >= MAX_API_FILES:
        return None
    changes = set()
    for entry in files:
        if (not isinstance(entry, dict) or not _is_non_empty_str(entry.get("filename"))
                or not isinstance(entry.get("patch"), str)):
            return None
        changes.add((entry["filename"], tuple(_patch_change_lines(entry["patch"]))))
    return frozenset(changes)


def diff_file_modes(diff_text):
    """Maps each file in a `git diff` to its mode header lines.

    GitHub's JSON file list omits modes, so they come from the raw diff.
    Returns None when the diff cannot be parsed.
    """
    if not isinstance(diff_text, str):
        return None
    modes, current = {}, None
    for line in diff_text.split("\n"):
        if line.startswith("diff --git "):
            header = _DIFF_HEADER_RE.match(line)
            if header is None or header.group(2) in modes:
                return None
            current = header.group(2)
            modes[current] = []
        elif current is None:
            continue
        elif line.startswith(("@@", "--- ", "+++ ", "Binary ")):
            current = None
        elif _DIFF_MODE_RE.match(line):
            modes[current].append(line)
        else:
            index = _DIFF_INDEX_MODE_RE.match(line)
            if index:
                modes[current].append(f"index {index.group(1)}")
    # `git diff` names a mode for every file; a section without one means
    # an unexpected or truncated format.
    if any(not lines for lines in modes.values()):
        return None
    return modes


def base_drift_allows_carry_forward(compare_status, base_files, paths):
    """Returns the allowlisted PR files the base touched, or None.

    The base must have moved strictly forward without touching any PR file
    outside the allowlist or any review-governing file; the caller still
    requires the PR's own lines in the returned files to be unchanged.
    """
    if (compare_status != "ahead" or not isinstance(base_files, list)
            or not base_files or len(base_files) >= MAX_API_FILES):
        return None
    relaxed = set()
    for entry in base_files:
        if not isinstance(entry, dict) or not _is_non_empty_str(entry.get("filename")):
            return None
        previous = entry.get("previous_filename")
        if previous is not None and not _is_non_empty_str(previous):
            return None
        touched = {entry["filename"]} | ({previous} if previous else set())
        if any(path in CARRY_FORWARD_POLICY_PATHS
               or path.startswith(CARRY_FORWARD_POLICY_PREFIXES)
               or path.rsplit("/", 1)[-1] in CARRY_FORWARD_POLICY_BASENAMES
               for path in touched):
            return None
        for path in touched & paths:
            if path not in CARRY_FORWARD_OVERLAP_PATHS:
                return None
            relaxed.add(path)
    return frozenset(relaxed)


def _is_valid_cross_family_gate2_item(source, item, authorized_reviewers,
                                      deleted_through=0):
    """Whether `item` is an authentic, well-formed cross-family Gate 2 entry."""
    if not authentic_gate2_item(item, authorized_reviewers):
        return False
    if ((source == "review" or "state" in item)
            and item.get("state") != "COMMENTED"):
        return False
    try:
        payload, _, author_norm, completed_seat_families = parse_gate2_payload(
            item.get("body") or ""
        )
    except ValueError:
        return False
    if (completed_seat_families is not None
            and not any(fam != author_norm for fam in completed_seat_families)):
        return False
    has_findings = bool(payload["findings"] or payload["verdict"] == "findings")
    if source == "comment" and item["id"] <= deleted_through and not has_findings:
        return False
    res, _ = _evaluate_gate2_item(
        source, item, payload["head_sha"], payload["base_sha"],
        payload["tree_sha"], None,
    )
    return res.state in ("success", "pending") or (
        has_findings and res.reason.startswith("Gate 2 review reported ")
    )


def _carry_forward_blocked_by_history(comments, reviews, authorized_reviewers,
                                      anchor_head, anchor_tree,
                                      deleted_through=0):
    """Whether any Gate 2 or fallback Codex evidence on the anchor blocks.

    Any Gate 2 item recorded on the anchor's head or tree (every commit with
    the anchor's one-commit identity has that tree) that has findings or fails
    on its own recorded identity stops carry-forward, mirroring which failures
    the normal rules keep blocking. Carry-forward anchors on a verified clean
    cross-family Gate 2 review, so legacy Codex summaries never block it; the
    legacy summary loop remains as defense-in-depth for direct callers when no
    authentic cross-family Gate 2 entry exists on the PR.
    """
    has_authentic_gate2 = False
    for source, entries in (("comment", comments), ("review", reviews)):
        for item in entries:
            if not authentic_gate2_item(item, authorized_reviewers):
                continue
            if _is_valid_cross_family_gate2_item(
                    source, item, authorized_reviewers, deleted_through):
                has_authentic_gate2 = True
            try:
                payload, _, _, _ = parse_gate2_payload(
                    item.get("body") or "", strict_identity_key=False,
                )
            except ValueError:
                continue
            if (payload["head_sha"] != anchor_head
                    and payload["tree_sha"] != anchor_tree):
                continue
            if payload["findings"] or payload["verdict"] == "findings":
                return True
            if source == "comment" and item["id"] <= deleted_through:
                continue
            if _is_blocking_non_finding_failure(
                    source, item, payload["head_sha"], payload["base_sha"],
                    payload["tree_sha"]):
                return True
    if has_authentic_gate2:
        return False
    for comment in comments:
        if not authentic_summary(comment):
            continue
        try:
            review = _parse_codex_summary(comment.get("body") or "")
        except ValueError:
            return True
        if (review.get("status") != "completed"
                or review.get("has_any_findings") is not False
                or review.get("has_unresolved_findings") is not False):
            return True
    return False


def _carry_forward_result(head, comments, reviews, deleted_through, base_sha,
                          tree_sha, authorized_reviewers, identity_key,
                          verifier):
    """Carry the latest clean Gate 2 review forward across a rebase.

    The latest eligible Gate 2 item must be a clean review of an earlier
    head on a different base. `verifier` must confirm with GitHub data
    that the PR was only rebased and return that head's verified one-commit
    identity key (see `GitHub.verify_rebase_carry_forward`); the review must
    then pass on that verified identity with no blocking evidence left.
    """
    if not (isinstance(identity_key, str)
            and ONE_IDENTITY_RE.fullmatch(identity_key) is not None
            and base_sha is not None and tree_sha is not None):
        return None
    items = [
        ("review", r) for r in reviews if authentic_gate2_item(r, authorized_reviewers)
    ] + [
        ("comment", c) for c in comments if authentic_gate2_item(c, authorized_reviewers)
    ]
    if not items:
        return None
    # The anchor must be the latest Gate 2 item of all, so a deletion can
    # never hide a newer, still-present item behind it.
    source, item = sorted(items, key=_gate2_item_sort_key)[-1]
    if source == "comment" and item["id"] <= deleted_through:
        return None
    try:
        payload, _, _, _ = parse_gate2_payload(item.get("body") or "")
    except ValueError:
        return None
    a_head, a_base, a_tree = payload["head_sha"], payload["base_sha"], payload["tree_sha"]
    # Only a full review carries forward; a delta review covers only the
    # identity it was posted for.
    if (payload["verdict"] != "clean" or payload["findings"]
            or payload.get("review_mode") == "delta"
            or a_head == head or a_base == base_sha
            or _carry_forward_blocked_by_history(
                comments, reviews, authorized_reviewers, a_head, a_tree,
                deleted_through)):
        return None
    # Findings or failures recorded on any other head may concern this
    # same patch (for example on an earlier rebase), so the verifier must
    # show that each such head's patch differs from the anchor's.
    other_heads = sorted(_gate2_failure_heads(comments, reviews,
                                              authorized_reviewers) - {a_head})
    try:
        anchor_ik = verifier(a_head, a_base, a_tree, head, base_sha, other_heads)
    except (RuntimeError, ValueError, OSError):
        return None
    if not (isinstance(anchor_ik, str)
            and ONE_IDENTITY_RE.fullmatch(anchor_ik) is not None):
        return None
    # The whole PR history, judged as of the anchor's verified identity,
    # must pass; this also re-checks a structured identity_key.
    anchor_res = review_result(
        a_head, comments, deleted_through, None, reviews=reviews,
        base_sha=a_base, tree_sha=a_tree,
        authorized_reviewers=authorized_reviewers, identity_key=anchor_ik,
    )
    if anchor_res.state != "success":
        return None
    return Result(
        "success",
        f"Gate 2 review of {a_head[:12]} carried forward "
        f"(rebase only, verified; {payload['reviewer_family']})",
    )


def review_result(head, comments, deleted_through=0, base_changed_at=None, *,
                  reviews=None, base_sha=None, tree_sha=None,
                  authorized_reviewers=None, identity_key=None,
                  historical_identities=None, historical_trees=None,
                  carry_forward_verifier=None):
    """Evaluate Gate 2 cross-family reviews and legacy Codex summaries."""
    codex_res = review_codex_result(
        head, comments, deleted_through=deleted_through,
        base_changed_at=base_changed_at,
        tree_sha=tree_sha,
        historical_identities=historical_identities,
        historical_trees=historical_trees,
    )
    gate2_res, gate2_payload = review_gate2_result(
        head, comments, reviews=reviews or (),
        deleted_through=deleted_through,
        base_changed_at=base_changed_at,
        base_sha=base_sha,
        tree_sha=tree_sha,
        authorized_reviewers=authorized_reviewers,
        identity_key=identity_key,
        historical_identities=historical_identities,
        historical_trees=historical_trees,
    )
    if (gate2_res is not None and gate2_res.state == "pending"
            and carry_forward_verifier is not None):
        carried = _carry_forward_result(
            head, comments, reviews or (), deleted_through, base_sha,
            tree_sha, authorized_reviewers, identity_key,
            carry_forward_verifier,
        )
        if carried is not None:
            return carried
    if gate2_res is None and codex_res is None:
        return Result("pending", "Waiting for a Gate 2 or Codex review")
    if gate2_res is None:
        return codex_res
    if codex_res is None:
        return gate2_res
    if gate2_res.state in ("failure", "success"):
        return gate2_res
    if codex_res.state == "failure":
        return codex_res
    if codex_res.state == "success":
        if (gate2_payload is not None
                and _matches_gate2_identity(
                    gate2_payload, head, base_sha, tree_sha, identity_key,
                    historical_identities=historical_identities,
                )):
            return gate2_res
        return codex_res
    return gate2_res


class GitHub:
    """The effect boundary: fixed-host API reads and commit-status writes."""

    def __init__(self, repository, token, authorized_reviewers=None):
        if (not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9-]*/[A-Za-z0-9_.-]+", repository)
                or repository.split("/")[-1] in {".", ".."}):
            raise ValueError("Expected an owner/repository name")
        self.repository = repository
        self.root = f"https://api.github.com/repos/{repository}/"
        self.token = token
        self.authorized_reviewers = (
            tuple(authorized_reviewers) if authorized_reviewers is not None else None
        )

    def request(self, path, data=None):
        return self.request_url(self.root + path, data)

    def request_url(self, url, data=None):
        request = Request(url,
                          data=None if data is None else json.dumps(data).encode(),
                          headers={"Authorization": f"Bearer {self.token}",
                                   "Accept": "application/vnd.github+json",
                                   "Content-Type": "application/json",
                                   "X-GitHub-Api-Version": "2022-11-28"})
        try:
            with urlopen(request, timeout=30) as response:
                return json.load(response)
        except HTTPError as error:
            # Do not log request headers or retry an ambiguous status write.
            # A manual recheck recomputes the result instead of replaying it.
            raise RuntimeError(
                f"GitHub {request.get_method()}: HTTP {error.code}") from None

    def graphql(self, query, variables):
        # GraphQL can return errors with HTTP 200. Both metadata readers must
        # reject that response rather than interpret missing data as no work.
        response = self.request_url("https://api.github.com/graphql", {
            "query": query, "variables": variables,
        })
        data = response.get("data")
        if (response.get("errors") or not isinstance(data, dict)
                or not isinstance(data.get("repository"), dict)):
            raise RuntimeError("GitHub could not read review context")
        return data["repository"]

    def pages(self, path):
        separator = "&" if "?" in path else "?"
        page = 1
        while True:
            batch = self.request(f"{path}{separator}per_page=100&page={page}")
            if not isinstance(batch, list):
                raise ValueError("Expected a paginated GitHub array")
            yield from batch
            if len(batch) < 100:
                return
            page += 1

    def pulls(self):
        return list(self.pages("pulls?state=open&sort=created&direction=asc"))

    def comments(self, number):
        return list(self.pages(f"issues/{number}/comments"))

    def reviews(self, number):
        return list(self.pages(f"pulls/{number}/reviews"))

    def _read_commit(self, sha):
        if not isinstance(sha, str) or not SHA1_RE.fullmatch(sha):
            raise ValueError(f"Invalid commit SHA: {sha!r}")
        commit = self.request(f"commits/{sha}")
        if not isinstance(commit, dict) or commit.get("sha") != sha:
            raise RuntimeError("GitHub returned unexpected commit metadata")
        commit_obj = commit.get("commit")
        if not isinstance(commit_obj, dict):
            raise RuntimeError("GitHub returned invalid commit metadata")
        tree_obj = commit_obj.get("tree")
        tree_sha = tree_obj.get("sha") if isinstance(tree_obj, dict) else None
        if not isinstance(tree_sha, str) or not SHA1_RE.fullmatch(tree_sha):
            raise RuntimeError("GitHub returned invalid commit tree SHA")
        return commit, commit_obj, tree_sha

    def commit_tree(self, sha):
        _, _, tree_sha = self._read_commit(sha)
        return tree_sha

    def commit_info(self, sha):
        commit, commit_obj, tree_sha = self._read_commit(sha)
        raw_parents = commit.get("parents")
        if not isinstance(raw_parents, list):
            raise RuntimeError("GitHub returned invalid commit parents")
        parents = []
        for parent in raw_parents:
            psha = parent.get("sha") if isinstance(parent, dict) else None
            if not isinstance(psha, str) or not SHA1_RE.fullmatch(psha):
                raise RuntimeError("GitHub returned invalid parent commit SHA")
            parents.append(psha)
        message = commit_obj.get("message")
        if not isinstance(message, str):
            raise RuntimeError("GitHub returned invalid commit message")
        return {
            "sha": sha,
            "tree_sha": tree_sha,
            "parents": parents,
            "message": message,
        }

    def request_text(self, path, accept):
        request = Request(self.root + path,
                          headers={"Authorization": f"Bearer {self.token}",
                                   "Accept": accept,
                                   "X-GitHub-Api-Version": "2022-11-28"})
        try:
            with urlopen(request, timeout=30) as response:
                return response.read().decode("utf-8")
        except HTTPError as error:
            raise RuntimeError(
                f"GitHub {request.get_method()}: HTTP {error.code}") from None

    def commit_files(self, sha):
        commit, _, _ = self._read_commit(sha)
        files = commit.get("files")
        if not isinstance(files, list):
            raise RuntimeError("GitHub returned invalid commit files")
        return files

    def commit_diff(self, sha):
        if not isinstance(sha, str) or not SHA1_RE.fullmatch(sha):
            raise ValueError(f"Invalid commit SHA: {sha!r}")
        return self.request_text(f"commits/{sha}", "application/vnd.github.diff")

    def compare(self, base, head):
        for sha in (base, head):
            if not isinstance(sha, str) or not SHA1_RE.fullmatch(sha):
                raise ValueError(f"Invalid commit SHA: {sha!r}")
        data = self.request(f"compare/{base}...{head}")
        if not isinstance(data, dict) or not isinstance(data.get("status"), str):
            raise RuntimeError("GitHub returned invalid comparison")
        files = data.get("files", [])
        if not isinstance(files, list):
            raise RuntimeError("GitHub returned invalid comparison files")
        return data["status"], files

    def verify_rebase_carry_forward(self, old_head, old_base, old_tree,
                                    new_head, new_base, other_heads=()):
        """Returns `old_head`'s one-commit identity key if `new_head` only
        rebases it onto a later base, else None.

        Both must be single commits on their (different) bases with the same
        message and the same file changes and modes, `old_head` must have
        the reviewed `old_tree`, and the base must have moved forward
        without touching the PR's files (the allowlisted manifest excepted)
        or the review rules. Each of `other_heads` (heads with findings or
        failures) must make different changes than `old_head`, so that no
        finding about this patch is skipped.
        """
        if old_base == new_base:
            return None
        commits = {}
        for sha in (old_head, new_head):
            commit, commit_obj, tree_sha = self._read_commit(sha)
            parents = commit.get("parents")
            files = commit.get("files")
            message = commit_obj.get("message")
            if (not isinstance(parents, list) or not isinstance(files, list)
                    or not isinstance(message, str)):
                return None
            commits[sha] = (
                [p.get("sha") if isinstance(p, dict) else None for p in parents],
                tree_sha, message, files,
            )
        old_parents, old_tree_actual, old_message, old_files = commits[old_head]
        new_parents, _, new_message, new_files = commits[new_head]
        if (old_parents != [old_base] or new_parents != [new_base]
                or old_tree_actual != old_tree or old_message != new_message):
            return None
        status, base_files = self.compare(old_base, new_base)
        relaxed = base_drift_allows_carry_forward(
            status, base_files, pr_paths(old_files) | pr_paths(new_files),
        )
        if relaxed is None or not rebase_only_patch_equivalent(
                old_files, new_files, relaxed):
            return None
        names = {entry["filename"] for entry in new_files}
        old_modes = diff_file_modes(self.commit_diff(old_head))
        new_modes = diff_file_modes(self.commit_diff(new_head))
        if (old_modes is None or new_modes is None or set(old_modes) != names
                or old_modes != new_modes):
            return None
        old_changes = _change_set(old_files)
        for sha in other_heads:
            try:
                other_files = self.commit_files(sha)
            except (RuntimeError, ValueError):
                return None
            other_changes = _change_set(other_files)
            if other_changes is None or other_changes == old_changes:
                return None
        parent_tree = self.commit_tree(old_base)
        msg_sha256 = hashlib.sha256(old_message.encode("utf-8")).hexdigest()
        return f"one:{parent_tree}:{old_tree}:{msg_sha256}"

    def commit_identity(self, head, base_sha):
        if not isinstance(base_sha, str) or not SHA1_RE.fullmatch(base_sha):
            raise ValueError(f"Invalid base commit SHA: {base_sha!r}")
        info = self.commit_info(head)
        tree_sha = info["tree_sha"]
        if len(info["parents"]) == 1 and info["parents"][0] == base_sha:
            parent_tree = self.commit_tree(base_sha)
            msg_sha256 = hashlib.sha256(
                info["message"].encode("utf-8")
            ).hexdigest()
            return tree_sha, f"one:{parent_tree}:{tree_sha}:{msg_sha256}"
        return tree_sha, f"multi:{base_sha}:{head}"

    def deleted_summaries(self):
        deleted = {}
        for status in self.pages(f"commits/{STATE_ANCHOR}/statuses"):
            match = re.fullmatch(r"Codex summary deletion/([1-9][0-9]*)/([1-9][0-9]*)",
                                 status["context"])
            if (match and status["state"] == "success"
                    and status.get("creator", {}).get("login") == PUBLISHER_LOGIN):
                number, comment = map(int, match.groups())
                deleted[number] = max(deleted.get(number, 0), comment)
        return deleted

    def record_deletion(self, event):
        """Record deletion events before they enter a coalescing job queue.

        A user may delete a bot comment, so authenticate the deleted comment's
        author, not the user who performed the deletion. Each event has a unique
        context: concurrent recorders cannot overwrite another deletion.
        """
        comment = event.get("comment") or {}
        issue = event.get("issue") or {}
        if (event.get("action") != "deleted" or not issue.get("pull_request")
                or not (authentic_summary(comment)
                        or authentic_gate2_item(comment, self.authorized_reviewers))):
            return
        number, comment_id = issue["number"], comment["id"]
        self.publish_status(STATE_ANCHOR, {
            "context": f"{DELETION_CONTEXT}{number}/{comment_id}",
            "state": "success", "description": "Deleted Codex summary; older results cannot approve",
            "target_url": f"https://github.com/{self.repository}/pull/{number}",
        })

    def queue_groups(self):
        """Read the main queue's generated heads and their required PR prefix.

        GitHub's MergeQueueEntry exposes the generated headCommit for an entry,
        its queue position, and its pullRequest. A group may incorporate earlier
        entries, so require the entire prefix through that position, including
        entries which do not yet have a generated commit. Never infer membership
        from a branch name or assume squash commits retain PR ancestry.
        """
        owner, name = self.repository.split("/")
        query = """query($owner: String!, $name: String!, $after: String) {
          repository(owner: $owner, name: $name) {
            mergeQueue(branch: "main") { entries(first: 100, after: $after) {
              nodes { position headCommit { oid }
                pullRequest { number headRefOid } }
              pageInfo { hasNextPage endCursor }
            } }
          }
        }"""
        entries, after = [], None
        while True:
            queue = self.graphql(query, {
                "owner": owner, "name": name, "after": after,
            })["mergeQueue"]
            if queue is None:
                return {}
            page = queue["entries"]
            entries.extend(page["nodes"])
            if not page["pageInfo"]["hasNextPage"]:
                break
            after = page["pageInfo"]["endCursor"]
        prefix, groups = {}, {}
        for entry in sorted(entries, key=lambda entry: entry["position"]):
            pull = entry["pullRequest"]
            prefix[pull["number"]] = pull["headRefOid"]
            if entry["headCommit"] is not None:
                head = entry["headCommit"]["oid"]
                groups.setdefault(head, {}).update(prefix)
        return groups

    def base_changes(self):
        """Read immutable base-change events, including changes before startup.

        A stable base in two consecutive API reads does not prove that an old
        review used that base. GitHub's PR timeline supplies the last retarget
        or base force-push even when no gate was deployed when it happened.
        """
        owner, name = self.repository.split("/")
        query = """query($owner: String!, $name: String!, $after: String) {
          repository(owner: $owner, name: $name) {
            pullRequests(states: OPEN, first: 100, after: $after) {
              nodes { number timelineItems(last: 1,
                itemTypes: [BASE_REF_CHANGED_EVENT, BASE_REF_FORCE_PUSHED_EVENT]) {
                nodes { ... on BaseRefChangedEvent { createdAt }
                        ... on BaseRefForcePushedEvent { createdAt } }
              } }
              pageInfo { hasNextPage endCursor }
            }
          }
        }"""
        changes, after = {}, None
        while True:
            page = self.graphql(query, {
                "owner": owner, "name": name, "after": after,
            })["pullRequests"]
            for pull in page["nodes"]:
                events = pull["timelineItems"]["nodes"]
                changes[pull["number"]] = events[-1]["createdAt"] if events else None
            if not page["pageInfo"]["hasNextPage"]:
                return changes
            after = page["pageInfo"]["endCursor"]

    def publish(self, head, result):
        # Use the SHA evaluated, never a branch name that could have advanced.
        # The Actions job's own check belongs to its default-branch checkout;
        # this explicit status is what branch protection requires on the PR.
        desired = {
            "context": CONTEXT, "state": result.state,
            "description": result.reason[:140],
            "target_url": f"https://github.com/{self.repository}/actions/workflows/codex-review.yml",
        }
        self.publish_status(head, desired)

    def publish_status(self, head, desired):
        # GitHub limits the number of statuses per commit and context. An
        # unrelated PR's event must not consume another entry for an unchanged
        # verdict. The API returns statuses newest first; stop at this context.
        current = next((status for status in self.pages(f"commits/{head}/statuses")
                        if status["context"].casefold() == desired["context"].casefold()), {})
        if (current.get("creator", {}).get("login") == PUBLISHER_LOGIN
                and all(current.get(key) == value
                        for key, value in desired.items())):
            return
        self.request(f"statuses/{head}", desired)


def reconcile(github, publish=False, requested_group=None):
    """Recompute every open PR, because serialized event runs can be coalesced.

    GitHub may replace a pending concurrency-group run with a newer one. Since
    every run reads all open PRs, the retained run also covers the discarded
    event. Deletion tombstones are recorded separately before coalescing, since
    the comments API alone cannot recover a deleted summary's existence.
    """
    pulls = github.pulls()
    try:
        context = read_context(github, pulls)
    except (RuntimeError, ValueError, OSError) as error:
        # A partial API outage must not preserve success merely because the
        # metadata failed before comment evaluation. Revoke known heads when
        # the status API remains available, then expose the operational error.
        blocked = {pull["head"]["sha"]: Result("pending", "Review context unavailable")
                   for pull in pulls}
        if requested_group:
            blocked[requested_group] = Result("pending", "Review context unavailable")
        publish_results(github, blocked, publish)
        raise RuntimeError(str(error)) from None
    snapshots = {}
    identities = {}
    tree_cache = {}
    missing_historical = set()
    missing_codex_commits = set()
    results = {}
    read_errors = []
    authorized = getattr(github, "authorized_reviewers", None)
    for pull in pulls:
        number = pull["number"]
        head = pull["head"]["sha"]
        base_sha = pull["base"]["sha"]
        try:
            pr_comments = github.comments(number)
            pr_reviews = github.reviews(number)
            deleted_through = context.deleted.get(number, 0)
            active_gate2_items = []
            for source, entries in (("comment", pr_comments), ("review", pr_reviews)):
                for item in entries:
                    if not authentic_gate2_item(item, authorized):
                        continue
                    parsed, has_findings = _parse_gate2_payload_for_reconcile(
                        item.get("body") or ""
                    )
                    if (source == "comment"
                            and item["id"] <= deleted_through
                            and not has_findings):
                        continue
                    active_gate2_items.append((source, item, parsed, has_findings))
            active_codex_finding_shas = []
            for comment in pr_comments:
                if not authentic_summary(comment):
                    continue
                try:
                    codex_review = _parse_codex_summary(comment.get("body") or "")
                except ValueError:
                    continue
                c_sha = codex_review.get("commit_sha")
                if (_codex_summary_has_completed_findings(codex_review)
                        and isinstance(c_sha, str)
                        and SHA1_RE.fullmatch(c_sha) is not None
                        and c_sha != head):
                    active_codex_finding_shas.append(c_sha)

            tree_sha = None
            identity_key = None
            historical_identities = {}
            historical_trees = {}
            if active_gate2_items or active_codex_finding_shas:
                cache_key = (head, base_sha)
                if cache_key not in identities:
                    identities[cache_key] = github.commit_identity(head, base_sha)
                tree_sha, identity_key = identities[cache_key]
                tree_cache[head] = tree_sha
                is_one_identity = (
                    isinstance(identity_key, str)
                    and ONE_IDENTITY_RE.fullmatch(identity_key) is not None
                )
                for source, item, item_payload, has_findings in active_gate2_items:
                    if item_payload is None:
                        continue
                    p_head = item_payload["head_sha"]
                    p_base = item_payload["base_sha"]
                    if (p_head, p_base) == (head, base_sha):
                        continue
                    same_tree_finding = (
                        has_findings and item_payload["tree_sha"] == tree_sha
                    )
                    # Verify every same-tree non-finding item whose
                    # identity_key does not contradict ours: clean ones may
                    # transfer, and failing ones must keep blocking.
                    item_ik = item_payload.get("identity_key")
                    matching_one_candidate = (
                        not has_findings
                        and is_one_identity
                        and item_payload["tree_sha"] == tree_sha
                        and not (_is_structured_identity_key(item_ik)
                                 and item_ik != identity_key)
                    )
                    if not (same_tree_finding or matching_one_candidate):
                        continue
                    if same_tree_finding:
                        if p_head not in tree_cache:
                            tree_cache[p_head] = github.commit_tree(p_head)
                        historical_trees[p_head] = tree_cache[p_head]
                    elif matching_one_candidate:
                        hist_key = (p_head, p_base)
                        if (hist_key not in identities
                                and hist_key not in missing_historical):
                            try:
                                identities[hist_key] = github.commit_identity(
                                    p_head, p_base
                                )
                            except RuntimeError as err:
                                err_str = str(err)
                                if ("HTTP 404" in err_str
                                        or "HTTP 422" in err_str):
                                    missing_historical.add(hist_key)
                                else:
                                    raise
                        if hist_key in missing_historical:
                            # An unverifiable commit only denies clean reuse;
                            # a failure recorded on it must fail closed.
                            if _is_blocking_non_finding_failure(
                                source, item, p_head, p_base,
                                item_payload["tree_sha"],
                            ):
                                raise RuntimeError(
                                    "Cannot verify historical commit for a "
                                    "blocking Gate 2 review"
                                )
                            continue
                        historical_identities[hist_key] = identities[hist_key]

                # A delta review's anchor tree must be GitHub-verified (see
                # `_delta_review_problem`); an unresolvable anchor commit only
                # keeps the delta review pending.
                for _, _, item_payload, _ in active_gate2_items:
                    if (item_payload is None
                            or item_payload.get("review_mode") != "delta"
                            or "delta_from" not in item_payload):
                        continue
                    d_sha = item_payload["delta_from"]
                    if d_sha not in tree_cache:
                        try:
                            tree_cache[d_sha] = github.commit_tree(d_sha)
                        except RuntimeError as err:
                            err_str = str(err)
                            if "HTTP 404" in err_str or "HTTP 422" in err_str:
                                continue
                            raise
                    historical_trees[d_sha] = tree_cache[d_sha]
                for c_sha in dict.fromkeys(active_codex_finding_shas):
                    if c_sha in missing_codex_commits:
                        continue
                    if c_sha not in tree_cache:
                        try:
                            tree_cache[c_sha] = github.commit_tree(c_sha)
                        except RuntimeError as err:
                            err_str = str(err)
                            # A legacy Codex summary records no tree, so an
                            # unresolvable commit cannot be shown to share
                            # the current tree; like any other-tree finding,
                            # it does not block.
                            if ("HTTP 404" in err_str
                                    or "HTTP 422" in err_str):
                                missing_codex_commits.add(c_sha)
                                continue
                            raise
                    historical_trees[c_sha] = tree_cache[c_sha]
            verify = getattr(github, "verify_rebase_carry_forward", None)
            results[number] = review_result(
                head, pr_comments,
                deleted_through, context.bases[number],
                reviews=pr_reviews,
                base_sha=base_sha,
                tree_sha=tree_sha,
                authorized_reviewers=authorized,
                identity_key=identity_key,
                historical_identities=historical_identities,
                historical_trees=historical_trees,
                carry_forward_verifier=verify,
            )
            snapshots[number] = review_snapshot(pr_comments, pr_reviews, authorized)
        except (RuntimeError, ValueError, OSError) as error:
            # A failed read replaces old success with a blocking verdict where
            # the status API remains available. Other PRs are still evaluated.
            results[number] = Result("failure", "Cannot read Gate 2 reviews or summary")
            read_errors.append(f"PR #{number}: {error}")
    # A push, retarget, newly opened PR, or closure can change grouping while
    # comments are read. Leave statuses pending and let the queued event (or a
    # manual recheck) read a new snapshot rather than publish a mixed snapshot.
    try:
        if context != read_context(github):
            raise RuntimeError("Review context changed during evaluation")
        for number, original in snapshots.items():
            # PR metadata does not change when a review or summary is edited.
            # Include that evidence in the final read, rather than revalidating
            # only the commit graph and accepting a superseded verdict.
            if original != review_snapshot(
                github.comments(number), github.reviews(number), authorized
            ):
                results[number] = Result("pending", "Gate 2 review or summary changed; recheck required")
    except (RuntimeError, ValueError, OSError) as error:
        results = {pull["number"]: Result("pending", "PR snapshot changed or is unavailable")
                   for pull in pulls}
        read_errors.append(str(error))
    pr_verdicts = combine_results(pulls, results)
    combined = dict(pr_verdicts)
    by_number = {pull["number"]: pull for pull in pulls}
    for head, members in context.queues.items():
        queue_results = []
        for number, expected_head in members.items():
            pull = by_number.get(number)
            if pull is None or pull["head"]["sha"] != expected_head:
                queue_results.append(Result("pending", "Merge queue PR head changed"))
            else:
                queue_results.append(pr_verdicts[expected_head])
        # Use shared-head verdicts so queueing one PR cannot bypass a blocked
        # duplicate. An empty or unknown queue membership never passes.
        combined[head] = require_clean(
            queue_results, "Clean Gate 2 reviews for the merge queue group")
    if requested_group and requested_group not in context.queues:
        combined[requested_group] = Result("pending", "Merge queue membership is not available; recheck")
    publish_results(github, combined, publish)
    if read_errors:
        raise RuntimeError("; ".join(read_errors))
    return combined


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", default=os.environ.get("GITHUB_REPOSITORY"))
    parser.add_argument(
        "--reviewer-login",
        action="append",
        dest="reviewer_logins",
        default=None,
        help="Authorized Gate 2 reviewer GitHub login (repeatable; defaults to OWNER/MEMBER/COLLABORATOR).",
    )
    effects = parser.add_mutually_exclusive_group()
    effects.add_argument("--publish", action="store_true")
    effects.add_argument("--record-deletion", action="store_true")
    args = parser.parse_args()
    token = os.environ.get("GH_TOKEN")
    if not args.repository or not token:
        parser.error("Supply --repository and GH_TOKEN")
    github = GitHub(args.repository, token, authorized_reviewers=args.reviewer_logins)
    event_path = os.environ.get("GITHUB_EVENT_PATH")
    with open(event_path, encoding="utf-8") if event_path else io.StringIO("{}") as source:
        event = json.load(source)
    if args.record_deletion:
        github.record_deletion(event)
    else:
        group = (event.get("merge_group") or {}).get("head_sha")
        reconcile(github, args.publish, group)


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, ValueError, OSError) as error:
        sys.exit(str(error))
