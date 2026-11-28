# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Constants shared by the Gate 2 and legacy Codex evaluators."""

import re


# Pin the account ID as well as its display name. A copied marker or a similarly
# named account must not acquire authority to approve a revision.
BOT_ID = 199175422
BOT_LOGIN = "chatgpt-codex-connector[bot]"
SUMMARY = "<!-- codex-pull-request-review-summary"
STATE = "<!-- codex-review-state:"
GATE2_MARKER = "<!-- anneal-gate2-review:"
GATE2_AUTHORIZED_ASSOCIATIONS = frozenset({"OWNER", "MEMBER", "COLLABORATOR"})
SHA1_RE = re.compile(r"[0-9a-f]{40}")
SHA256_RE = re.compile(r"[0-9a-f]{64}")
ONE_IDENTITY_RE = re.compile(r"^one:([0-9a-f]{40}):([0-9a-f]{40}):([0-9a-f]{64})$")
MULTI_IDENTITY_RE = re.compile(r"^multi:([0-9a-f]{40}):([0-9a-f]{40})$")
FAMILY_RE = re.compile(r"[a-z0-9][a-z0-9._-]{0,63}")
DISALLOWED_FAMILIES = frozenset({
    "unknown", "none", "null", "n/a", "na", "unspecified", "self", "same", "auto",
})
CANONICAL_FAMILY_PREFIXES = (
    ("claude", ("claude", "anthropic")),
    ("gemini", ("gemini", "google-gemini")),
    ("openai", ("openai", "gpt", "codex", "chatgpt", "o1", "o3", "o4")),
)
GATE2_VERDICTS = frozenset({"clean", "findings", "incomplete"})
GATE2_SEVERITIES = frozenset({"P0", "P1", "P2", "P3"})
GATE2_REQUIRED_KEYS = frozenset({
    "base_sha", "head_sha", "tree_sha",
    "reviewer_family", "author_family",
    "verdict", "findings",
})
GATE2_OPTIONAL_KEYS = frozenset({
    "parent_tree", "commit_msg_sha256", "reviewed_at",
    "round", "risk_tier", "merge_base", "identity_key",
    "panel_seats", "prior_findings_status", "coverage",
    "advisories", "review_mode", "delta_from",
})
GATE2_FINDING_KEYS = frozenset({
    "severity", "summary", "path", "line", "id",
    "fingerprint", "surface", "consensus_count", "raised_by", "repro_status",
})
GATE2_PANEL_SEAT_KEYS = frozenset({
    "seat", "family", "model_label", "role",
    "status", "verdict", "findings_count", "latency_sec",
})
GATE2_REVIEW_MODES = frozenset({"full", "delta"})
# A delta review reads only the fix since the preceding full review, so it is
# limited to non-TCB risk tiers and must seat both of these families.
GATE2_DELTA_RISK_TIERS = frozenset({"tier0_docs", "tier1_code"})
GATE2_DELTA_FAMILIES = frozenset({"claude", "gemini"})
GATE2_PRIOR_FINDING_STATUSES = frozenset({"closed", "still_open", "unclear"})
