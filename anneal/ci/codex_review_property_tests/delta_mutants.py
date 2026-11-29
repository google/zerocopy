# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Single-guard mutation guards for conditional delta Gate 2 verification."""

from __future__ import annotations

import base64
import copy
import hashlib
import io
import tempfile
import types

from .support import (
    _compile_mutant,
    BASE,
    codex_review,
    FakeGitHub,
    gate2_review,
    HEAD,
    OTHER_BASE,
    OTHER_HEAD,
    OTHER_TREE,
    patch,
    Path,
    pull,
    sys,
    TREE,
)


# Single-guard (and coupled-clause) mutants covering fail-closed security
# guards in delta eligibility, `GitHub.verify_delta_base_advance`,
# `_blob_delta_lines`, `_blob_has_delta_sensitive_token`,
# `_load_ci_policy_rules`, and `reconcile` wiring.
DELTA_MUTANTS: dict[str, tuple[str, str]] = {
    "always_verify_same_base_tier01": (
        "    if base_advanced or delta_base_verifier is not None:",
        "    if base_advanced:",
    ),
    "verifier_exc_fail_open": (
        "        except (RuntimeError, ValueError, OSError):\n"
        "            verified = False",
        "        except (RuntimeError, ValueError, OSError):\n"
        "            verified = True",
    ),
    "reconcile_delta_verifier_unwired": (
        "                delta_base_verifier=verify_delta,\n",
        "",
    ),
    "delta_tier2_payload_allow": (
        'GATE2_DELTA_TIER_RANK = {\n'
        '    "tier0_docs": 0,\n'
        '    "tier1_code": 1,\n'
        '}\n',
        'GATE2_DELTA_TIER_RANK = {\n'
        '    "tier0_docs": 0,\n'
        '    "tier1_code": 1,\n'
        '    "tier2b_cli_policy": 2,\n'
        '}\n',
    ),
    "verify_tier_escalation_off": (
        "                or GATE2_DELTA_TIER_RANK[d_tier] > GATE2_DELTA_TIER_RANK[a_tier]\n",
        "\n",
    ),
    "anchor_mb_eq_base_off": (
        "        if (a_mb != a_base or a_actual_mb != a_base "
        "or d_actual_mb != d_mb",
        "        if (a_actual_mb != a_base or d_actual_mb != d_mb",
    ),
    "actual_a_mb_off": (
        "        if (a_mb != a_base or a_actual_mb != a_base "
        "or d_actual_mb != d_mb",
        "        if (a_mb != a_base or d_actual_mb != d_mb",
    ),
    "actual_d_mb_off": (
        "        if (a_mb != a_base or a_actual_mb != a_base "
        "or d_actual_mb != d_mb",
        "        if (a_mb != a_base or a_actual_mb != a_base",
    ),
    "anchor_status_ahead_off": (
        '                or a_status != "ahead"\n',
        "\n",
    ),
    "delta_status_check_off": (
        '                or d_status not in ("ahead", "diverged")\n',
        "\n",
    ),
    "same_base_d_mb_off": (
        "                or (d_base == a_base and d_mb != a_base)\n",
        "\n",
    ),
    "prior_files_300_cap_off": (
        "                or not prior_files "
        "or len(prior_files) >= MAX_API_FILES\n",
        "                or not prior_files\n",
    ),
    "new_files_300_cap_off": (
        "                or not new_files "
        "or len(new_files) >= MAX_API_FILES):",
        "                or not new_files):",
    ),
    "both_compare_300_caps_off": (
        "                or not prior_files "
        "or len(prior_files) >= MAX_API_FILES\n"
        "                or not new_files "
        "or len(new_files) >= MAX_API_FILES):",
        "                or not prior_files\n"
        "                or not new_files):",
    ),
    "new_paths_subset_off": (
        "        if not new_paths <= prior_paths:\n            return False",
        "        if False:\n            return False",
    ),
    "anchor_path_tier_off": (
        "        if (any(GATE2_DELTA_TIER_RANK.get(_min_path_risk_tier(p), 2)\n"
        "                > anchor_rank for p in prior_paths)\n"
        "                or any(GATE2_DELTA_TIER_RANK.get(_min_path_risk_tier(p), 2)\n"
        "                       > delta_rank for p in new_paths)):",
        "        if (any(GATE2_DELTA_TIER_RANK.get(_min_path_risk_tier(p), 2)\n"
        "                       > delta_rank for p in new_paths)):",
    ),
    "delta_path_tier_off": (
        "        if (any(GATE2_DELTA_TIER_RANK.get(_min_path_risk_tier(p), 2)\n"
        "                > anchor_rank for p in prior_paths)\n"
        "                or any(GATE2_DELTA_TIER_RANK.get(_min_path_risk_tier(p), 2)\n"
        "                       > delta_rank for p in new_paths)):",
        "        if (any(GATE2_DELTA_TIER_RANK.get(_min_path_risk_tier(p), 2)\n"
        "                > anchor_rank for p in prior_paths)):",
    ),
    "ci_policy_rules_none_verify_off": (
        "        if (_get_ci_policy_rules() is None\n"
        "                or a_tier not in GATE2_DELTA_TIER_RANK",
        "        if (a_tier not in GATE2_DELTA_TIER_RANK",
    ),
    "ci_policy_rules_none_tier_off": (
        "    rules = _get_ci_policy_rules()\n"
        "    if rules is None:\n"
        '        return "tier2"\n',
        "    rules = _get_ci_policy_rules()\n"
        "    if rules is None:\n"
        '        return "tier0_docs"\n',
    ),
    "ci_policy_protected_patterns_off": (
        "            or any(_match_path_pattern(path, pat)\n"
        "                   for pat in rules.protected_patterns)):\n",
        "            ):\n",
    ),
    "ci_policy_caller_wfs_off": (
        "    protected_raw = list(caller_wfs) + list(extra_exec)\n",
        "    protected_raw = list(extra_exec)\n",
    ),
    "ci_policy_extra_exec_off": (
        "    protected_raw = list(caller_wfs) + list(extra_exec)\n",
        "    protected_raw = list(caller_wfs)\n",
    ),
    "ci_policy_unknown_ctx_kind_off": (
        '            if not isinstance(entry, dict) or entry.get("kind") != "glob":\n'
        "                return None\n",
        '            if not isinstance(entry, dict):\n'
        "                return None\n"
        '            if entry.get("kind") != "glob":\n'
        "                continue\n",
    ),
    "ci_policy_codeowners_empty_off": (
        "    if codeowner_count == 0:\n"
        "        return None\n",
        "\n",
    ),
    "ci_policy_cargo_locked_sibling_lock_off": (
        '            lock = ws[:-len("Cargo.toml")] + "Cargo.lock"\n'
        "            protected_raw.extend((ws, lock))\n",
        "            protected_raw.append(ws)\n",
    ),
    "ci_policy_tree_check_off": (
        "        if not _policy_configs_match_trees(a_entries, d_entries):\n"
        "            return False\n",
        "\n",
    ),
    "ci_policy_tree_rules_none_off": (
        "def _policy_configs_match_trees(a_entries, d_entries):\n"
        '    """Whether both Git trees match `_REPO_ROOT`\'s loaded CI policy configs."""\n'
        "    rules = _get_ci_policy_rules()\n"
        "    if rules is None:\n"
        "        return False\n",
        "def _policy_configs_match_trees(a_entries, d_entries):\n"
        '    """Whether both Git trees match `_REPO_ROOT`\'s loaded CI policy configs."""\n'
        "    rules = _get_ci_policy_rules()\n"
        "    if rules is None:\n"
        "        return True\n",
    ),
    "ci_policy_tree_a_mismatch_off": (
        '        a_entries.get(path) == ("100644", "blob", sha)\n'
        '        and d_entries.get(path) == ("100644", "blob", sha)\n',
        '        d_entries.get(path) == ("100644", "blob", sha)\n',
    ),
    "ci_policy_tree_d_mismatch_off": (
        '        a_entries.get(path) == ("100644", "blob", sha)\n'
        '        and d_entries.get(path) == ("100644", "blob", sha)\n',
        '        a_entries.get(path) == ("100644", "blob", sha)\n',
    ),
    "dot_path_guard_off": (
        "    if (_is_delta_dot_path(path)\n"
        "            or path in DELTA_PROTECTED_PATHS\n",
        "    if (path in DELTA_PROTECTED_PATHS\n",
    ),
    "protected_prefixes_off": (
        "            or path.startswith(DELTA_PROTECTED_PREFIXES)\n",
        "\n",
    ),
    "protected_suffixes_off": (
        "            or name.endswith(DELTA_PROTECTED_SUFFIXES)\n",
        "\n",
    ),
    "base_drift_relaxed_off": (
        "    if relaxed != frozenset():\n        return False\n",
        "    if relaxed is None:\n        return False\n",
    ),
    "base_drift_config_off": (
        "                cand in CI_POLICY_CONFIG_PATHS\n"
        "                or _is_delta_dot_path(cand)\n"
        '                or cand.rsplit("/", 1)[-1] in DELTA_CONFIG_BASENAMES',
        "                False",
    ),
    "dup_prior_files_off": (
        "        if (len(prior_by_name) != len(prior_files)\n"
        "                or len(new_by_name) != len(new_files)\n"
        "                or not set(new_by_name) <= set(prior_by_name)):",
        "        if (len(new_by_name) != len(new_files)\n"
        "                or not set(new_by_name) <= set(prior_by_name)):",
    ),
    "dup_new_files_off": (
        "        if (len(prior_by_name) != len(prior_files)\n"
        "                or len(new_by_name) != len(new_files)\n"
        "                or not set(new_by_name) <= set(prior_by_name)):",
        "        if (len(prior_by_name) != len(prior_files)\n"
        "                or not set(new_by_name) <= set(prior_by_name)):",
    ),
    "new_by_name_subset_off": (
        "        if (len(prior_by_name) != len(prior_files)\n"
        "                or len(new_by_name) != len(new_files)\n"
        "                or not set(new_by_name) <= set(prior_by_name)):",
        "        if (len(prior_by_name) != len(prior_files)\n"
        "                or len(new_by_name) != len(new_files)):",
    ),
    "non_100644_exec_mode_off": (
        '                if ent is not None and (ent[0] != "100644" or ent[1] != "blob"):\n',
        '                if ent is not None and (ent[0] not in ("100644", "100755") or ent[1] != "blob"):\n',
    ),
    "non_regular_mode_off": (
        '                if ent is not None and (ent[0] != "100644" or ent[1] != "blob"):\n',
        "                if False:\n",
    ),
    "removed_tree_presence_off": (
        '            if old_status == "removed":\n'
        "                if a_ent is not None:\n"
        "                    return False\n"
        "            elif (a_ent is None or not isinstance(old_sha, str)\n"
        "                  or not SHA1_RE.fullmatch(old_sha) or a_ent[2] != old_sha):\n"
        "                return False\n"
        "            if old_prev is not None and a_entries.get(old_prev) is not None:\n"
        "                return False\n"
        "            if new_entry is not None:\n"
        '                new_status = new_entry.get("status")\n'
        '                new_prev = new_entry.get("previous_filename")\n'
        '                new_sha = new_entry.get("sha")\n'
        '                if new_status == "removed":\n'
        "                    if d_ent is not None:\n"
        "                        return False",
        '            if old_status == "removed":\n'
        "                pass\n"
        "            elif (a_ent is None or not isinstance(old_sha, str)\n"
        "                  or not SHA1_RE.fullmatch(old_sha) or a_ent[2] != old_sha):\n"
        "                return False\n"
        "            if old_prev is not None and a_entries.get(old_prev) is not None:\n"
        "                return False\n"
        "            if new_entry is not None:\n"
        '                new_status = new_entry.get("status")\n'
        '                new_prev = new_entry.get("previous_filename")\n'
        '                new_sha = new_entry.get("sha")\n'
        '                if new_status == "removed":\n'
        "                    pass",
    ),
    "old_sha_mismatch_off": (
        "                  or not SHA1_RE.fullmatch(old_sha) "
        "or a_ent[2] != old_sha):",
        "                  or not SHA1_RE.fullmatch(old_sha)):",
    ),
    "old_prev_tree_off": (
        "            if old_prev is not None "
        "and a_entries.get(old_prev) is not None:\n"
        "                return False",
        "            if False:\n                return False",
    ),
    "new_sha_mismatch_off": (
        "                      or not SHA1_RE.fullmatch(new_sha) "
        "or d_ent[2] != new_sha):",
        "                      or not SHA1_RE.fullmatch(new_sha)):",
    ),
    "new_prev_tree_off": (
        "                if new_prev is not None "
        "and d_entries.get(new_prev) is not None:\n"
        "                    return False",
        "                if False:\n                    return False",
    ),
    "status_eq_off": (
        "                if (old_status != new_status or old_prev != new_prev\n"
        "                        or (a_ent is None) != (d_ent is None)):",
        "                if (old_prev != new_prev\n"
        "                        or (a_ent is None) != (d_ent is None)):",
    ),
    "prev_eq_off": (
        "                if (old_status != new_status or old_prev != new_prev\n"
        "                        or (a_ent is None) != (d_ent is None)):",
        "                if (old_status != new_status\n"
        "                        or (a_ent is None) != (d_ent is None)):",
    ),
    "status_prev_presence_eq_off": (
        "                if (old_status != new_status or old_prev != new_prev\n"
        "                        or (a_ent is None) != (d_ent is None)):",
        "                if False:",
    ),
    "max_fix_files_off": (
        "            if len(fix_files) > DELTA_MAX_FIX_FILES:\n                return False",
        "            if False:\n                return False",
    ),
    "max_fix_lines_off": (
        "        if altered_lines > DELTA_MAX_FIX_LINES or pr_changed_lines <= 0:\n",
        "        if pr_changed_lines <= 0:\n",
    ),
    "fraction_cap_off": (
        "        return (altered_lines / pr_changed_lines) "
        "<= DELTA_MAX_FIX_FRACTION",
        "        return True",
    ),
    "generated_path_excl_off": (
        '            if _is_delta_generated_path(entry["filename"]):\n'
        "                continue",
        "            if False:\n                continue",
    ),
    "blob_size_cap_off": (
        "        if len(raw) > DELTA_MAX_BLOB_BYTES:\n"
        '            raise ValueError("Blob exceeds delta verification limit")',
        "        if False:\n"
        '            raise ValueError("Blob exceeds delta verification limit")',
    ),
    "blob_lines_cap_off": (
        "    if (len(old_lines) > DELTA_MAX_BLOB_LINES\n"
        "            or len(new_lines) > DELTA_MAX_BLOB_LINES):\n"
        "        return None",
        "    if False:\n        return None",
    ),
    "matcher_work_cap_off": (
        "    if (abs(len(old_mid) - len(new_mid)) > DELTA_MAX_FIX_LINES\n"
        "            or len(old_mid) * len(new_mid) > DELTA_MAX_MATCHER_WORK):\n"
        "        return None",
        "    if abs(len(old_mid) - len(new_mid)) > DELTA_MAX_FIX_LINES:\n"
        "        return None",
    ),
    "whole_blob_old_token_off": (
        "    if (_blob_has_delta_sensitive_token(old_text, path=path)\n"
        "            or _blob_has_delta_sensitive_token(new_text, path=path)):\n",
        "    if _blob_has_delta_sensitive_token(new_text, path=path):\n",
    ),
    "whole_blob_new_token_off": (
        "    if (_blob_has_delta_sensitive_token(old_text, path=path)\n"
        "            or _blob_has_delta_sensitive_token(new_text, path=path)):\n",
        "    if _blob_has_delta_sensitive_token(old_text, path=path):\n",
    ),
    "whole_blob_directive_re_off": (
        "    if DELTA_DIRECTIVE_RE.search(text) is not None:\n"
        "        return True\n",
        "    if False:\n"
        "        return True\n",
    ),
    "whole_blob_waiver_ident_off": (
        '    if ("::" in text\n'
        "            and _DELTA_ANNEAL_IDENT_RE.search(text) is not None\n"
        "            and _DELTA_TRUSTED_IDENT_RE.search(text) is not None):\n"
        "        return True\n",
        "    if False:\n"
        "        return True\n",
    ),
    "whole_blob_lean_extern_off": (
        '    if (path.endswith(".lean")\n'
        "            and _DELTA_LEAN_EXTERN_RE.search(text) is not None):\n"
        "        return True\n",
        "    if False:\n"
        "        return True\n",
    ),
    "delta_base_changed_cross_base_off": (
        "    if base_changed_at is not None:\n"
        "        try:\n"
        "            changed = timestamp(base_changed_at)\n"
        "            anchor_ts = _gate2_item_timestamp(source, item)\n"
        "        except ValueError:\n"
        '            return "Cannot establish Gate 2 freshness after base change"\n'
        "        if anchor_ts <= changed:\n"
        '            return "Delta Gate 2 review spans a base change"',
        '    if delta_payload["base_sha"] == base_sha and base_changed_at is not None:\n'
        "        if _gate2_item_timestamp(source, item) <= timestamp(base_changed_at):\n"
        '            return "Delta Gate 2 review spans a base change"',
    ),
    "delta_base_changed_malformed_off": (
        "        try:\n"
        "            changed = timestamp(base_changed_at)\n"
        "            anchor_ts = _gate2_item_timestamp(source, item)\n"
        "        except ValueError:\n"
        '            return "Cannot establish Gate 2 freshness after base change"\n'
        "        if anchor_ts <= changed:\n"
        '            return "Delta Gate 2 review spans a base change"',
        "        try:\n"
        "            changed = timestamp(base_changed_at)\n"
        "            anchor_ts = _gate2_item_timestamp(source, item)\n"
        "        except ValueError:\n"
        "            changed = None\n"
        "        if changed is not None and anchor_ts <= changed:\n"
        '            return "Delta Gate 2 review spans a base change"',
    ),
    "gate2_malformed_base_changed_cross_base_off": (
        "    if base_changed_at is not None:\n"
        "        try:\n"
        "            changed = timestamp(base_changed_at)\n"
        "        except ValueError:\n"
        '            return Result("failure", "Cannot establish Gate 2 freshness after base change"), payload\n'
        '        if payload["base_sha"] == base_sha and entry_ts <= changed:',
        '    if payload["base_sha"] == base_sha and base_changed_at is not None:\n'
        "        try:\n"
        "            changed = timestamp(base_changed_at)\n"
        "        except ValueError:\n"
        '            return Result("failure", "Cannot establish Gate 2 freshness after base change"), payload\n'
        "        if entry_ts <= changed:",
    ),
}


def _blob_sha(text: str) -> str:
    raw = text.encode("utf-8")
    return hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()


def _make_file(
    name: str,
    content: str,
    *,
    base_content: str = "",
    status: str = "modified",
    mode: str = "100644",
    elem_type: str = "blob",
    previous_filename: str | None = None,
    sha_override: str | None = None,
    additions: int | None = None,
):
    sha = sha_override or ("0" * 40 if status == "removed" else _blob_sha(content))
    old_lns = base_content.splitlines() if status != "added" else []
    new_lns = content.splitlines() if status != "removed" else []
    body = [f"-{ln}" for ln in old_lns] + [f"+{ln}" for ln in new_lns]
    patch_text = f"@@ -1,{len(old_lns)} +1,{len(new_lns)} @@\n" + "\n".join(body)
    entry = {
        "filename": name,
        "status": status,
        "sha": sha,
        "additions": len(new_lns) if additions is None else additions,
        "deletions": len(old_lns),
        "patch": patch_text,
    }
    if previous_filename is not None:
        entry["previous_filename"] = previous_filename
    tree_item = (
        None
        if status == "removed"
        else {"path": name, "mode": mode, "type": elem_type, "sha": sha}
    )
    blob_obj = (
        None
        if status == "removed"
        else {
            "sha": sha,
            "encoding": "base64",
            "content": base64.b64encode(content.encode("utf-8")).decode("ascii"),
        }
    )
    return entry, tree_item, blob_obj


def _policy_tree_items(mod: types.ModuleType, skip_paths: set[str]) -> list[dict]:
    rules = mod._get_ci_policy_rules()
    if rules is None:
        return []
    return [
        {"path": p, "mode": "100644", "type": "blob", "sha": sha}
        for p, sha in rules.config_blob_shas
        if p not in skip_paths
    ]


def _make_gh(
    mod: types.ModuleType,
    comparisons: dict,
    prior_specs: list,
    new_specs: list,
    *,
    extra_blobs: dict | None = None,
    extra_a_tree: tuple = (),
    extra_d_tree: tuple = (),
    omit_a_policy: tuple = (),
    omit_d_policy: tuple = (),
    calls: list | None = None,
):
    blobs = {}
    for spec in (*prior_specs, *new_specs):
        if spec[2] is not None:
            blobs[spec[2]["sha"]] = spec[2]
    if extra_blobs:
        blobs.update(extra_blobs)
    a_items = [s[1] for s in prior_specs if s[1] is not None] + list(extra_a_tree)
    a_skip = (
        {s[0]["filename"] for s in prior_specs}
        | {item["path"] for item in a_items}
        | set(omit_a_policy)
    )
    a_items.extend(_policy_tree_items(mod, a_skip))
    d_items = [s[1] for s in new_specs if s[1] is not None] + list(extra_d_tree)
    d_skip = (
        {s[0]["filename"] for s in new_specs}
        | {item["path"] for item in d_items}
        | set(omit_d_policy)
    )
    d_items.extend(_policy_tree_items(mod, d_skip))
    trees = {
        f"git/trees/{OTHER_TREE}?recursive=1": {
            "sha": OTHER_TREE,
            "truncated": False,
            "tree": a_items,
        },
        f"git/trees/{TREE}?recursive=1": {
            "sha": TREE,
            "truncated": False,
            "tree": d_items,
        },
    }
    gh = mod.GitHub("google/zerocopy", "token")

    def request(path, data=None):
        if calls is not None:
            calls.append(path)
        if path.startswith("compare/"):
            return copy.deepcopy(comparisons[path])
        if path.startswith("git/trees/"):
            return copy.deepcopy(trees[path])
        return copy.deepcopy(blobs[path[len("git/blobs/"):]])

    gh.request = request
    return gh


class DeltaMutationPropertyCases:
    """Single-guard mutation suite for conditional delta verification."""

    SEATS = [
        {"seat": "seat1", "family": "claude", "status": "completed",
         "verdict": "clean"},
        {"seat": "seat2", "family": "gemini", "status": "completed",
         "verdict": "clean"},
    ]

    def _delta_pair(
        self,
        tier: str = "tier1_code",
        *,
        a_tier: str | None = None,
        a_base: str = BASE,
        d_base: str = BASE,
        a_mb: str | None = None,
        d_mb: str | None = None,
    ):
        anchor = {
            "base_sha": a_base,
            "merge_base": a_mb or a_base,
            "head_sha": OTHER_HEAD,
            "tree_sha": OTHER_TREE,
            "reviewer_family": "multi",
            "author_family": "agent",
            "panel_seats": self.SEATS,
            "risk_tier": a_tier or tier,
            "round": 1,
            "verdict": "findings",
            "findings": [{"id": "G2-R1-01", "severity": "P2", "summary": "x"}],
        }
        delta = {
            "base_sha": d_base,
            "merge_base": d_mb or a_base,
            "head_sha": HEAD,
            "tree_sha": TREE,
            "reviewer_family": "multi",
            "author_family": "agent",
            "panel_seats": self.SEATS,
            "risk_tier": tier,
            "round": 2,
            "review_mode": "delta",
            "delta_from": OTHER_HEAD,
            "verdict": "clean",
            "findings": [],
            "prior_findings_status": [{"id": "G2-R1-01", "status": "closed"}],
        }
        return anchor, delta

    def _run_delta_probe_suite(self, mod: types.ModuleType) -> None:
        lines40 = "".join(f"l_{i}\n" for i in range(40))
        a1, d1 = self._delta_pair("tier1_code")
        a2b, d2b = self._delta_pair("tier2b_cli_policy")

        def cmp_obj(specs, mb=BASE, status="ahead"):
            items = [s[0] if isinstance(s, tuple) else s for s in specs]
            res = {"status": status, "files": items}
            if mb is not None:
                res["merge_base_commit"] = {"sha": mb}
            return res

        def sb(p_specs, n_specs, **kw):
            return _make_gh(
                mod,
                {
                    f"compare/{BASE}...{OTHER_HEAD}": cmp_obj(p_specs, BASE),
                    f"compare/{BASE}...{HEAD}": cmp_obj(n_specs, BASE),
                },
                p_specs,
                n_specs,
                **kw,
            )

        # 1. `review_result` & `reconcile` same-base Tier 1 verifier wiring and
        # exception fail-closed.
        a_rev = gate2_review(
            review_id=20, head_sha=OTHER_HEAD, tree_sha=OTHER_TREE,
            submitted_at="2026-11-23T01:00:00Z", reviewer_family="multi",
            author_family="agent", panel_seats=self.SEATS,
            risk_tier="tier1_code", round=1, verdict="findings",
            findings=[{"id": "G2-R1-01", "severity": "P2", "summary": "x"}],
        )
        d_rev = gate2_review(
            review_id=21, head_sha=HEAD, tree_sha=TREE,
            submitted_at="2026-11-23T02:00:00Z", reviewer_family="multi",
            author_family="agent", panel_seats=self.SEATS,
            risk_tier="tier1_code", round=2, review_mode="delta",
            delta_from=OTHER_HEAD,
            prior_findings_status=[{"id": "G2-R1-01", "status": "closed"}],
        )
        self.assertEqual(
            mod.review_result(
                HEAD, [], reviews=[a_rev, d_rev], base_sha=BASE, tree_sha=TREE,
                historical_trees={OTHER_HEAD: OTHER_TREE},
                delta_base_verifier=lambda a, d: False,
            ).state,
            "pending",
        )

        def boom(a, d):
            raise RuntimeError("boom")

        self.assertEqual(
            mod.review_result(
                HEAD, [], reviews=[a_rev, d_rev], base_sha=BASE, tree_sha=TREE,
                historical_trees={OTHER_HEAD: OTHER_TREE},
                delta_base_verifier=boom,
            ).state,
            "pending",
        )
        with patch("sys.stdout", new=io.StringIO()):
            fake = FakeGitHub([pull(head=HEAD)], {1: []}, reviews={1: [a_rev, d_rev]})
            fake.verify_delta_base_advance = lambda a, d: False
            self.assertEqual(mod.reconcile(fake)[HEAD].state, "pending")
        # Intervening or malformed `base_changed_at` must fail closed even when
        # a delta review transfers via one-commit identity (`B0 -> B1 -> B2`).
        ik = f"one:{'6' * 40}:{TREE}:{'7' * 64}"
        b0 = "4" * 40
        a_b0 = gate2_review(
            review_id=20, head_sha=OTHER_HEAD, tree_sha=OTHER_TREE,
            base_sha=b0, merge_base=b0,
            submitted_at="2026-11-23T01:00:00Z", reviewer_family="multi",
            author_family="agent", panel_seats=self.SEATS,
            risk_tier="tier1_code", round=1, verdict="findings",
            findings=[{"id": "G2-R1-01", "severity": "P2", "summary": "x"}],
        )
        d_b1 = gate2_review(
            review_id=21, head_sha=HEAD, tree_sha=TREE,
            base_sha=OTHER_BASE, merge_base=OTHER_BASE, identity_key=ik,
            submitted_at="2026-11-23T02:00:00Z", reviewer_family="multi",
            author_family="agent", panel_seats=self.SEATS,
            risk_tier="tier1_code", round=2, review_mode="delta",
            delta_from=OTHER_HEAD,
            prior_findings_status=[{"id": "G2-R1-01", "status": "closed"}],
        )
        self.assertEqual(
            mod.review_result(
                "1" * 40, [], reviews=[a_b0, d_b1],
                base_sha=BASE, tree_sha=TREE, identity_key=ik,
                base_changed_at="2026-11-23T01:30:00Z",
                historical_identities={(HEAD, OTHER_BASE): (TREE, ik)},
                historical_trees={OTHER_HEAD: OTHER_TREE},
                delta_base_verifier=lambda a, d: True,
            ).state,
            "pending",
        )
        self.assertEqual(
            mod.review_result(
                "1" * 40, [], reviews=[a_b0, d_b1],
                base_sha=BASE, tree_sha=TREE, identity_key=ik,
                base_changed_at="not-a-timestamp",
                historical_identities={(HEAD, OTHER_BASE): (TREE, ik)},
                historical_trees={OTHER_HEAD: OTHER_TREE},
                delta_base_verifier=lambda a, d: True,
            ).state,
            "failure",
        )
        d_b1_payload, _, _, _ = mod.parse_gate2_payload(d_b1["body"])
        self.assertIsNotNone(
            mod._delta_review_problem(
                [("review", a_b0), ("review", d_b1)], [], d_b1, d_b1_payload,
                0, {OTHER_HEAD: OTHER_TREE}, BASE, "not-a-timestamp",
                delta_base_verifier=lambda a, d: True,
            )
        )

        # 2. Anchor/delta compare status, merge-base, and 300-file caps.
        s_old = _make_file("exocrate/x/src/lib.rs", lines40)
        s_new = _make_file("exocrate/x/src/lib.rs", lines40 + "fn f() {}\n")
        self.assertTrue(sb([s_old], [s_new]).verify_delta_base_advance(a1, d1))
        a_bad_mb, d_bad_mb = self._delta_pair("tier1_code", a_mb=OTHER_BASE, d_mb=BASE)
        self.assertFalse(
            sb([s_old], [s_new]).verify_delta_base_advance(a_bad_mb, d_bad_mb)
        )
        self.assertFalse(_make_gh(mod, {
            f"compare/{BASE}...{OTHER_HEAD}": cmp_obj([s_old], OTHER_BASE),
            f"compare/{BASE}...{HEAD}": cmp_obj([s_new], BASE),
        }, [s_old], [s_new]).verify_delta_base_advance(a1, d1))
        self.assertFalse(_make_gh(mod, {
            f"compare/{BASE}...{OTHER_HEAD}": cmp_obj([s_old], BASE),
            f"compare/{BASE}...{HEAD}": cmp_obj([s_new], OTHER_BASE),
        }, [s_old], [s_new]).verify_delta_base_advance(a1, d1))
        self.assertFalse(_make_gh(mod, {
            f"compare/{BASE}...{OTHER_HEAD}": cmp_obj([s_old], BASE, "diverged"),
            f"compare/{BASE}...{HEAD}": cmp_obj([s_new], BASE, "ahead"),
        }, [s_old], [s_new]).verify_delta_base_advance(a1, d1))
        self.assertFalse(_make_gh(mod, {
            f"compare/{BASE}...{OTHER_HEAD}": cmp_obj([s_old], BASE, "ahead"),
            f"compare/{BASE}...{HEAD}": cmp_obj([s_new], BASE, "identical"),
        }, [s_old], [s_new]).verify_delta_base_advance(a1, d1))
        a_sb_mb, d_sb_mb = self._delta_pair("tier1_code", d_mb=OTHER_BASE)
        self.assertFalse(_make_gh(mod, {
            f"compare/{BASE}...{OTHER_HEAD}": cmp_obj([s_old], BASE),
            f"compare/{BASE}...{HEAD}": cmp_obj([s_new], OTHER_BASE, "diverged"),
        }, [s_old], [s_new]).verify_delta_base_advance(a_sb_mb, d_sb_mb))
        # 300-file (`MAX_API_FILES`) truncation caps:
        # (a) 300 files in both `prior` and `new` (only f0 changed by 1 line):
        # kills `both_compare_300_caps_off`.
        many_prior = [
            _make_file(f"exocrate/x/src/f{i}.rs", "a\nb\nc\nd\ne\n")
            for i in range(299)
        ] + [_make_file("exocrate/x/src/f299.rs", "a\n", status="added")]
        f0_new = _make_file("exocrate/x/src/f0.rs", "a\nb\nc\nd\ne\nx\n")
        many_new_300 = [f0_new, *many_prior[1:]]
        self.assertFalse(
            sb(many_prior, many_new_300).verify_delta_base_advance(a1, d1)
        )
        # (b) 300 files in `prior`, 299 in `new` (valid revert of added f299):
        # kills `prior_files_300_cap_off` even when `new_files` cap stays on.
        many_new_299 = [f0_new, *many_prior[1:299]]
        self.assertFalse(
            sb(many_prior, many_new_299).verify_delta_base_advance(a1, d1)
        )
        # (c) 299 files in `prior`, 300 in `new` (duplicate f0 across base
        # advance): kills `new_files_300_cap_off` by checking fast-fail before
        # base-drift comparison (`len(calls) == 2`).
        a_adv, d_adv = self._delta_pair("tier1_code", a_base=OTHER_BASE, d_base=BASE)
        calls_new300 = []
        self.assertFalse(_make_gh(mod, {
            f"compare/{OTHER_BASE}...{OTHER_HEAD}": cmp_obj(many_prior[:299], OTHER_BASE),
            f"compare/{BASE}...{HEAD}": cmp_obj([f0_new, f0_new, *many_prior[1:299]], OTHER_BASE, "diverged"),
            f"compare/{OTHER_BASE}...{BASE}": cmp_obj([{"filename": "anneal/theory/Other.lean"}], mb=None),
        }, many_prior[:299], [f0_new, *many_prior[1:299]], calls=calls_new300).verify_delta_base_advance(a_adv, d_adv))
        self.assertEqual(len(calls_new300), 2)

        # 3. `new_paths <= prior_paths`, tier checks, Tier 2 rejection,
        # dynamic CI/CODEOWNERS rules, base-drift config, duplicates, and
        # `new_by_name <= prior_by_name`.
        extra = _make_file("exocrate/x/src/extra.rs", "fn e() {}\n", status="added")
        calls_subset = []
        self.assertFalse(_make_gh(mod, {
            f"compare/{OTHER_BASE}...{OTHER_HEAD}": cmp_obj([s_old], OTHER_BASE),
            f"compare/{BASE}...{HEAD}": cmp_obj([s_new, extra], OTHER_BASE, "diverged"),
            f"compare/{OTHER_BASE}...{BASE}": cmp_obj(
                [{"filename": "anneal/theory/Other.lean"}], mb=None),
        }, [s_old], [s_new, extra], calls=calls_subset).verify_delta_base_advance(
            a_adv, d_adv
        ))
        self.assertEqual(len(calls_subset), 2)
        # Tier 2b payload is rejected unconditionally, and Tier 0 -> Tier 1
        # escalation is rejected in `verify_delta_base_advance`.
        self.assertFalse(sb([s_old], [s_new]).verify_delta_base_advance(a2b, d2b))
        a0_to_1, d0_to_1 = self._delta_pair("tier1_code", a_tier="tier0_docs")
        doc_old = _make_file("anneal/docs/note.md", lines40)
        doc_new = _make_file("anneal/docs/note.md", lines40 + "line\n")
        self.assertFalse(
            sb([doc_old], [doc_new]).verify_delta_base_advance(a0_to_1, d0_to_1)
        )
        # Anchor vs delta path-tier checks (`tier1_code` dropped in `new_paths`,
        # and `tier1_code` retained under `tier1_code -> tier0_docs`).
        rs_add = _make_file("exocrate/x/src/temp.rs", "fn t() {}\n", status="added")
        a0, d0 = self._delta_pair("tier0_docs")
        self.assertFalse(
            sb([doc_old, rs_add], [doc_new]).verify_delta_base_advance(a0, d0)
        )
        a1_to_0, d1_to_0 = self._delta_pair("tier0_docs", a_tier="tier1_code")
        self.assertFalse(
            sb([rs_add, doc_old], [rs_add, doc_new])
            .verify_delta_base_advance(a1_to_0, d1_to_0)
        )
        # Protected prefixes, suffixes, dot-paths, TCB, CODEOWNERS, and CI
        # scripts are all rejected unconditionally.
        for prot_path in (
            "anneal/trusted/lean/Trusted/MirSemantics/Boundary.lean",
            "zerocopy/zerocopy-derive/src/lib.rs",
            "zerocopy/proofs/01_usize_pointer_metadata/Spec.lean",
            "anneal/correspondence/Anneal/MiniRust/Foo.lean",
            "anneal/ci/run_anneal_check.sh",
            "anneal/ci/pack_omnibus_archive.sh",
            "anneal/ci/prebuild_bundled_oleans.py",
            "githooks/pre-push",
            "tools/doc.sh",
            "exocrate/x/helper.py",
            "exocrate/x/.hidden.txt",
            "vendor/foo/src/lib.rs",
        ):
            p_fb = _make_file(prot_path, lines40)
            n_fb = _make_file(prot_path, lines40 + "# fix\n")
            self.assertEqual(mod._min_path_risk_tier(prot_path), "tier2")
            self.assertFalse(sb([p_fb], [n_fb]).verify_delta_base_advance(a1, d1))
            self.assertFalse(sb([p_fb], [n_fb]).verify_delta_base_advance(a2b, d2b))
        # Dynamic `ci/checks.toml` & `.github/CODEOWNERS` rules + fail-closed
        # fallbacks kill all CI-policy-loader mutants (using non-dot, non-script
        # paths so static rules do not mask loader mutants).
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "ci").mkdir()
            (root / ".github").mkdir()
            dyn_toml = (
                "schema_version = 1\n"
                "[tcb]\n"
                'extra_executable_paths = ["dyn/exec.rs"]\n'
                "[tcb.caller]\n"
                'caller_workflows = ["dyn/workflows/dyn-gate.txt"]\n'
                "[pins.dyn]\n"
                'path = "dyn/pin.json"\n'
                "[images.dyn]\n"
                'dockerfile = "dyn/img.txt"\n'
                'context = [{ kind = "glob", include = ["dyn/ctx/**"] }]\n'
                "[caches.dyn]\n"
                'cargo_locked = { workspace = "dyn/ws/Cargo.toml" }\n'
            )
            dyn_co = "/dyn/owned/** @owner\n"
            (root / "ci" / "checks.toml").write_text(dyn_toml, encoding="utf-8")
            (root / ".github" / "CODEOWNERS").write_text(dyn_co, encoding="utf-8")
            mod._load_ci_policy_rules_cached.cache_clear()
            try:
                with patch.object(mod, "_REPO_ROOT", root):
                    for dyn_path in (
                        "dyn/workflows/dyn-gate.txt",
                        "dyn/exec.rs",
                        "dyn/pin.json",
                        "dyn/img.txt",
                        "dyn/ctx/a.txt",
                        "dyn/owned/x.rs",
                    ):
                        self.assertEqual(mod._min_path_risk_tier(dyn_path), "tier2")
                    dyn_rules = mod._get_ci_policy_rules()
                    self.assertIsNotNone(dyn_rules)
                    self.assertTrue(
                        any(
                            mod._match_path_pattern("dyn/ws/Cargo.lock", pat)
                            for pat in dyn_rules.protected_patterns
                        )
                    )
                # Unknown image context kind must fail closed.
                (root / "ci" / "checks.toml").write_text(
                    dyn_toml.replace('kind = "glob"', 'kind = "other"'),
                    encoding="utf-8",
                )
                mod._load_ci_policy_rules_cached.cache_clear()
                with patch.object(mod, "_REPO_ROOT", root):
                    self.assertIsNone(mod._get_ci_policy_rules())
                # Empty CODEOWNERS must fail closed.
                (root / "ci" / "checks.toml").write_text(dyn_toml, encoding="utf-8")
                (root / ".github" / "CODEOWNERS").write_text("# empty\n", encoding="utf-8")
                mod._load_ci_policy_rules_cached.cache_clear()
                with patch.object(mod, "_REPO_ROOT", root):
                    self.assertIsNone(mod._get_ci_policy_rules())
                    self.assertFalse(mod._policy_configs_match_trees({}, {}))
                    self.assertEqual(
                        mod._min_path_risk_tier("anneal/docs/n.md"), "tier2",
                    )
                    calls_none = []
                    self.assertFalse(
                        sb([s_old], [s_old], calls=calls_none)
                        .verify_delta_base_advance(a1, d1)
                    )
                    self.assertEqual(calls_none, [])
            finally:
                mod._load_ci_policy_rules_cached.cache_clear()
        # Policy configs in `all_pr_paths` or differing/missing in `a_tree` or
        # `d_tree` must fail closed.
        local_checks = (mod._REPO_ROOT / "ci" / "checks.toml").read_text(
            encoding="utf-8"
        )
        cfg_pr = _make_file("ci/checks.toml", local_checks, base_content="# old\n")
        self.assertFalse(
            sb([cfg_pr, s_old], [cfg_pr, s_new]).verify_delta_base_advance(a1, d1)
        )
        drifted_checks = {
            "path": "ci/checks.toml",
            "mode": "100644",
            "type": "blob",
            "sha": _blob_sha(local_checks + "\n# drift\n"),
        }
        self.assertFalse(
            sb([s_old], [s_new], extra_a_tree=(drifted_checks,))
            .verify_delta_base_advance(a1, d1)
        )
        self.assertFalse(
            sb([s_old], [s_new], extra_d_tree=(drifted_checks,))
            .verify_delta_base_advance(a1, d1)
        )
        self.assertFalse(
            sb([s_old], [s_new], omit_a_policy=(".github/CODEOWNERS",))
            .verify_delta_base_advance(a1, d1)
        )
        self.assertFalse(
            sb([s_old], [s_new], omit_d_policy=(".github/CODEOWNERS",))
            .verify_delta_base_advance(a1, d1)
        )
        # Base-drift overlap on `root-manifest.sha256` and `ci/checks.toml`
        # must both fail closed in `_delta_base_advance_allows`.
        self.assertFalse(mod._delta_base_advance_allows(
            "ahead",
            [{"filename": "anneal/trusted/root-manifest.sha256"}],
            {"anneal/trusted/root-manifest.sha256"},
        ))
        self.assertFalse(_make_gh(mod, {
            f"compare/{OTHER_BASE}...{OTHER_HEAD}": cmp_obj([s_old], OTHER_BASE),
            f"compare/{BASE}...{HEAD}": cmp_obj([s_new], OTHER_BASE, "diverged"),
            f"compare/{OTHER_BASE}...{BASE}": cmp_obj(
                [{"filename": "ci/checks.toml"}], mb=None),
        }, [s_old], [s_new]).verify_delta_base_advance(a_adv, d_adv))
        self.assertFalse(_make_gh(mod, {
            f"compare/{BASE}...{OTHER_HEAD}": cmp_obj([s_old, s_old], BASE),
            f"compare/{BASE}...{HEAD}": cmp_obj([s_new], BASE),
        }, [s_old], [s_new]).verify_delta_base_advance(a1, d1))
        self.assertFalse(_make_gh(mod, {
            f"compare/{BASE}...{OTHER_HEAD}": cmp_obj([s_old], BASE),
            f"compare/{BASE}...{HEAD}": cmp_obj([s_new, s_new], BASE),
        }, [s_old], [s_new]).verify_delta_base_advance(a1, d1))
        ren_old = _make_file(
            "exocrate/x/src/ren.rs", lines40, status="renamed",
            previous_filename="exocrate/x/src/prev.rs",
        )
        prev_rem = _make_file(
            "exocrate/x/src/prev.rs", "", base_content="a\n", status="removed",
        )
        self.assertFalse(
            sb([s_old, ren_old], [s_new, ren_old, prev_rem])
            .verify_delta_base_advance(a1, d1)
        )

        # 4. Modes (`100644` only — rejecting `100755`, `120000`, `160000`),
        # tree/compare SHA/presence cross-checks, and status/prev eq.
        sym = _make_file("exocrate/x/src/link", "target", mode="120000")
        self.assertFalse(
            sb([sym, s_old], [sym, s_new]).verify_delta_base_advance(a1, d1)
        )
        exec_old = _make_file("exocrate/x/src/lib.rs", lines40, mode="100755")
        exec_new = _make_file(
            "exocrate/x/src/lib.rs", lines40 + "fn f() {}\n", mode="100755",
        )
        self.assertFalse(
            sb([exec_old], [exec_new]).verify_delta_base_advance(a1, d1)
        )
        del_rem = _make_file(
            "exocrate/x/src/deleted.rs", "", base_content="a\n", status="removed",
        )
        ghost_tree = ({"path": "exocrate/x/src/deleted.rs",
                       "mode": "100644", "type": "blob", "sha": "7" * 40},)
        self.assertFalse(sb(
            [del_rem, s_old], [del_rem, s_new],
            extra_a_tree=ghost_tree, extra_d_tree=ghost_tree,
        ).verify_delta_base_advance(a1, d1))
        bad_old_sha = _make_file("exocrate/x/src/lib.rs", lines40, sha_override="9" * 40)
        self.assertFalse(_make_gh(mod, {
            f"compare/{BASE}...{OTHER_HEAD}": cmp_obj([bad_old_sha], BASE),
            f"compare/{BASE}...{HEAD}": cmp_obj([s_new], BASE),
        }, [s_old], [s_new]).verify_delta_base_advance(a1, d1))
        bad_new_sha = _make_file(
            "exocrate/x/src/lib.rs", lines40 + "fn f() {}\n", sha_override="8" * 40,
        )
        self.assertFalse(_make_gh(mod, {
            f"compare/{BASE}...{OTHER_HEAD}": cmp_obj([s_old], BASE),
            f"compare/{BASE}...{HEAD}": cmp_obj([bad_new_sha], BASE),
        }, [s_old], [s_new]).verify_delta_base_advance(a1, d1))
        self.assertFalse(sb(
            [ren_old, s_old], [ren_old, s_new],
            extra_a_tree=({"path": "exocrate/x/src/prev.rs",
                           "mode": "100644", "type": "blob", "sha": "7" * 40},),
        ).verify_delta_base_advance(a1, d1))
        self.assertFalse(sb(
            [ren_old, s_old], [ren_old, s_new],
            extra_d_tree=({"path": "exocrate/x/src/prev.rs",
                           "mode": "100644", "type": "blob", "sha": "7" * 40},),
        ).verify_delta_base_advance(a1, d1))
        s_added = _make_file("exocrate/x/src/lib.rs", lines40, status="added")
        self.assertFalse(
            sb([s_added], [s_new]).verify_delta_base_advance(a1, d1)
        )
        ren_alt = _make_file(
            "exocrate/x/src/ren.rs", lines40 + "fn g() {}\n", status="renamed",
            previous_filename="exocrate/x/src/other_prev.rs",
        )
        other_prev_rem = _make_file(
            "exocrate/x/src/other_prev.rs", "", base_content="a\n",
            status="removed",
        )
        self.assertFalse(
            sb([ren_old, other_prev_rem], [ren_alt, other_prev_rem])
            .verify_delta_base_advance(a1, d1)
        )

        # 5. File, line, fraction, generated-path, blob-size, blob-line, and
        # matcher-work caps.
        big1 = _make_file("exocrate/x/src/b.rs", "".join(f"b{i}\n" for i in range(2000)))
        o26 = [big1] + [_make_file(f"exocrate/x/src/m{i}.rs", "a\n") for i in range(26)]
        n26 = [big1] + [_make_file(f"exocrate/x/src/m{i}.rs", "a\nb\n") for i in range(26)]
        self.assertFalse(sb(o26, n26).verify_delta_base_advance(a1, d1))
        f_old = _make_file("exocrate/x/src/fix.rs", "a\n")
        f_old2 = _make_file("exocrate/x/src/fix2.rs", "a\n")
        f_201 = _make_file(
            "exocrate/x/src/fix.rs", "a\n" + "".join(f"x{i}\n" for i in range(201)),
        )
        f_201_b = _make_file(
            "exocrate/x/src/fix2.rs", "a\n" + "".join(f"y{i}\n" for i in range(201)),
        )
        # 201 + 201 = 402 > DELTA_MAX_FIX_LINES (400), while each single file
        # stays <= 400 and 402 / 2404 = 16.7% <= 30%, isolating the cumulative
        # `altered_lines > DELTA_MAX_FIX_LINES` check.
        self.assertFalse(
            sb([big1, f_old, f_old2], [big1, f_201, f_201_b])
            .verify_delta_base_advance(a1, d1)
        )
        p_frac = _make_file("exocrate/x/src/lib.rs", "".join(f"l{i}\n" for i in range(28)))
        n_frac = _make_file(
            "exocrate/x/src/lib.rs",
            "".join(f"l{i}\n" for i in range(28)) + "".join(f"f{i}\n" for i in range(13)),
        )
        self.assertFalse(
            sb([p_frac], [n_frac]).verify_delta_base_advance(a1, d1)
        )
        gen = _make_file(
            "zerocopy/tests/ui-stable/foo.stderr",
            "".join(f"e{i}\n" for i in range(1500)),
        )
        c_old = _make_file("exocrate/x/src/w.rs", "".join(f"l{i}\n" for i in range(70)))
        c_35 = _make_file(
            "exocrate/x/src/w.rs",
            "".join(f"l{i}\n" for i in range(70)) + "".join(f"f{i}\n" for i in range(35)),
        )
        self.assertFalse(
            sb([gen, c_old], [gen, c_35]).verify_delta_base_advance(a1, d1)
        )
        big_sha = "f" * 40
        big_b64 = base64.b64encode(
            b"a" * (mod.DELTA_MAX_BLOB_BYTES + 1)
        ).decode("ascii")
        gh_big = _make_gh(mod, {}, [], [], extra_blobs={
            big_sha: {"sha": big_sha, "encoding": "base64", "content": big_b64}
        })
        try:
            gh_big.blob_text(big_sha)
            self.fail("expected ValueError on oversized blob")
        except ValueError:
            pass
        too_many = ["a\n"] * (mod.DELTA_MAX_BLOB_LINES + 1)
        self.assertIsNone(mod._sequence_delta_lines(too_many, too_many))
        self.assertIsNone(mod._sequence_delta_lines(
            [f"a{i}\n" for i in range(3200)],
            [f"b{i}\n" for i in range(3200)],
        ))

        # 6. Whole-blob fail-closed directive, waiver, and Lean proof-escape
        # checks across both base (`old_text`) and head (`new_text`).
        self.assertIsNone(
            mod._blob_delta_lines(
                "ok\n", "ok\n-- anneal-trust-tier: trusted\n", path="a.lean"
            )
        )
        self.assertIsNone(
            mod._blob_delta_lines(
                "ok\n-- anneal-trust-tier: trusted\n", "ok\n", path="a.lean"
            )
        )
        self.assertIsNone(
            mod._blob_delta_lines(
                "ok\n", "ok\ntheorem t : True := by sorry\n", path="a.lean"
            )
        )
        self.assertIsNone(
            mod._blob_delta_lines(
                "ok\n", 'ok\n@[extern "f"]\n', path="a.lean"
            )
        )
        self.assertIsNotNone(
            mod._blob_delta_lines(
                "ok\n", 'ok\nextern "C" fn f() {}\n', path="a.rs"
            )
        )
        # Multi-line non-`.rs` waiver move and `.rs` comment-split waiver.
        tpl1 = "#[anneal::\ntrusted]\nfn a() {}\nfn b() {}\n"
        tpl2 = "fn a() {}\n#[anneal::\ntrusted]\nfn b() {}\n"
        self.assertIsNone(mod._blob_delta_lines(tpl1, tpl2, path="a.txt"))
        self.assertIsNone(
            mod._blob_delta_lines(
                "#[anneal /* c */ :: trusted]\nfn a() {}\n",
                "#[anneal /* c */ :: trusted]\nfn a() {}\nfn b() {}\n",
                path="a.rs",
            )
        )

    def test_delta_single_guard_mutations_100_percent_killed(self) -> None:
        source = Path(codex_review.__file__).read_text(encoding="utf-8")
        base_name, base_mod = _compile_mutant(source, "delta_baseline")
        try:
            self._run_delta_probe_suite(base_mod)
        finally:
            sys.modules.pop(base_name, None)

        survivors = []
        for idx, (name, (needle, replacement)) in enumerate(
            DELTA_MUTANTS.items()
        ):
            count = source.count(needle)
            self.assertEqual(
                count, 1, f"{name}: expected unique anchor, got {count}"
            )
            mutated = source.replace(needle, replacement, 1)
            mod_name, mod = _compile_mutant(mutated, f"delta_{idx}_{name}")
            killed = False
            try:
                self._run_delta_probe_suite(mod)
            except AssertionError:
                killed = True
            finally:
                sys.modules.pop(mod_name, None)
            if not killed:
                survivors.append(name)

        self.assertEqual(survivors, [], f"surviving delta mutants: {survivors}")
