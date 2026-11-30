# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""`codex_review` tests for Gate 2 delta base-advance and scope checks."""

import base64
import hashlib
from pathlib import Path
import tempfile
import time

import codex_review
from .support import (
    BASE, copy, FakeGitHub, gate2_payload, gate2_review, GitHub, HEAD, io,
    OTHER_HEAD, OTHER_TREE, patch, pull, reconcile, TREE, unittest,
)


class Gate2DeltaTransportTests(unittest.TestCase):
    """GitHub.verify_delta_base_advance against canned API responses."""

    A_MB, A_BASE, MID_BASE, D_BASE = "1" * 40, "2" * 40, "3" * 40, BASE
    A_HEAD, D_HEAD = OTHER_HEAD, HEAD
    MANIFEST = "anneal/trusted/root-manifest.sha256"
    SEATS = [
        {"seat": "seat1", "family": "claude", "status": "completed",
         "verdict": "clean"},
        {"seat": "seat2", "family": "gemini", "status": "completed",
         "verdict": "clean"},
    ]

    @staticmethod
    def _blob_sha(text):
        raw = text.encode("utf-8")
        return hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()

    @classmethod
    def _file(cls, name, content, *, base_content="", status="modified",
              mode="100644", elem_type="blob", omit_patch=False,
              previous_filename=None, additions=None, deletions=None,
              patch_override=None, sha_override=None):
        sha = sha_override or (
            "0" * 40 if status == "removed" else cls._blob_sha(content)
        )
        old_lns = base_content.splitlines() if status != "added" else []
        new_lns = content.splitlines() if status != "removed" else []
        if patch_override is not None:
            patch_text = patch_override
        elif omit_patch:
            patch_text = None
        else:
            body = ([f"-{ln}" for ln in old_lns]
                    + [f"+{ln}" for ln in new_lns])
            hdr = f"@@ -1,{len(old_lns)} +1,{len(new_lns)} @@\n"
            patch_text = hdr + "\n".join(body)
        if additions is None:
            additions = (
                sum(1 for ln in patch_text.splitlines()
                    if ln.startswith("+") and not ln.startswith("+++"))
                if isinstance(patch_text, str) else len(new_lns)
            )
        if deletions is None:
            deletions = (
                sum(1 for ln in patch_text.splitlines()
                    if ln.startswith("-") and not ln.startswith("---"))
                if isinstance(patch_text, str) else len(old_lns)
            )
        entry = {
            "filename": name,
            "status": status,
            "sha": sha,
            "additions": additions,
            "deletions": deletions,
        }
        if patch_text is not None:
            entry["patch"] = patch_text
        if previous_filename is not None:
            entry["previous_filename"] = previous_filename
        tree_item = (
            None if status == "removed"
            else {"path": name, "mode": mode, "type": elem_type, "sha": sha}
        )
        encoded = base64.b64encode(content.encode("utf-8")).decode("ascii")
        blob_obj = (
            None if status == "removed"
            else {"sha": sha, "encoding": "base64", "content": encoded}
        )
        return entry, tree_item, blob_obj

    @staticmethod
    def _cmp(files, mb=None, status="ahead"):
        items = [f[0] if isinstance(f, tuple) else f for f in files]
        res = {"status": status, "files": items}
        if mb is not None:
            res["merge_base_commit"] = {"sha": mb}
        return res

    @classmethod
    def _policy_tree_items(cls, skip_paths=()):
        rules = codex_review._get_ci_policy_rules()
        if rules is None:
            return []
        return [
            {"path": p, "mode": "100644", "type": "blob", "sha": sha}
            for p, sha in rules.config_blob_shas
            if p not in skip_paths
        ]

    @classmethod
    def _tree_payload(cls, tree_sha, specs, extra_items=(), truncated=False,
                      omit_policy=()):
        items = [s[1] for s in specs
                 if isinstance(s, tuple) and s[1] is not None]
        items.extend(extra_items)
        skip = (
            {s[0]["filename"] for s in specs if isinstance(s, tuple)}
            | {item["path"] for item in items if isinstance(item, dict)}
            | set(omit_policy)
        )
        items.extend(cls._policy_tree_items(skip))
        return {"sha": tree_sha, "truncated": truncated, "tree": items}

    def _gh(self, comparisons, prior_specs, new_specs, *, extra_blobs=None,
            extra_a_tree=(), extra_d_tree=(), omit_a_policy=(),
            omit_d_policy=(), truncated=False, calls=None):
        blobs = {}
        for spec in (*prior_specs, *new_specs):
            if isinstance(spec, tuple) and spec[2] is not None:
                blobs[spec[2]["sha"]] = spec[2]
        if extra_blobs:
            blobs.update(extra_blobs)
        trees = {
            f"git/trees/{OTHER_TREE}?recursive=1": self._tree_payload(
                OTHER_TREE, prior_specs, extra_a_tree, truncated=truncated,
                omit_policy=omit_a_policy),
            f"git/trees/{TREE}?recursive=1": self._tree_payload(
                TREE, new_specs, extra_d_tree, truncated=truncated,
                omit_policy=omit_d_policy),
        }
        gh = GitHub("google/zerocopy", "token")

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

    def _pair(self, tier="tier1_code", a_tier=None, a_base=None, d_base=None,
              a_mb=None, d_mb=None):
        ab = a_base or self.A_BASE
        db = d_base or self.D_BASE
        anchor = gate2_payload(
            base_sha=ab, merge_base=a_mb or ab, head_sha=self.A_HEAD,
            tree_sha=OTHER_TREE, reviewer_family="multi",
            author_family="agent", panel_seats=self.SEATS,
            risk_tier=a_tier or tier, round=1, verdict="findings",
            findings=[{"id": "G2-R1-01", "severity": "P2", "summary": "x"}],
        )
        delta = gate2_payload(
            base_sha=db, merge_base=d_mb or ab, head_sha=self.D_HEAD,
            tree_sha=TREE, reviewer_family="multi", author_family="agent",
            panel_seats=self.SEATS, risk_tier=tier, round=2,
            review_mode="delta", delta_from=self.A_HEAD,
            prior_findings_status=[{"id": "G2-R1-01", "status": "closed"}],
        )
        return anchor, delta

    @staticmethod
    def _lines(n, prefix="l"):
        return "".join(f"{prefix}_{i}\n" for i in range(n))

    def test_no_rebase_and_partial_rebase_check_pr_overlap_and_policy(self):
        prior = [self._file("zerocopy/src/lib.rs", self._lines(40))]
        new = [self._file("zerocopy/src/lib.rs",
                          self._lines(40) + "f1\nf2\n")]
        cmps = {
            f"compare/{self.A_BASE}...{self.A_HEAD}": self._cmp(
                prior, self.A_BASE),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                new, self.A_BASE, "diverged"),
            f"compare/{self.A_BASE}...{self.D_BASE}": self._cmp(
                [{"filename": "anneal/theory/Other.lean"}]),
        }
        a, d = self._pair()
        gh = self._gh(cmps, prior, new)
        self.assertTrue(gh.verify_delta_base_advance(a, d))
        # Unrebased branch is rejected when main touched the PR's own file, a
        # review-governing policy file, `ci/checks.toml`, or an editor/agent
        # config.
        for bad in ("zerocopy/src/lib.rs", "anneal/AGENTS.md",
                    "anneal/ci/codex_review.py", ".github/workflows/ci.yml",
                    "anneal/skills/x/SKILL.md", "zerocopy/CLAUDE.md",
                    "ci/checks.toml", ".vscode/settings.json",
                    "anneal/.agents/skills.json", ".mcp.json", ".cursorrules"):
            with self.subTest(bad=bad):
                c2 = copy.deepcopy(cmps)
                c2[f"compare/{self.A_BASE}...{self.D_BASE}"]["files"] = [
                    {"filename": bad}]
                self.assertFalse(
                    self._gh(c2, prior, new).verify_delta_base_advance(a, d))
        # Partial rebase (`a_mb < d_mb < d_base`) where `d_mb..d_base` touched
        # the PR's file must also fail closed.
        a_mid, d_mid = self._pair(d_mb=self.MID_BASE)
        mid_cmps = {
            f"compare/{self.A_BASE}...{self.A_HEAD}": self._cmp(
                prior, self.A_BASE),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                new, self.MID_BASE, "diverged"),
            f"compare/{self.A_BASE}...{self.D_BASE}": self._cmp(
                [{"filename": "anneal/theory/Other.lean"},
                 {"filename": "zerocopy/src/lib.rs"}]),
            f"compare/{self.A_BASE}...{self.MID_BASE}": self._cmp(
                [{"filename": "anneal/theory/Other.lean"}]),
            f"compare/{self.MID_BASE}...{self.D_BASE}": self._cmp(
                [{"filename": "zerocopy/src/lib.rs"}]),
        }
        gh_mid = self._gh(mid_cmps, prior, new)
        self.assertFalse(gh_mid.verify_delta_base_advance(a_mid, d_mid))
        mid_ok = copy.deepcopy(mid_cmps)
        mid_ok[f"compare/{self.A_BASE}...{self.D_BASE}"]["files"] = [
            {"filename": "anneal/theory/Other.lean"},
            {"filename": "anneal/theory/More.lean"},
        ]
        mid_ok[f"compare/{self.MID_BASE}...{self.D_BASE}"]["files"] = [
            {"filename": "anneal/theory/More.lean"},
        ]
        gh_mid_ok = self._gh(mid_ok, prior, new)
        self.assertTrue(gh_mid_ok.verify_delta_base_advance(a_mid, d_mid))
        div = copy.deepcopy(cmps)
        div[f"compare/{self.A_BASE}...{self.D_BASE}"]["status"] = "diverged"
        self.assertFalse(
            self._gh(div, prior, new).verify_delta_base_advance(a, d))

    def test_omitted_patch_blob_diff_and_stale_anchor_rejection(self):
        txt_a = self._lines(3000, "a")
        txt_b = self._lines(2500, "b")
        prior = [
            self._file("exocrate/x/src/big_a.rs", txt_a, omit_patch=True,
                       additions=3000),
            self._file("exocrate/x/src/big_b.rs", txt_b, omit_patch=True,
                       additions=2500),
        ]
        new = [
            self._file("exocrate/x/src/big_a.rs", txt_a, omit_patch=True,
                       additions=3000),
            self._file("exocrate/x/src/big_b.rs", txt_b + "fn ok() {}\n",
                       omit_patch=True, additions=2501),
        ]
        cmps = {
            f"compare/{self.A_BASE}...{self.A_HEAD}": self._cmp(
                prior, self.A_BASE),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                new, self.A_BASE, "diverged"),
            f"compare/{self.A_BASE}...{self.D_BASE}": self._cmp(
                [{"filename": "zerocopy/src/more.rs"}]),
        }
        calls = []
        a, d = self._pair("tier1_code")
        gh = self._gh(cmps, prior, new, calls=calls)
        self.assertTrue(gh.verify_delta_base_advance(a, d))
        # Unchanged `big_a.rs` short-circuits by `(mode, type, sha)`.
        self.assertNotIn(f"git/blobs/{prior[0][0]['sha']}", calls)
        stale_a, stale_d = self._pair(
            "tier1_code", a_mb=self.A_MB, d_mb=self.A_MB)
        stale_cmps = copy.deepcopy(cmps)
        stale_cmps[f"compare/{self.A_BASE}...{self.A_HEAD}"] = self._cmp(
            prior, self.A_MB, "diverged")
        self.assertFalse(
            self._gh(stale_cmps, prior, new).verify_delta_base_advance(
                stale_a, stale_d))
        bad_new = [
            prior[0],
            self._file("exocrate/x/src/big_b.rs",
                       txt_b + "-- anneal-trust-tier: trusted\n",
                       omit_patch=True, additions=2501),
        ]
        bad_cmps = copy.deepcopy(cmps)
        bad_cmps[f"compare/{self.D_BASE}...{self.D_HEAD}"] = self._cmp(
            bad_new, self.A_BASE, "diverged")
        self.assertFalse(
            self._gh(bad_cmps, prior, bad_new).verify_delta_base_advance(a, d))

    def test_line_movement_and_waiver_retargeting_fail_closed(self):
        # Moving a PR-added `#[anneal::trusted]` line onto an existing base fn
        # leaves the patch `+/-` sequence identical, yet full blob diffing
        # catches both the moved line and the waiver change.
        base_rs = "".join(f"pub fn base_{i}() {{}}\n" for i in range(40))
        r1_rs = base_rs + "#[anneal::trusted]\npub fn helper() {}\n"
        r2_rs = "#[anneal::trusted]\n" + base_rs + "pub fn helper() {}\n"
        same_patch = (
            "@@ -1,0 +1,2 @@\n+#[anneal::trusted]\n+pub fn helper() {}"
        )
        p_spec = [self._file("zerocopy/src/lib.rs", r1_rs,
                             base_content=base_rs, patch_override=same_patch,
                             additions=40)]
        n_spec = [self._file("zerocopy/src/lib.rs", r2_rs,
                             base_content=base_rs, patch_override=same_patch,
                             additions=40)]
        a, d = self._pair("tier1_code", a_base=self.D_BASE, d_base=self.D_BASE,
                          a_mb=self.D_BASE, d_mb=self.D_BASE)
        cmps = {
            f"compare/{self.D_BASE}...{self.A_HEAD}": self._cmp(
                p_spec, self.D_BASE),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                n_spec, self.D_BASE),
        }
        self.assertFalse(
            self._gh(cmps, p_spec, n_spec).verify_delta_base_advance(a, d))
        # Moving a 300-line added block across 500 unchanged base lines (with
        # identical patch `+/-` lines) exceeds the 400-line cap.
        base_big = self._lines(500, "base")
        added_300 = self._lines(300, "new")
        p_blk = [self._file("zerocopy/src/lib.rs", base_big + added_300,
                            base_content=base_big, additions=2000)]
        n_blk = [self._file("zerocopy/src/lib.rs", added_300 + base_big,
                            base_content=base_big,
                            patch_override=p_blk[0][0]["patch"],
                            additions=2000)]
        blk_cmps = {
            f"compare/{self.D_BASE}...{self.A_HEAD}": self._cmp(
                p_blk, self.D_BASE),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                n_blk, self.D_BASE),
        }
        self.assertFalse(
            self._gh(blk_cmps, p_blk, n_blk).verify_delta_base_advance(a, d))

    def test_clean_rebase_tier1_and_tier2_rejection(self):
        # Clean full rebase (`d_mb == d_base`) on `tier1_code` passes even when
        # `main` updated unrelated files such as `root-manifest.sha256` or
        # `anneal/trusted/lean/Bar.lean`.
        lib_old = self._file("exocrate/x/src/lib.rs", self._lines(40))
        lib_new = self._file("exocrate/x/src/lib.rs",
                             self._lines(40) + "fn fix() {}\n")
        cmps_t1 = {
            f"compare/{self.A_BASE}...{self.A_HEAD}": self._cmp(
                [lib_old], self.A_BASE),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                [lib_new], self.D_BASE),
            f"compare/{self.A_BASE}...{self.D_BASE}": self._cmp(
                [{"filename": self.MANIFEST},
                 {"filename": "anneal/trusted/lean/Bar.lean"}]),
        }
        a1, d1 = self._pair("tier1_code", d_mb=self.D_BASE)
        self.assertTrue(
            self._gh(cmps_t1, [lib_old], [lib_new]).verify_delta_base_advance(
                a1, d1))
        # Any Tier 2 PR (`tier2a_core_tcb` or `tier2b_cli_policy`) fails closed
        # unconditionally, even for a pure verified rebase with zero edits.
        mp_old = self._file(
            self.MANIFEST, "a\nm  F\n",
            patch_override="@@ -1,2 +1,2 @@\n a\n-o  F\n+m  F",
            additions=1, deletions=1)
        mp_same = self._file(
            self.MANIFEST, "b\nm  F\n",
            patch_override="@@ -1,2 +1,2 @@\n b\n-o  F\n+m  F",
            additions=1, deletions=1)
        foo_old = self._file("anneal/trusted/lean/Foo.lean", self._lines(50),
                             additions=50)
        cmps_t2 = {
            f"compare/{self.A_BASE}...{self.A_HEAD}": self._cmp(
                [foo_old, mp_old], self.A_BASE),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                [foo_old, mp_same], self.D_BASE),
            f"compare/{self.A_BASE}...{self.D_BASE}": self._cmp(
                [{"filename": self.MANIFEST}]),
        }
        for tier in ("tier2a_core_tcb", "tier2b_cli_policy"):
            a2, d2 = self._pair(tier, d_mb=self.D_BASE)
            self.assertFalse(
                self._gh(cmps_t2, [foo_old, mp_old], [foo_old, mp_same])
                .verify_delta_base_advance(a2, d2))
            self.assertFalse(
                self._gh(cmps_t1, [lib_old], [lib_new])
                .verify_delta_base_advance(a2, d2))

    def test_protected_paths_tier_spoofing_directives_modes_and_caps(self):
        def sb(p_specs, n_specs, **kw):
            return self._gh({
                f"compare/{self.D_BASE}...{self.A_HEAD}": self._cmp(
                    p_specs, self.D_BASE),
                f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                    n_specs, self.D_BASE),
            }, p_specs, n_specs, **kw)

        same = dict(a_base=self.D_BASE, d_base=self.D_BASE,
                    a_mb=self.D_BASE, d_mb=self.D_BASE)
        a0, d0 = self._pair("tier0_docs", **same)
        a1, d1 = self._pair("tier1_code", **same)
        a2, d2 = self._pair("tier2a_core_tcb", **same)
        a2b, d2b = self._pair("tier2b_cli_policy", **same)
        s_old = self._file("exocrate/x/src/lib.rs", self._lines(40))
        s_new = self._file("exocrate/x/src/lib.rs",
                           self._lines(40) + "fn f() {}\n")
        self.assertTrue(
            sb([s_old], [s_new]).verify_delta_base_advance(a1, d1))
        # Every TCB, CI, workflow, CODEOWNERS, review-policy, skill, vendor,
        # proc-macro, githook, tooling, build/manifest/lock/pin, dot-prefixed,
        # and script/config path classifies as `tier2` and rejects delta mode
        # unconditionally (whether edited or untouched alongside a clean file).
        for bad in (
            "ci/checks.toml", ".github/CODEOWNERS",
            "anneal/ci/codex_review.py",
            "anneal/ci/run_anneal_check.sh",
            "anneal/ci/pack_omnibus_archive.sh",
            "anneal/ci/prebuild_bundled_oleans.py",
            "anneal/ci/verify_starnix_e2e.py",
            "anneal/ci/helper.py",
            "ci/check_actions.sh",
            "zerocopy/ci/check_fmt.sh",
            "anneal/docs/codex-review.md", "anneal/.gemini/styleguide.md",
            ".github/workflows/ci-core-pr.yml",
            ".github/workflows/ci-core-trusted.yml",
            "skills/commit-message/SKILL.md",
            "anneal/skills/trust-review/SKILL.md",
            "anneal/trusted/cargo-anneal/skills/anneal/SKILL.md",
            "anneal/trusted/cargo-anneal/assets/skills/spec-authoring.md",
            "AGENTS.md", "anneal/AGENTS.md", "zerocopy/AGENTS.md",
            "anneal/CLAUDE.md", "GEMINI.md", "AGENTS.override.md",
            ".vscode/settings.json", "anneal/.agents/skills.json",
            "anneal/.config/settings.toml",
            ".claude/settings.json", "anneal/.mcp.json", ".cursorrules",
            ".windsurfrules", ".clinerules", ".cargo/config.toml", ".envrc",
            ".gitattributes", ".gitignore", "rustfmt.toml", "zerocopy/clippy.toml",
            "anneal/trusted/root-manifest.sha256",
            "anneal/trusted/lean/lake-manifest.json",
            "anneal/theory/bundle-manifest.json",
            "anneal/ci/bundle-manifest.json",
            "anneal/trusted/audit/SpecPreflight.lean",
            "anneal/trusted/audit/TrustedBoundary.lean",
            "anneal/trusted/audit/library-lock.json",
            "other/dir/library-lock.json",
            "anneal/ci/miri_oracle_pin.json",
            "anneal/tests/cargo-anneal/tests/fixtures/starnix/source.json",
            "anneal/tests/testkit/Cargo.toml",
            "anneal/tests/audit/Cargo.toml",
            "anneal/tests/cargo-anneal/Cargo.toml",
            "anneal/tests/differential/Cargo.toml",
            "anneal/tests/rustc-capture/Cargo.toml",
            "anneal/tests/itree_diff/Cargo.toml",
            "exocrate/x/Cargo.toml",
            "zerocopy/Cargo.toml.std",
            "Cargo.lock", "anneal/Cargo.lock", "flake.lock",
            "zerocopy/zerocopy-derive/src/lib.rs",
            "zerocopy-derive/src/lib.rs",
            "zerocopy/proofs/01_usize_pointer_metadata/Spec.lean",
            "zerocopy/proofs/01_usize_pointer_metadata/SpecExtra.lean",
            "zerocopy/proofs/01_usize_pointer_metadata/Specs/Foo.lean",
            "zerocopy/proofs/01_usize_pointer_metadata/request.json",
            "zerocopy/proofs/01_usize_pointer_metadata/spec_sources.json",
            "anneal/correspondence/Anneal/MiniRust/Foo.lean",
            "anneal/correspondence/Anneal/MiniRustProof.lean",
            "anneal/correspondence/Anneal/MirCorrespondence/ProfileV2.lean",
            "anneal/correspondence/Anneal/MirCorrespondenceProof.lean",
            "githooks/pre-push",
            "zerocopy/cargo.sh", "cargo.sh", "zerocopy/win-cargo.bat",
            "tools/cargo-zerocopy/src/main.rs",
            "tools/generate-readme/src/main.rs",
            "tools/ui-runner/src/main.rs",
            "tools/install-cargo-show-asm.sh",
            "tools/update-expected-test-output.sh",
            "tools/doc.sh", "tools/release_notes.py", "tools/issue_hygiene.py",
            "anneal/tools/anneal-mir-eval/Cargo.toml",
            "anneal/tools/anneal-mir-eval/src/eval.rs",
            "anneal/tools/anneal-spec/src/lib.rs",
            "exocrate/x/helper.sh", "exocrate/x/helper.py",
            "exocrate/x/default.nix", "exocrate/x/config.yml",
            "anneal/trusted/lean/Trusted/MirSemantics/Boundary.lean",
            "anneal/trusted/lean/Trusted/MirSemantics.lean",
            "anneal/trusted/cargo-anneal/src/cli.rs",
            "anneal/trusted/cargo-anneal/tests/smoke.rs",
            "ci/pins/kani-pin.toml",
            "ci/pins/layout-seed.toml",
            "ci/pins/semver-baseline.toml",
            "ci/pins/rust-toolchains.toml",
            "ci/docker/anneal-arm64.Dockerfile",
            "ci/docker/anneal-tc.Dockerfile",
            "other/dir/Dockerfile",
            "other/dir/custom.Dockerfile",
            ".dockerignore",
            "tools/.dockerignore",
            "anneal/vendor/lean-miri/UPSTREAM_PIN.json",
            "anneal/vendor/lean-miri/Foo.lean",
            "vendor/foo/src/lib.rs",
            "zerocopy/vendor/unicode-ident/src/lib.rs",
            "anneal/trusted/lean/foundation-lock.json",
            "anneal/trusted/lean/lakefile.lean",
            "anneal/trusted/cargo-anneal/build.rs",
        ):
            with self.subTest(protected=bad):
                self.assertEqual(codex_review._min_path_risk_tier(bad), "tier2")
                p_b = [self._file(bad, self._lines(40))]
                n_b = [self._file(bad, self._lines(40) + "x\n")]
                for ta, td in ((a2, d2), (a2b, d2b), (a1, d1), (a0, d0)):
                    self.assertFalse(
                        sb(p_b, n_b).verify_delta_base_advance(ta, td))
                # Even an untouched protected sibling rejects the entire PR.
                self.assertFalse(
                    sb([p_b[0], s_old], [p_b[0], s_new])
                    .verify_delta_base_advance(a1, d1))
        # Positive `tier1_code` and `tier0_docs` controls.
        for ok_path, exp_tier in (
            ("zerocopy/src/lib.rs", "tier1_code"),
            ("zerocopy/proofs/01_usize_pointer_metadata/Proof.lean", "tier1_code"),
            ("anneal/theory/Anneal/Basic.lean", "tier1_code"),
            ("anneal/correspondence/Anneal/MirCorrespondence/Helper.lean", "tier1_code"),
            ("anneal/tests/audit/tests/smoke.rs", "tier1_code"),
            ("anneal/crates/exocrate/src/lib.rs", "tier1_code"),
            ("exocrate/src/lib.rs", "tier1_code"),
            ("anneal/docs/note.md", "tier0_docs"),
            ("CONTRIBUTING.md", "tier0_docs"),
        ):
            with self.subTest(ok_path=ok_path):
                self.assertEqual(
                    codex_review._min_path_risk_tier(ok_path), exp_tier
                )
        # Whole-blob fail-closed rule: an untouched sibling file with a waiver
        # does not block fixing a separate clean file, whereas ANY edit to a
        # file whose base or head blob contains a waiver, trust-tier directive,
        # or proof-escape token fails closed.
        in_untouched = self._file("exocrate/x/src/waived.rs",
                                  "#![anneal::trusted]\npub fn w() {}\n")
        self.assertTrue(sb(
            [in_untouched, s_old], [in_untouched, s_new],
        ).verify_delta_base_advance(a1, d1))
        keep_base = (
            "#[anneal::trusted]\npub fn kept(buf: [u8; 4]) {}\n"
            + self._lines(40, "// c")
        )
        p_keep = [self._file("exocrate/x/src/lib.rs",
                             keep_base + "pub fn other() -> u8 { 1 }\n")]
        n_keep = [self._file("exocrate/x/src/lib.rs",
                             keep_base + "pub fn other() -> u8 { 2 }\n")]
        self.assertFalse(
            sb(p_keep, n_keep).verify_delta_base_advance(a1, d1))
        for snippet in (
            "#[anneal::trusted]\npub fn w() {}\n",
            "#![anneal::trusted]\n",
            "#[anneal :: trusted]\npub fn w() {}\n",
            "#[::anneal::trusted]\npub fn w() {}\n",
            "#[anneal::r#trusted]\npub fn w() {}\n",
            "#[r#anneal::trusted]\npub fn w() {}\n",
            "#[r#anneal::r#trusted]\npub fn w() {}\n",
            "#![cfg_attr(all(), r#anneal::r#trusted)]\n",
            "#[cfg_attr(all(), anneal::trusted)]\npub fn w() {}\n",
            "#[\n  anneal\n  ::\n  trusted\n]\npub fn w() {}\n",
            "#[anneal /* note */ :: trusted]\npub fn w() {}\n",
            "#[anneal\u200e::trusted]\npub fn w() {}\n",
            "#[anneal\u200f::\u200etrusted]\npub fn w() {}\n",
            "#[anneal\u0085::\u2028trusted]\npub fn w() {}\n",
            "#[anneal::\u2029trusted]\npub fn w() {}\n",
            "#\u200e[anneal\u200e::trusted]\npub fn w() {}\n",
            "#!\u200e[anneal\u200f::trusted]\n",
            "#[cfg_attr(all(), r#anneal\u200e::\u200fr#trusted)]\npub fn w() {}\n",
        ):
            with self.subTest(waiver=snippet.splitlines()[0]):
                n_w = [self._file("exocrate/x/src/lib.rs",
                                  self._lines(40) + snippet)]
                self.assertFalse(
                    sb([s_old], n_w).verify_delta_base_advance(a1, d1))
        for bad_txt in (
            "#[anneal\u200e::trusted]\n",
            "--\u200eanneal-trust-tier: trusted\n",
            "sorry\n",
            "axiom foo : True\n",
            "by native_decide\n",
        ):
            self.assertFalse(sb(
                [self._file("anneal/docs/note.md", self._lines(40))],
                [self._file("anneal/docs/note.md",
                            self._lines(40) + bad_txt)],
            ).verify_delta_base_advance(a0, d0))
        # Executable (`100755`), symlink (`120000`), and gitlink (`160000`)
        # modes fail closed whether changed or unchanged.
        n_exec = [self._file("exocrate/x/src/lib.rs", self._lines(40),
                             mode="100755")]
        n_exec2 = [self._file("exocrate/x/src/lib.rs",
                              self._lines(40) + "fn f() {}\n", mode="100755")]
        n_sym = [self._file("exocrate/x/src/lib.rs", self._lines(40),
                            mode="120000")]
        n_sub = [self._file("exocrate/x/src/lib.rs", self._lines(40),
                            mode="160000", elem_type="commit")]
        self.assertEqual(s_old[0]["sha"], n_exec[0][0]["sha"])
        self.assertFalse(sb([s_old], n_exec).verify_delta_base_advance(a1, d1))
        self.assertFalse(sb(n_exec, n_exec2).verify_delta_base_advance(a1, d1))
        self.assertFalse(sb([s_old], n_sym).verify_delta_base_advance(a1, d1))
        self.assertFalse(sb([s_old], n_sub).verify_delta_base_advance(a1, d1))
        with self.assertRaises(RuntimeError):
            sb([s_old], [s_new], truncated=True).verify_delta_base_advance(
                a1, d1)
        # Exact 30% fraction cap with matching `additions`, plus 400-line and
        # 25-file caps on `tier1_code`.
        p_frac = [self._file("exocrate/x/src/lib.rs", self._lines(28))]
        n_frac_ok = [self._file(
            "exocrate/x/src/lib.rs",
            self._lines(28) + self._lines(12, "f"))]  # 12/40 = 30.0%
        n_frac_bad = [self._file(
            "exocrate/x/src/lib.rs",
            self._lines(28) + self._lines(13, "f"))]  # 13/41 = 31.7%
        self.assertEqual(n_frac_ok[0][0]["additions"], 40)
        self.assertEqual(n_frac_bad[0][0]["additions"], 41)
        self.assertTrue(
            sb(p_frac, n_frac_ok).verify_delta_base_advance(a1, d1))
        self.assertFalse(
            sb(p_frac, n_frac_bad).verify_delta_base_advance(a1, d1))
        # Generated UI-test golden outputs (`*.stderr`, `*.expected`) and
        # `bundled_theory.json` do not inflate `pr_changed_lines` for the 30%
        # cap (nor pass as generated-only PRs).
        for gen_path in (
            "zerocopy/tests/ui-stable/foo.stderr",
            "zerocopy/tests/ui-stable/foo.expected",
            "exocrate/x/bundled_theory.json",
        ):
            with self.subTest(generated=gen_path):
                gen_file = self._file(gen_path, self._lines(1500, "err"))
                code_base = self._file("exocrate/x/src/work.rs", self._lines(70))
                code_30 = self._file(
                    "exocrate/x/src/work.rs",
                    self._lines(70) + self._lines(30, "f"),  # 30/100 = 30.0%
                )
                code_35 = self._file(
                    "exocrate/x/src/work.rs",
                    self._lines(70) + self._lines(35, "f"),  # 35/105 = 33.3%
                )
                self.assertTrue(sb(
                    [gen_file, code_base], [gen_file, code_30],
                ).verify_delta_base_advance(a1, d1))
                self.assertFalse(sb(
                    [gen_file, code_base], [gen_file, code_35],
                ).verify_delta_base_advance(a1, d1))
                self.assertFalse(sb(
                    [gen_file], [gen_file],
                ).verify_delta_base_advance(a1, d1))
        big1 = self._file("exocrate/x/src/base.rs", self._lines(2000))
        f_old = self._file("exocrate/x/src/fix.rs", "a\n")
        f_400 = self._file("exocrate/x/src/fix.rs", "a\n" + self._lines(400, "x"))
        f_401 = self._file("exocrate/x/src/fix.rs", "a\n" + self._lines(401, "x"))
        self.assertTrue(
            sb([big1, f_old], [big1, f_400]).verify_delta_base_advance(a1, d1))
        self.assertFalse(
            sb([big1, f_old], [big1, f_401]).verify_delta_base_advance(a1, d1))
        o26 = ([big1]
               + [self._file(f"exocrate/x/src/m{i}.rs", "a\n")
                  for i in range(26)])
        n26 = ([big1]
               + [self._file(f"exocrate/x/src/m{i}.rs", "a\nb\n")
                  for i in range(26)])
        self.assertTrue(
            sb(o26[:26], n26[:26]).verify_delta_base_advance(a1, d1))
        self.assertFalse(sb(o26, n26).verify_delta_base_advance(a1, d1))
        # Reconcile wiring: Tier 2 stays pending unconditionally; Tier 1 uses
        # `verify_delta_base_advance`.
        revs_t2 = {1: [
            gate2_review(review_id=20, submitted_at="2026-11-23T01:00:00Z",
                         **a2b),
            gate2_review(review_id=21, submitted_at="2026-11-23T02:00:00Z",
                         **d2b),
        ]}
        revs_t1 = {1: [
            gate2_review(review_id=20, submitted_at="2026-11-23T01:00:00Z",
                         **a1),
            gate2_review(review_id=21, submitted_at="2026-11-23T02:00:00Z",
                         **d1),
        ]}
        with patch("sys.stdout", new=io.StringIO()):
            fake_t2 = FakeGitHub([pull(head=self.D_HEAD)], {1: []}, reviews=revs_t2)
            fake_t2.verify_delta_base_advance = lambda a, d: True
            self.assertEqual(reconcile(fake_t2)[self.D_HEAD].state, "pending")
            fake_t1 = FakeGitHub([pull(head=self.D_HEAD)], {1: []}, reviews=revs_t1)
            fake_t1.verify_delta_base_advance = sb(
                [big1, f_old],
                [big1, self._file("exocrate/x/src/fix.rs", "a\nb\n")],
            ).verify_delta_base_advance
            self.assertEqual(reconcile(fake_t1)[self.D_HEAD].state, "success")

    def test_whole_blob_waiver_directive_and_proof_escape_fail_closed(self):
        """Any base or head sensitive token in an edited file fails closed."""
        def sb(p_specs, n_specs):
            return self._gh({
                f"compare/{self.D_BASE}...{self.A_HEAD}": self._cmp(
                    p_specs, self.D_BASE),
                f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                    n_specs, self.D_BASE),
            }, p_specs, n_specs)

        same = dict(a_base=self.D_BASE, d_base=self.D_BASE,
                    a_mb=self.D_BASE, d_mb=self.D_BASE)
        a1, d1 = self._pair("tier1_code", **same)
        pad = self._lines(40, "// p")

        # Moving a multi-line waiver onto a different function inside a
        # non-`.rs` blob fails closed.
        non_rs_old = (
            pad
            + "#[anneal::\ntrusted]\nfn harmless() {}\n"
            + "fn critical() {}\n"
        )
        non_rs_new = (
            pad
            + "fn harmless() {}\n"
            + "#[anneal::\ntrusted]\nfn critical() {}\n"
        )
        self.assertIsNone(
            codex_review._blob_delta_lines(
                non_rs_old, non_rs_new, path="exocrate/x/src/template.txt",
            )
        )
        self.assertFalse(sb(
            [self._file("exocrate/x/src/template.txt", non_rs_old)],
            [self._file("exocrate/x/src/template.txt", non_rs_new)],
        ).verify_delta_base_advance(a1, d1))

        # Moving `}` and `pub mod live {` across an existing multi-line waived
        # function inside `#[cfg(test)] mod tests` fails closed because both
        # blobs contain the waiver token.
        cfg_move_old = (
            pad
            + "#[cfg(test)]\nmod tests {\n"
            + "    #[anneal::\n    trusted]\n"
            + "    pub fn critical() {}\n"
            + "}\npub mod live {\n    pub fn ok() {}\n}\n"
        )
        cfg_move_new = (
            pad
            + "#[cfg(test)]\nmod tests {\n}\npub mod live {\n"
            + "    #[anneal::\n    trusted]\n"
            + "    pub fn critical() {}\n"
            + "    pub fn ok() {}\n}\n"
        )
        self.assertIsNone(
            codex_review._blob_delta_lines(
                cfg_move_old, cfg_move_new, path="exocrate/x/src/lib.rs",
            )
        )
        self.assertFalse(sb(
            [self._file("exocrate/x/src/lib.rs", cfg_move_old)],
            [self._file("exocrate/x/src/lib.rs", cfg_move_new)],
        ).verify_delta_base_advance(a1, d1))

        # Whole-blob check rejects any base OR head occurrence of waivers,
        # trust-tier directives, or Lean proof-escape tokens (including
        # deleting the token in the head blob, or leaving it untouched while
        # editing another line).
        for label, path, token in (
            ("rust_waiver_comment_split", "exocrate/x/src/lib.rs",
             "#[r#anneal /* /* nested */ */ :: /* c */ r#trusted]\n"),
            ("trust_tier", "anneal/theory/Foo.lean",
             "-- anneal-trust-tier: vetted\n"),
            ("lean_sorry", "anneal/theory/Foo.lean", "theorem t : True := by sorry\n"),
            ("lean_sorryAx", "anneal/theory/Foo.lean", "def t : True := sorryAx True false\n"),
            ("lean_admit", "anneal/theory/Foo.lean", "theorem t : True := by admit\n"),
            ("lean_axiom", "anneal/theory/Foo.lean", "axiom bad : False\n"),
            ("lean_native_decide", "anneal/theory/Foo.lean", "by native_decide\n"),
            ("lean_bv_decide", "anneal/theory/Foo.lean", "by bv_decide\n"),
            ("lean_implemented_by", "anneal/theory/Foo.lean", "@[implemented_by f]\n"),
            ("lean_csimp", "anneal/theory/Foo.lean", "@[csimp]\n"),
            ("lean_extern", "anneal/theory/Foo.lean", '@[extern "c_fn"]\n'),
        ):
            with self.subTest(token=label):
                clean = self._lines(40, "// clean")
                with_tok = clean + token
                self.assertIsNone(
                    codex_review._blob_delta_lines(clean, with_tok, path=path)
                )
                self.assertIsNone(
                    codex_review._blob_delta_lines(with_tok, clean, path=path)
                )
                self.assertIsNone(
                    codex_review._blob_delta_lines(
                        with_tok, with_tok + "x\n", path=path
                    )
                )

        # Positive controls: Rust `extern "C"` without waiver/escape tokens
        # passes, clean Lean passes, and adversarial huge bracket inputs stay
        # linear-time (< 0.5s).
        rs_clean = self._lines(40, "// ok") + 'extern "C" fn f() {}\n'
        self.assertEqual(
            codex_review._blob_delta_lines(
                rs_clean, rs_clean + "fn g() {}\n", path="exocrate/x/src/lib.rs",
            ),
            1,
        )
        lean_clean = self._lines(40, "-- ok") + "theorem t : True := trivial\n"
        self.assertEqual(
            codex_review._blob_delta_lines(
                lean_clean, lean_clean + "def x := 1\n", path="anneal/theory/Ok.lean",
            ),
            1,
        )
        for label, payload in (
            ("rep_open_attr", "#[" * 40000 + "anneal::trusted"),
            ("rep_balanced_pad", "[]" * 65536 + "#[anneal::trusted]"),
        ):
            with self.subTest(redos=label):
                t0 = time.monotonic()
                self.assertIsNone(
                    codex_review._blob_delta_lines(
                        payload, payload + "\n", path="anneal/ci/template.txt",
                    )
                )
                self.assertLess(time.monotonic() - t0, 0.5)

    def test_merge_base_mismatch_same_base_drift_and_dropped_anchor_tier(self):
        prior = [self._file("exocrate/x/src/lib.rs", self._lines(40))]
        new = [self._file("exocrate/x/src/lib.rs",
                          self._lines(40) + "pub fn f() {}\n")]
        # Payload `d_mb` disagrees with GitHub's `d_actual_mb`.
        a, d = self._pair("tier1_code", d_mb=self.A_BASE)
        cmps_dmb = {
            f"compare/{self.A_BASE}...{self.A_HEAD}": self._cmp(
                prior, self.A_BASE),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                new, self.MID_BASE, "diverged"),
            f"compare/{self.A_BASE}...{self.D_BASE}": self._cmp(
                [{"filename": "anneal/theory/Other.lean"}]),
        }
        self.assertFalse(
            self._gh(cmps_dmb, prior, new).verify_delta_base_advance(a, d))
        # Anchor claims `a_mb == a_base`, but GitHub reports a different
        # `a_actual_mb`.
        cmps_amb = {
            f"compare/{self.A_BASE}...{self.A_HEAD}": self._cmp(
                prior, self.A_MB, "ahead"),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                new, self.A_BASE, "diverged"),
            f"compare/{self.A_BASE}...{self.D_BASE}": self._cmp(
                [{"filename": "anneal/theory/Other.lean"}]),
        }
        self.assertFalse(
            self._gh(cmps_amb, prior, new).verify_delta_base_advance(a, d))
        # Same-base (`d_base == a_base`) with matching
        # `d_mb == d_actual_mb != a_base` still fails closed.
        a_sb, d_sb = self._pair(
            "tier1_code", a_base=self.D_BASE, d_base=self.D_BASE,
            a_mb=self.D_BASE, d_mb=self.A_MB)
        cmps_sb = {
            f"compare/{self.D_BASE}...{self.A_HEAD}": self._cmp(
                prior, self.D_BASE, "ahead"),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                new, self.A_MB, "diverged"),
        }
        self.assertFalse(
            self._gh(cmps_sb, prior, new).verify_delta_base_advance(a_sb, d_sb))
        # Anchor's `prior_paths` includes a higher-tier file dropped in
        # `new_paths`:
        # - A dropped `tier1_code` file cannot spoof `tier0_docs` on the
        #   anchor, while `tier1_code -> tier0_docs` succeeds.
        # - A dropped protected (`tier2`) file fails closed unconditionally.
        doc_old = self._file("anneal/docs/note.md", self._lines(40))
        doc_new = self._file("anneal/docs/note.md",
                             self._lines(40) + "line\n")
        rs_added = self._file("exocrate/x/src/temp.rs", "fn t() {}\n",
                              status="added")
        cmps_drop1 = {
            f"compare/{self.D_BASE}...{self.A_HEAD}": self._cmp(
                [doc_old, rs_added], self.D_BASE, "ahead"),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                [doc_new], self.D_BASE, "ahead"),
        }
        a0, d0 = self._pair(
            "tier0_docs", a_base=self.D_BASE, d_base=self.D_BASE,
            a_mb=self.D_BASE, d_mb=self.D_BASE)
        a1_to_0, d1_to_0 = self._pair(
            "tier0_docs", a_tier="tier1_code",
            a_base=self.D_BASE, d_base=self.D_BASE,
            a_mb=self.D_BASE, d_mb=self.D_BASE)
        a0_to_1, d0_to_1 = self._pair(
            "tier1_code", a_tier="tier0_docs",
            a_base=self.D_BASE, d_base=self.D_BASE,
            a_mb=self.D_BASE, d_mb=self.D_BASE)
        self.assertFalse(
            self._gh(cmps_drop1, [doc_old, rs_added], [doc_new])
            .verify_delta_base_advance(a0, d0))
        self.assertTrue(
            self._gh(cmps_drop1, [doc_old, rs_added], [doc_new])
            .verify_delta_base_advance(a1_to_0, d1_to_0))
        self.assertFalse(
            self._gh({
                f"compare/{self.D_BASE}...{self.A_HEAD}": self._cmp(
                    [doc_old], self.D_BASE, "ahead"),
                f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                    [doc_new], self.D_BASE, "ahead"),
            }, [doc_old], [doc_new]).verify_delta_base_advance(a0_to_1, d0_to_1))
        ci_added = self._file("anneal/ci/helper.py", "x = 1\n",
                              status="added")
        prior_drop = [prior[0], ci_added]
        cmps_drop = {
            f"compare/{self.D_BASE}...{self.A_HEAD}": self._cmp(
                prior_drop, self.D_BASE, "ahead"),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                new, self.D_BASE, "ahead"),
        }
        a_spoof, d_spoof = self._pair(
            "tier1_code", a_base=self.D_BASE, d_base=self.D_BASE,
            a_mb=self.D_BASE, d_mb=self.D_BASE)
        a_t2, d_t2 = self._pair(
            "tier1_code", a_tier="tier2b_cli_policy",
            a_base=self.D_BASE, d_base=self.D_BASE,
            a_mb=self.D_BASE, d_mb=self.D_BASE)
        self.assertFalse(
            self._gh(cmps_drop, prior_drop, new).verify_delta_base_advance(
                a_spoof, d_spoof))
        self.assertFalse(
            self._gh(cmps_drop, prior_drop, new).verify_delta_base_advance(
                a_t2, d_t2))
        # `.dockerignore` (dot-prefixed) fails closed unconditionally.
        di = self._file(".dockerignore", "target/\n")
        cmps_di = {
            f"compare/{self.D_BASE}...{self.A_HEAD}": self._cmp(
                [di, doc_old], self.D_BASE, "ahead"),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                [di, doc_new], self.D_BASE, "ahead"),
        }
        a2b, d2b = self._pair(
            "tier2b_cli_policy", a_base=self.D_BASE, d_base=self.D_BASE,
            a_mb=self.D_BASE, d_mb=self.D_BASE)
        self.assertFalse(
            self._gh(cmps_di, [di, doc_old], [di, doc_new])
            .verify_delta_base_advance(a0, d0))
        self.assertFalse(
            self._gh(cmps_di, [di, doc_old], [di, doc_new])
            .verify_delta_base_advance(a2b, d2b))

    def test_new_paths_subset_guard_rejects_unseen_path_and_fails_fast(self):
        prior = [self._file("exocrate/x/src/lib.rs", self._lines(40))]
        lib_new = self._file("exocrate/x/src/lib.rs",
                             self._lines(40) + "pub fn f() {}\n")
        extra = self._file("exocrate/x/src/extra.rs", "pub fn e() {}\n",
                           status="added")
        a, d = self._pair("tier1_code")
        base_cmp = self._cmp([{"filename": "anneal/theory/Other.lean"}])
        cmps_ok = {
            f"compare/{self.A_BASE}...{self.A_HEAD}": self._cmp(
                prior, self.A_BASE),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                [lib_new], self.A_BASE, "diverged"),
            f"compare/{self.A_BASE}...{self.D_BASE}": base_cmp,
        }
        self.assertTrue(
            self._gh(cmps_ok, prior, [lib_new]).verify_delta_base_advance(a, d))
        # Introducing a path outside `prior_paths` across a base advance must
        # fail closed at `new_paths <= prior_paths` before fetching base-drift
        # comparisons or recursive trees.
        new_extra = [lib_new, extra]
        cmps_extra = {
            f"compare/{self.A_BASE}...{self.A_HEAD}": self._cmp(
                prior, self.A_BASE),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                new_extra, self.A_BASE, "diverged"),
            f"compare/{self.A_BASE}...{self.D_BASE}": base_cmp,
        }
        calls = []
        self.assertFalse(
            self._gh(cmps_extra, prior, new_extra, calls=calls)
            .verify_delta_base_advance(a, d))
        self.assertEqual(calls, [
            f"compare/{self.A_BASE}...{self.A_HEAD}",
            f"compare/{self.D_BASE}...{self.D_HEAD}",
        ])
        # Same-base delta introducing an unseen path also fails closed before
        # fetching git trees.
        a_sb, d_sb = self._pair(
            "tier1_code", a_base=self.D_BASE, d_base=self.D_BASE,
            a_mb=self.D_BASE, d_mb=self.D_BASE)
        cmps_sb = {
            f"compare/{self.D_BASE}...{self.A_HEAD}": self._cmp(
                prior, self.D_BASE),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                new_extra, self.D_BASE),
        }
        calls_sb = []
        self.assertFalse(
            self._gh(cmps_sb, prior, new_extra, calls=calls_sb)
            .verify_delta_base_advance(a_sb, d_sb))
        self.assertEqual(calls_sb, [
            f"compare/{self.D_BASE}...{self.A_HEAD}",
            f"compare/{self.D_BASE}...{self.D_HEAD}",
        ])
        # A new `previous_filename` outside `prior_paths` keeps
        # `set(new_by_name) == set(prior_by_name)` yet still fails closed at
        # `new_paths <= prior_paths` before base-advance or tree fetches.
        renamed_new = [self._file(
            "exocrate/x/src/lib.rs", self._lines(40) + "pub fn f() {}\n",
            status="renamed", previous_filename="exocrate/x/src/prev.rs",
        )]
        cmps_prev = {
            f"compare/{self.A_BASE}...{self.A_HEAD}": self._cmp(
                prior, self.A_BASE),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                renamed_new, self.A_BASE, "diverged"),
            f"compare/{self.A_BASE}...{self.D_BASE}": base_cmp,
        }
        calls_prev = []
        self.assertFalse(
            self._gh(cmps_prev, prior, renamed_new, calls=calls_prev)
            .verify_delta_base_advance(a, d))
        self.assertEqual(calls_prev, [
            f"compare/{self.A_BASE}...{self.A_HEAD}",
            f"compare/{self.D_BASE}...{self.D_HEAD}",
        ])

    def test_new_by_name_subset_guard_rejects_unlisted_filename(self):
        # When `prior` renames `old.rs -> renamed.rs`, `old.rs` is in
        # `prior_paths` (via `previous_filename`) but NOT in `prior_by_name`.
        # Adding an `old.rs` entry in `new_files` passes
        # `new_paths <= prior_paths`, isolating
        # `set(new_by_name) <= set(prior_by_name)`.
        lib_old = self._file("exocrate/x/src/lib.rs", self._lines(40))
        lib_new = self._file("exocrate/x/src/lib.rs",
                             self._lines(40) + "pub fn f() {}\n")
        renamed = self._file(
            "exocrate/x/src/renamed.rs", self._lines(10, "r"),
            status="renamed", previous_filename="exocrate/x/src/old.rs",
        )
        old_removed = self._file(
            "exocrate/x/src/old.rs", "", base_content=self._lines(10, "o"),
            status="removed",
        )
        prior = [lib_old, renamed]
        new_ok = [lib_new, renamed]
        new_extra_name = [lib_new, renamed, old_removed]

        a_sb, d_sb = self._pair(
            "tier1_code", a_base=self.D_BASE, d_base=self.D_BASE,
            a_mb=self.D_BASE, d_mb=self.D_BASE)
        cmps_ok = {
            f"compare/{self.D_BASE}...{self.A_HEAD}": self._cmp(
                prior, self.D_BASE),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                new_ok, self.D_BASE),
        }
        self.assertTrue(
            self._gh(cmps_ok, prior, new_ok)
            .verify_delta_base_advance(a_sb, d_sb))
        cmps_bad = {
            f"compare/{self.D_BASE}...{self.A_HEAD}": self._cmp(
                prior, self.D_BASE),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                new_extra_name, self.D_BASE),
        }
        calls_sb = []
        self.assertFalse(
            self._gh(cmps_bad, prior, new_extra_name, calls=calls_sb)
            .verify_delta_base_advance(a_sb, d_sb))
        self.assertEqual(calls_sb, [
            f"compare/{self.D_BASE}...{self.A_HEAD}",
            f"compare/{self.D_BASE}...{self.D_HEAD}",
        ])
        # Same `new_by_name` violation across a base advance also fails closed
        # before fetching recursive git trees.
        a, d = self._pair("tier1_code")
        base_cmp = self._cmp([{"filename": "anneal/theory/Other.lean"}])
        cmps_adv_ok = {
            f"compare/{self.A_BASE}...{self.A_HEAD}": self._cmp(
                prior, self.A_BASE),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                new_ok, self.A_BASE, "diverged"),
            f"compare/{self.A_BASE}...{self.D_BASE}": base_cmp,
        }
        self.assertTrue(
            self._gh(cmps_adv_ok, prior, new_ok)
            .verify_delta_base_advance(a, d))
        cmps_adv_bad = {
            f"compare/{self.A_BASE}...{self.A_HEAD}": self._cmp(
                prior, self.A_BASE),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                new_extra_name, self.A_BASE, "diverged"),
            f"compare/{self.A_BASE}...{self.D_BASE}": base_cmp,
        }
        calls_adv = []
        self.assertFalse(
            self._gh(cmps_adv_bad, prior, new_extra_name, calls=calls_adv)
            .verify_delta_base_advance(a, d))
        self.assertNotIn(f"git/trees/{OTHER_TREE}?recursive=1", calls_adv)
        self.assertNotIn(f"git/trees/{TREE}?recursive=1", calls_adv)
        # Duplicate filename entries in `prior_files` or `new_files` also fail
        # closed.
        for label, p_dup, n_dup in (
            ("dup_prior", [lib_old, lib_old], [lib_new]),
            ("dup_new", [lib_old], [lib_new, lib_new]),
        ):
            with self.subTest(dup=label):
                cmps_dup = {
                    f"compare/{self.D_BASE}...{self.A_HEAD}": self._cmp(
                        p_dup, self.D_BASE),
                    f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                        n_dup, self.D_BASE),
                }
                self.assertFalse(
                    self._gh(cmps_dup, [lib_old], [lib_new])
                    .verify_delta_base_advance(a_sb, d_sb))

    def test_ci_policy_single_source_of_truth_and_fail_closed_fallback(self):
        """Derive CI/CODEOWNERS rules dynamically and fail closed on errors."""
        # Live repo CODEOWNERS and `ci/checks.toml` classifications.
        self.assertEqual(
            codex_review._min_path_risk_tier(
                "zerocopy/proofs/01_usize_pointer_metadata/Spec.lean",
            ),
            "tier2",
        )
        self.assertEqual(
            codex_review._min_path_risk_tier(
                "zerocopy/proofs/01_usize_pointer_metadata/Proof.lean",
            ),
            "tier1_code",
        )
        self.assertEqual(
            codex_review._min_path_risk_tier(
                "anneal/correspondence/Anneal/MiniRust/Foo.lean",
            ),
            "tier2",
        )
        for cache_lock in (
            "anneal/tools/anneal-spec/Cargo.lock",
            "anneal/tools/anneal-scaffold/Cargo.lock",
            "anneal/tools/anneal-cpp/Cargo.lock",
            "anneal/crates/exocrate/Cargo.lock",
            "anneal/tools/anneal-mir-eval/Cargo.lock",
        ):
            with self.subTest(cache_lock=cache_lock):
                self.assertEqual(
                    codex_review._min_path_risk_tier(cache_lock), "tier2",
                )

        # Synthetic repo root proves dynamic derivation without code changes
        # (including non-dot paths that static rules do not otherwise match).
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "ci").mkdir()
            (root / ".github").mkdir()
            valid_toml = (
                "schema_version = 1\n"
                "[tcb]\n"
                'extra_executable_paths = ["custom/exec/*.rs"]\n'
                "[tcb.caller]\n"
                'caller_workflows = ["custom/workflows/custom-gate.txt"]\n'
                "[pins.custom]\n"
                'path = "custom/pins/my-pin.json"\n'
                "[images.custom-img]\n"
                'dockerfile = "custom/docker/img.txt"\n'
                "context = [\n"
                '  { kind = "glob", include = ["custom/img-in/**"] },\n'
                "]\n"
                'pins = ["custom"]\n'
                "[caches.custom-cache]\n"
                'cargo_locked = { workspace = "custom/ws/Cargo.toml" }\n'
            )
            valid_codeowners = (
                "# rules\n"
                "/custom/owned/** @owner\n"
                "custom-unanchored.cfg @owner\n"
            )
            (root / "ci" / "checks.toml").write_text(valid_toml, encoding="utf-8")
            (root / ".github" / "CODEOWNERS").write_text(
                valid_codeowners, encoding="utf-8"
            )
            codex_review._load_ci_policy_rules_cached.cache_clear()
            try:
                with patch.object(codex_review, "_REPO_ROOT", root):
                    for path in (
                        "custom/workflows/custom-gate.txt",
                        "custom/exec/run.rs",
                        "custom/pins/my-pin.json",
                        "custom/docker/img.txt",
                        "custom/img-in/sub/data.json",
                        "custom/ws/Cargo.toml",
                        "custom/ws/Cargo.lock",
                        "custom/owned/a/b.rs",
                        "deep/nested/custom-unanchored.cfg",
                    ):
                        with self.subTest(dynamic_path=path):
                            self.assertEqual(
                                codex_review._min_path_risk_tier(path),
                                "tier2",
                            )
            finally:
                codex_review._load_ci_policy_rules_cached.cache_clear()

        # Fail-closed fallback on missing/unparseable `ci/checks.toml` or
        # `.github/CODEOWNERS`.
        bad_configs = (
            ("missing_both", None, None),
            ("missing_codeowners", valid_toml, None),
            ("missing_checks", None, valid_codeowners),
            ("bad_toml", "[tcb\nbroken", valid_codeowners),
            ("bad_schema_ver", valid_toml.replace("schema_version = 1", "schema_version = 2"), valid_codeowners),
            ("unknown_ctx_kind", valid_toml.replace('kind = "glob"', 'kind = "cargo_workspace"'), valid_codeowners),
            ("unknown_pin_ref", valid_toml.replace('pins = ["custom"]', 'pins = ["missing"]'), valid_codeowners),
            ("empty_codeowners", valid_toml, "# only comments\n"),
            ("negated_codeowners", valid_toml, "!/foo/** @owner\n"),
            ("charclass_codeowners", valid_toml, "/foo/[a-z].rs @owner\n"),
            ("backslash_codeowners", valid_toml, r"/foo\ bar.rs @owner" + "\n"),
        )
        same = dict(a_base=self.D_BASE, d_base=self.D_BASE,
                    a_mb=self.D_BASE, d_mb=self.D_BASE)
        a1, d1 = self._pair("tier1_code", **same)
        s_old = self._file("exocrate/x/src/lib.rs", self._lines(40))
        s_new = self._file("exocrate/x/src/lib.rs", self._lines(40) + "fn f() {}\n")
        for label, toml_txt, co_txt in bad_configs:
            with self.subTest(bad_config=label):
                with tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    if toml_txt is not None:
                        (root / "ci").mkdir()
                        (root / "ci" / "checks.toml").write_text(
                            toml_txt, encoding="utf-8"
                        )
                    if co_txt is not None:
                        (root / ".github").mkdir()
                        (root / ".github" / "CODEOWNERS").write_text(
                            co_txt, encoding="utf-8"
                        )
                    codex_review._load_ci_policy_rules_cached.cache_clear()
                    try:
                        with patch.object(codex_review, "_REPO_ROOT", root):
                            self.assertIsNone(codex_review._get_ci_policy_rules())
                            self.assertEqual(
                                codex_review._min_path_risk_tier(
                                    "anneal/docs/note.md",
                                ),
                                "tier2",
                            )
                            self.assertFalse(
                                self._gh({
                                    f"compare/{self.D_BASE}...{self.A_HEAD}":
                                        self._cmp([s_old], self.D_BASE),
                                    f"compare/{self.D_BASE}...{self.D_HEAD}":
                                        self._cmp([s_new], self.D_BASE),
                                }, [s_old], [s_new]).verify_delta_base_advance(
                                    a1, d1
                                )
                            )
                    finally:
                        codex_review._load_ci_policy_rules_cached.cache_clear()

    def test_tier2_and_codeowners_rejected_even_on_pure_rebase(self):
        """Reject all Tier 2 / CODEOWNERS / TCB / CI PRs, even pure rebases."""
        same = dict(a_base=self.D_BASE, d_base=self.D_BASE,
                    a_mb=self.D_BASE, d_mb=self.D_BASE)
        a1, d1 = self._pair("tier1_code", **same)
        a2, d2 = self._pair("tier2a_core_tcb", **same)
        a2b, d2b = self._pair("tier2b_cli_policy", **same)
        a1_adv, d1_adv = self._pair("tier1_code", d_mb=self.D_BASE)
        a2_adv, d2_adv = self._pair("tier2a_core_tcb", d_mb=self.D_BASE)
        for path in (
            "anneal/trusted/lean/Trusted/MirSemantics/Boundary.lean",
            "anneal/trusted/correspondence/Trusted/Correspondence.lean",
            "anneal/trusted/rustc-capture/src/lib.rs",
            "anneal/trusted/cargo-anneal/src/cli.rs",
            "zerocopy/zerocopy-derive/src/lib.rs",
            "zerocopy/proofs/01_usize_pointer_metadata/Spec.lean",
            "anneal/correspondence/Anneal/MiniRust/Foo.lean",
            "anneal/ci/run_anneal_check.sh",
            "anneal/ci/pack_omnibus_archive.sh",
            "anneal/ci/prebuild_bundled_oleans.py",
            "githooks/pre-push",
            "tools/doc.sh",
        ):
            with self.subTest(rejected_path=path):
                p_f = [self._file(path, self._lines(40))]
                n_f = [self._file(path, self._lines(40) + "-- edit\n")]
                gh = self._gh({
                    f"compare/{self.D_BASE}...{self.A_HEAD}": self._cmp(
                        p_f, self.D_BASE),
                    f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                        n_f, self.D_BASE),
                }, p_f, n_f)
                self.assertFalse(gh.verify_delta_base_advance(a1, d1))
                self.assertFalse(gh.verify_delta_base_advance(a2, d2))
                self.assertFalse(gh.verify_delta_base_advance(a2b, d2b))
                gh_adv = self._gh({
                    f"compare/{self.A_BASE}...{self.A_HEAD}": self._cmp(
                        p_f, self.A_BASE),
                    f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                        p_f, self.D_BASE),
                    f"compare/{self.A_BASE}...{self.D_BASE}": self._cmp(
                        [{"filename": "anneal/theory/Other.lean"}]),
                }, p_f, p_f)
                self.assertFalse(gh_adv.verify_delta_base_advance(a1_adv, d1_adv))
                self.assertFalse(gh_adv.verify_delta_base_advance(a2_adv, d2_adv))

    def test_delta_fail_closed_caps_status_tree_consistency_and_same_base_reconcile(self):
        def sb(p_specs, n_specs, **kw):
            return self._gh({
                f"compare/{self.D_BASE}...{self.A_HEAD}": self._cmp(
                    p_specs, self.D_BASE),
                f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                    n_specs, self.D_BASE),
            }, p_specs, n_specs, **kw)

        same = dict(a_base=self.D_BASE, d_base=self.D_BASE,
                    a_mb=self.D_BASE, d_mb=self.D_BASE)
        a1, d1 = self._pair("tier1_code", **same)
        a2b, d2b = self._pair("tier2b_cli_policy", **same)

        # 1. Same-base Tier 1 reconcile wiring: `reconcile()` MUST invoke
        # `verify_delta_base_advance` even on same-base Tier 1 deltas, failing
        # closed to `pending` on False or verifier exception.
        revs1 = {1: [
            gate2_review(review_id=20, submitted_at="2026-11-23T01:00:00Z",
                         **a1),
            gate2_review(review_id=21, submitted_at="2026-11-23T02:00:00Z",
                         **d1),
        ]}
        with patch("sys.stdout", new=io.StringIO()):
            fake_rej = FakeGitHub([pull(head=self.D_HEAD)], {1: []}, reviews=revs1)
            fake_rej.verify_delta_base_advance = lambda a, d: False
            self.assertEqual(reconcile(fake_rej)[self.D_HEAD].state, "pending")
            fake_err = FakeGitHub([pull(head=self.D_HEAD)], {1: []}, reviews=revs1)

            def _raise(a, d):
                raise RuntimeError("truncated tree")

            fake_err.verify_delta_base_advance = _raise
            self.assertEqual(reconcile(fake_err)[self.D_HEAD].state, "pending")
            fake_ok = FakeGitHub([pull(head=self.D_HEAD)], {1: []}, reviews=revs1)
            fake_ok.verify_delta_base_advance = lambda a, d: True
            self.assertEqual(reconcile(fake_ok)[self.D_HEAD].state, "success")

        # 2. 300-file (`MAX_API_FILES`) truncation caps on compare lists.
        many_prior = [
            self._file(f"exocrate/x/src/f{i}.rs", self._lines(5))
            for i in range(codex_review.MAX_API_FILES - 1)
        ] + [self._file("exocrate/x/src/f299.rs", "a\n", status="added")]
        one_new = [self._file("exocrate/x/src/f0.rs", self._lines(5) + "x\n")]
        many_new = [one_new[0], *many_prior[1:]]
        many_new_299 = [one_new[0], *many_prior[1:-1]]
        for label, p_list, n_list in (
            ("prior_300_new_299_reverted_add", many_prior, many_new_299),
            ("prior_300_new_300", many_prior, many_new),
            ("prior_299_new_300_dup", many_prior[:299], [one_new[0], *many_new[:299]]),
        ):
            with self.subTest(file_cap=label):
                calls = []
                self.assertFalse(
                    sb(p_list, n_list, calls=calls)
                    .verify_delta_base_advance(a1, d1)
                )
                self.assertEqual(len(calls), 2)
        # Also verify `len(new_files) >= MAX_API_FILES` fails fast across a
        # base advance before fetching `compare(a_base, d_base)`.
        a_adv, d_adv = self._pair("tier1_code")
        calls_adv_300 = []
        self.assertFalse(self._gh({
            f"compare/{self.A_BASE}...{self.A_HEAD}": self._cmp(
                many_prior[:299], self.A_BASE),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                [one_new[0], *many_new[:299]], self.A_BASE, "diverged"),
            f"compare/{self.A_BASE}...{self.D_BASE}": self._cmp(
                [{"filename": "anneal/theory/Other.lean"}]),
        }, many_prior[:299], many_new_299, calls=calls_adv_300).verify_delta_base_advance(
            a_adv, d_adv
        ))
        self.assertEqual(len(calls_adv_300), 2)

        # 3. Status, rename-source, and presence equality checks.
        lib_base = self._lines(40)
        lib_v1 = self._file("exocrate/x/src/lib.rs", lib_base, status="added")
        lib_v2_mod = self._file(
            "exocrate/x/src/lib.rs", lib_base + "fn f() {}\n", status="modified",
        )
        self.assertFalse(
            sb([lib_v1], [lib_v2_mod]).verify_delta_base_advance(a1, d1)
        )
        lib_mod = self._file("exocrate/x/src/lib.rs", lib_base, status="modified")
        lib_rem = self._file(
            "exocrate/x/src/lib.rs", "", base_content=lib_base, status="removed",
        )
        self.assertFalse(
            sb([lib_mod], [lib_rem]).verify_delta_base_advance(a1, d1)
        )
        self.assertFalse(
            sb([lib_rem], [lib_v1]).verify_delta_base_advance(a1, d1)
        )
        # Rename source changes from `old_a.rs` to `old_b.rs` (where `old_b.rs`
        # is already in `prior_paths` so `new_paths <= prior_paths` passes).
        ren_a = self._file(
            "exocrate/x/src/target.rs", self._lines(40),
            status="renamed", previous_filename="exocrate/x/src/old_a.rs",
        )
        old_b_rem = self._file(
            "exocrate/x/src/old_b.rs", "", base_content="a\n", status="removed",
        )
        ren_b = self._file(
            "exocrate/x/src/target.rs", self._lines(40) + "fn g() {}\n",
            status="renamed", previous_filename="exocrate/x/src/old_b.rs",
        )
        self.assertFalse(sb(
            [ren_a, old_b_rem], [ren_b, old_b_rem],
        ).verify_delta_base_advance(a1, d1))

        # 4. Anchor/delta compare status checks (`a_status != "ahead"`,
        # `d_status not in ("ahead", "diverged")`).
        s_old = self._file("exocrate/x/src/lib.rs", lib_base)
        s_new = self._file("exocrate/x/src/lib.rs", lib_base + "fn f() {}\n")
        for bad_a_st in ("diverged", "behind", "identical"):
            cmps_bad_a = {
                f"compare/{self.D_BASE}...{self.A_HEAD}": self._cmp(
                    [s_old], self.D_BASE, status=bad_a_st),
                f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                    [s_new], self.D_BASE, status="ahead"),
            }
            self.assertFalse(
                self._gh(cmps_bad_a, [s_old], [s_new])
                .verify_delta_base_advance(a1, d1)
            )
        for bad_d_st in ("behind", "identical"):
            cmps_bad_d = {
                f"compare/{self.D_BASE}...{self.A_HEAD}": self._cmp(
                    [s_old], self.D_BASE, status="ahead"),
                f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                    [s_new], self.D_BASE, status=bad_d_st),
            }
            self.assertFalse(
                self._gh(cmps_bad_d, [s_old], [s_new])
                .verify_delta_base_advance(a1, d1)
            )

        # 5. Tree/compare SHA and presence cross-checks.
        bad_old_sha = self._file(
            "exocrate/x/src/lib.rs", lib_base, sha_override="9" * 40,
        )
        self.assertFalse(self._gh({
            f"compare/{self.D_BASE}...{self.A_HEAD}": self._cmp(
                [bad_old_sha], self.D_BASE),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                [s_new], self.D_BASE),
        }, [s_old], [s_new]).verify_delta_base_advance(a1, d1))
        bad_new_sha = self._file(
            "exocrate/x/src/lib.rs", lib_base + "fn f() {}\n",
            sha_override="8" * 40,
        )
        self.assertFalse(self._gh({
            f"compare/{self.D_BASE}...{self.A_HEAD}": self._cmp(
                [s_old], self.D_BASE),
            f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                [bad_new_sha], self.D_BASE),
        }, [s_old], [s_new]).verify_delta_base_advance(a1, d1))
        # Removed file still present in tree fails closed (including when both
        # trees still contain the allegedly removed path).
        del_rem = self._file(
            "exocrate/x/src/deleted.rs", "", base_content="a\n",
            status="removed",
        )
        ghost_del = [{"path": "exocrate/x/src/deleted.rs",
                      "mode": "100644", "type": "blob", "sha": "7" * 40}]
        self.assertFalse(sb(
            [del_rem, s_old], [del_rem, s_new], extra_a_tree=ghost_del,
        ).verify_delta_base_advance(a1, d1))
        self.assertFalse(sb(
            [del_rem, s_old], [del_rem, s_new], extra_d_tree=ghost_del,
        ).verify_delta_base_advance(a1, d1))
        self.assertFalse(sb(
            [del_rem, s_old], [del_rem, s_new],
            extra_a_tree=ghost_del, extra_d_tree=ghost_del,
        ).verify_delta_base_advance(a1, d1))
        # Rename source still present in tree fails closed.
        self.assertFalse(sb(
            [ren_a, s_old], [ren_a, s_new],
            extra_a_tree=[{"path": "exocrate/x/src/old_a.rs", "mode": "100644",
                           "type": "blob", "sha": "7" * 40}],
        ).verify_delta_base_advance(a1, d1))
        self.assertFalse(sb(
            [ren_a, s_old], [ren_a, s_new],
            extra_d_tree=[{"path": "exocrate/x/src/old_a.rs", "mode": "100644",
                           "type": "blob", "sha": "7" * 40}],
        ).verify_delta_base_advance(a1, d1))

        # 6. Same-mode untouched non-regular files (symlink / gitlink) fail.
        sym = self._file("exocrate/x/src/link", "target", mode="120000")
        sub = self._file(
            "exocrate/x/src/sub", "x", mode="160000", elem_type="commit",
        )
        self.assertFalse(
            sb([sym, s_old], [sym, s_new]).verify_delta_base_advance(a1, d1)
        )
        self.assertFalse(
            sb([sub, s_old], [sub, s_new]).verify_delta_base_advance(a1, d1)
        )

        # 7. Protected rename source (`old_prev`) fails closed before trees.
        for prev_forb in ("ci/checks.toml", "anneal/ci/codex_review.py"):
            with self.subTest(prev_forb=prev_forb):
                forb_ren_old = self._file(
                    "anneal/docs/moved.md", self._lines(40),
                    status="renamed", previous_filename=prev_forb,
                )
                forb_ren_new = self._file(
                    "anneal/docs/moved.md", self._lines(40) + "fix\n",
                    status="renamed", previous_filename=prev_forb,
                )
                calls_ren = []
                self.assertFalse(sb(
                    [forb_ren_old], [forb_ren_new], calls=calls_ren,
                ).verify_delta_base_advance(a1, d1))
                self.assertEqual(len(calls_ren), 2)
                self.assertFalse(sb(
                    [forb_ren_old], [forb_ren_new],
                ).verify_delta_base_advance(a2b, d2b))

        # 8. Blob byte size, line count, and SequenceMatcher work caps.
        big_sha = "f" * 40
        big_b64 = base64.b64encode(
            b"a" * (codex_review.DELTA_MAX_BLOB_BYTES + 1)
        ).decode("ascii")
        gh_big = self._gh({}, [], [], extra_blobs={
            big_sha: {"sha": big_sha, "encoding": "base64", "content": big_b64}
        })
        with self.assertRaises(ValueError):
            gh_big.blob_text(big_sha)
        bad_utf8_sha = "e" * 40
        gh_utf8 = self._gh({}, [], [], extra_blobs={
            bad_utf8_sha: {
                "sha": bad_utf8_sha, "encoding": "base64",
                "content": base64.b64encode(b"\xff\xfe").decode("ascii"),
            }
        })
        with self.assertRaises(ValueError):
            gh_utf8.blob_text(bad_utf8_sha)
        too_many = ["a\n"] * (codex_review.DELTA_MAX_BLOB_LINES + 1)
        self.assertIsNone(codex_review._sequence_delta_lines(too_many, too_many))
        # 3200 * 3200 = 10,240,000 > DELTA_MAX_MATCHER_WORK (10,000,000) with
        # equal lengths (abs diff = 0 <= DELTA_MAX_FIX_LINES).
        work_a = [f"a{i}\n" for i in range(3200)]
        work_b = [f"b{i}\n" for i in range(3200)]
        self.assertIsNone(codex_review._sequence_delta_lines(work_a, work_b))

    def test_ci_policy_config_drift_and_pr_edits_fail_closed(self):
        """Reject deltas when policy configs are in the PR or differ in trees."""
        def sb(p_specs, n_specs, **kw):
            return self._gh({
                f"compare/{self.D_BASE}...{self.A_HEAD}": self._cmp(
                    p_specs, self.D_BASE),
                f"compare/{self.D_BASE}...{self.D_HEAD}": self._cmp(
                    n_specs, self.D_BASE),
            }, p_specs, n_specs, **kw)

        same = dict(a_base=self.D_BASE, d_base=self.D_BASE,
                    a_mb=self.D_BASE, d_mb=self.D_BASE)
        a1, d1 = self._pair("tier1_code", **same)
        a2b, d2b = self._pair("tier2b_cli_policy", **same)
        a2a, d2a = self._pair("tier2a_core_tcb", **same)
        s_old = self._file("exocrate/x/src/lib.rs", self._lines(40))
        s_new = self._file("exocrate/x/src/lib.rs", self._lines(40) + "fn f() {}\n")
        # Control: matching `ci/checks.toml` & `.github/CODEOWNERS` in both
        # trees passes at `tier1_code`.
        self.assertTrue(
            sb([s_old], [s_new]).verify_delta_base_advance(a1, d1)
        )

        # 1. Round 1 edits, adds, deletes, or renames `ci/checks.toml` or
        # `.github/CODEOWNERS`, and round 2 leaves the config untouched while
        # fixing a sibling file: fails closed fast even when `a_tree`/`d_tree`
        # bytes match `_REPO_ROOT`.
        local_texts = {
            cfg: (codex_review._REPO_ROOT / cfg).read_text(encoding="utf-8")
            for cfg in ("ci/checks.toml", ".github/CODEOWNERS")
        }
        for cfg in ("ci/checks.toml", ".github/CODEOWNERS"):
            for label, cfg_spec in (
                ("modified_diff_bytes",
                 self._file(cfg, local_texts[cfg] + "\n# r1 edit\n")),
                ("modified_matching_local_bytes",
                 self._file(cfg, local_texts[cfg], base_content="# old\n")),
                ("added",
                 self._file(cfg, local_texts[cfg], status="added")),
                ("removed",
                 self._file(cfg, "", base_content=local_texts[cfg],
                            status="removed")),
                ("renamed_to",
                 self._file(cfg, local_texts[cfg], status="renamed",
                            previous_filename="anneal/docs/old_cfg.txt")),
                ("renamed_from",
                 self._file("anneal/docs/moved_cfg.txt", local_texts[cfg],
                            status="renamed", previous_filename=cfg)),
            ):
                with self.subTest(pr_cfg=cfg, kind=label):
                    calls = []
                    self.assertFalse(
                        sb([cfg_spec, s_old], [cfg_spec, s_new],
                           calls=calls).verify_delta_base_advance(a1, d1)
                    )
                    self.assertEqual(len(calls), 2)
                    self.assertFalse(
                        sb([cfg_spec, s_old], [cfg_spec, s_new])
                        .verify_delta_base_advance(a2b, d2b)
                    )
                    self.assertFalse(
                        sb([cfg_spec, s_old], [cfg_spec, s_new])
                        .verify_delta_base_advance(a2a, d2a)
                    )

        # 2. Neither config is in `all_pr_paths` (e.g. stacked base branch or
        # evaluator checkout drift), but `a_tree` and/or `d_tree` has modified,
        # deleted/missing, or non-`100644`-blob `ci/checks.toml` or
        # `.github/CODEOWNERS`: fails closed in every combination.
        rules = codex_review._get_ci_policy_rules()
        self.assertIsNotNone(rules)
        local_shas = dict(rules.config_blob_shas)
        for cfg in ("ci/checks.toml", ".github/CODEOWNERS"):
            bad_sha = self._blob_sha(local_texts[cfg] + "\n# drifted\n")
            self.assertNotEqual(bad_sha, local_shas[cfg])
            mod_item = {"path": cfg, "mode": "100644", "type": "blob",
                        "sha": bad_sha}
            exec_item = {"path": cfg, "mode": "100755", "type": "blob",
                         "sha": local_shas[cfg]}
            sym_item = {"path": cfg, "mode": "120000", "type": "blob",
                        "sha": local_shas[cfg]}
            for label, kw in (
                ("a_modified", dict(extra_a_tree=(mod_item,))),
                ("d_modified", dict(extra_d_tree=(mod_item,))),
                ("both_modified", dict(extra_a_tree=(mod_item,),
                                       extra_d_tree=(mod_item,))),
                ("a_deleted", dict(omit_a_policy=(cfg,))),
                ("d_deleted", dict(omit_d_policy=(cfg,))),
                ("both_deleted", dict(omit_a_policy=(cfg,),
                                      omit_d_policy=(cfg,))),
                ("a_exec_mode", dict(extra_a_tree=(exec_item,))),
                ("d_exec_mode", dict(extra_d_tree=(exec_item,))),
                ("a_symlink", dict(extra_a_tree=(sym_item,))),
                ("d_symlink", dict(extra_d_tree=(sym_item,))),
            ):
                with self.subTest(tree_cfg=cfg, drift=label):
                    self.assertFalse(
                        sb([s_old], [s_new], **kw)
                        .verify_delta_base_advance(a1, d1)
                    )
