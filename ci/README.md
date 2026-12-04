<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# CI Architecture (`ci-core`)

`google/zerocopy` runs its CI check graph through the externalized, SHA-pinned
`ci-core` engine configured by [`checks.toml`](checks.toml).

## Layout

- [`checks.toml`](checks.toml): Declarative repository identity, consumer TCB
  rules, data pins, content-addressed OCI toolchain images, cache slots, and
  check matrix definitions.
- `ci/pins/`: Flat TOML data-pin manifests (`rust-toolchains.toml`,
  `kani-pin.toml`, `semver-baseline.toml`, `layout-seed.toml`,
  `anneal-pin.toml`) kept in lockstep with `zerocopy/Cargo.toml` and
  `ci/docker/zc-*.Dockerfile` by
  [`ci/scripts/check_toolchains_sync.py`](scripts/check_toolchains_sync.py).
- `ci/docker/`: Digest-pinned OCI Dockerfiles (`zc-stable-msrv`, `zc-build-rs`
  for `modern` and `legacy` feature-detection tiers, `zc-nightly`, `zc-kani`,
  `zc-anneal`) built into content-addressed GHCR images.
- `ci/scripts/`: Offline check adapters (including `run_zc_anneal.sh` and
  `anneal_pin.py` for verifying `zerocopy/proofs/` against the pinned Anneal
  release) that execute over read-only `/work` mounts with writable `/scratch`
  and `/outputs`.
- `.github/workflows/ci-core-pr.yml` and
  `.github/workflows/ci-core-trusted.yml`: Thin, SHA-pinned caller workflows
  that report the required `ci-core / gate` check, paired with
  `.github/workflows/ci-review-signal.yml`,
  `.github/workflows/ci-review-rerun.yml`, and `.github/CODEOWNERS`.
- `.github/workflows/roll-anneal-pin.yml`: Weekly workflow that checks for a
  newer published `google/anneal` release, verifies `zerocopy/proofs/` against
  it in a read-only job, and opens a pull request updating
  `ci/pins/anneal-pin.toml`.
- `.github/workflows/anneal-head-canary.yml`: Daily non-blocking, strictly
  read-only canary that verifies `zerocopy/proofs/` against
  `google/anneal@main` and uploads an `anneal_head_canary.v1` JSON status
  artifact without writing to the repository.

`[tcb] non_tcb_workflows` is empty, so `ci-core` treats every workflow as
trusted configuration. All `ci/scripts/run_*.sh` entrypoints cap their checks
with `timeout`.

## Rulesets

Two rulesets protect `main`:

- **Required checks & merge queue** (`26220845`, no bypass actors): requires
  `ci-core / gate` from GitHub Actions, linear history, resolved review
  threads, and squash merges through the merge queue (currently configured with
  a 240-minute check response timeout).
- **Human review** (`28148024`, repository administrators exempt): requires one
  approval, including `CODEOWNERS` review, and dismisses stale approvals on
  push, so an approval never carries over to a later commit, such as one that
  replaces a caller workflow.

The tag ruleset (`26220859`) protects `refs/tags/v*` and `refs/tags/anneal-*`
from deletion and force-pushes, preserving historical release tag provenance.
The maintenance ruleset (`26220870`) covers `v*.*.x` branches (`v0.2.x` through
`v0.8.x`, excluding `*-archived`), where `v0.7.x` and `v0.8.x` emit the legacy
`All checks succeeded` status check from their own trees. A `v0.9.x` or later
maintenance branch cut from a `main` without the legacy `ci.yml` needs its own
ruleset requiring `ci-core / gate` instead.

## Anneal Post-Split Boundary

Anneal's compiler, CLI, and toolchain sources now live in
[google/anneal](https://github.com/google/anneal), while zerocopy's inline
annotations (`zerocopy/src/`) and proof units (`zerocopy/proofs/`) remain in
this repository and are verified by the `zc-anneal` check in
[`checks.toml`](checks.toml) plus `.github/workflows/roll-anneal-pin.yml` and
`.github/workflows/anneal-head-canary.yml`.

[`anneal/README.md`](../anneal/README.md) is retained as a minimal redirect
tombstone pointing external bookmarks to `https://github.com/google/anneal`
(re-evaluate retention after 2027-06-01).

## Local verification and reproduction

Validate `ci/checks.toml`, `.github/CODEOWNERS`, and all sibling workflows
statically:

```bash
ci-core verify-repo --config ci/checks.toml
```

Reproduce any individual check inside the exact same hermetic `Container` or
`NestedBwrap` sandbox used in CI (with `docker` or rootless `podman`):

```bash
ci-core run-local --config ci/checks.toml --check meta-actions
ci-core run-local --config ci/checks.toml --check zc-anneal
```
