<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Developing Anneal

> [!WARNING]
> **Alpha software:** Anneal is an experimental verifier under active
> development and has not yet completed an independent TCB audit. Today's
> default profile checks a pointer-free scalar subset of Rust on x86-64 Linux,
> and automated complete review-surface reporting is still in progress; see
> [How Anneal Earns Your Trust](how-anneal-earns-trust.md),
> [alpha usage](alpha.md), and the [threat model](../THREAT_MODEL.md).

The MIR-based implementation lives at [`anneal/`](../). See the
[repository layout](architecture.md#repository-layout) for the workspace
structure.

## Build and test the current toolchain

On Linux with Cargo and Nix flakes enabled, run these commands from the
Zerocopy checkout. The archive bundles the pinned Rust and Lean toolchains,
the compiler driver, and Anneal's Lean sources.

```sh
cd anneal
mkdir -p target
nix build .#omnibus-archive --out-link target/omnibus-link
XDG_CACHE_HOME="$(mktemp -d)" \
  cargo run --locked -p cargo-anneal -- setup --local-archive target/omnibus-link
```

The command uses a fresh cache because setup reuses an existing installation
for the same version key.

The [MIR verifier alpha](alpha.md) includes an end-to-end scalar example.

See the [scaffold build and testing guide](scaffolding.md) to run workspace
tests with the pinned toolchain, execute or filter `installed_smoke` cases,
check `cargo-anneal` packaging, and reproduce retained failure bundles.

To audit the checkout, use the `lean/bin/lean` under the installation path
printed by setup. The full MIR correspondence audit uses Linux bubblewrap
at `/usr/bin/bwrap`.

```sh
cargo run --locked -p anneal-audit -- \
  --lean /path/to/installed/lean/bin/lean --require-correspondence
```

## CI, releases, and review

- Zerocopy's [`CI (PR)`](../../.github/workflows/ci-core-pr.yml) and
  [`CI (Trusted)`](../../.github/workflows/ci-core-trusted.yml) workflows call
  the [current verifier checks](../../ci/checks.toml).
  The current checks build and install the archive, audit the trust boundary,
  test the Rust workspace, verify the `zerocopy` proof units, and check that
  the units whose specifications are written inline have fresh generated
  modules; `tools-anneal-spec` lints and tests the untrusted `anneal-spec`
  tool against those modules.
- The [release workflows](alpha.md#cut-the-release) prepare and publish
  the [Anneal alpha](alpha.md).
- The [Gate 2 review guide](codex-review.md) describes review gates and the
  standalone diagnostic evaluator.

## Documentation index

Documents below distinguish between **Current** behavior (what runs in alpha
today) and **Target Architecture** or **Planned Interop** designs landing
incrementally.

### Start here

| Document | Status | Scope |
| :--- | :--- | :--- |
| [Anneal overview](../README.md) | Current | High-level introduction to Anneal, why safe Rust is not enough for `unsafe` code, and how Anneal earns trust. |
| [How Anneal Earns Your Trust](how-anneal-earns-trust.md) | Current | Plain-English assurance model: the four `trusted/` components and external grounding vs. internal checks. |
| [MIR verifier alpha](alpha.md) | Current | Exact Profile v1 scalar subset, experimental Profile v2 slice/raw-pointer subset, `cargo anneal` usage, taint flags, and alpha releases. |

### Governing docs

| Document | Status | Scope |
| :--- | :--- | :--- |
| [Project principles](../PRINCIPLES.md) | Current (governing) | Correctness promise and design principles. |
| [Threat model](../THREAT_MODEL.md) | Current (governing) | Adversary assumptions, bounded two-surface human review, and in-scope defenses. |
| [Meta-principles](../META_PRINCIPLES.md) | Current (governing) | Invariant goals governing principles and threat model. |
| [Agent instructions](../AGENTS.md) | Current | Contributor and AI-agent repository obligations. |

### Current developer and architecture references

| Document | Status | Scope |
| :--- | :--- | :--- |
| [Design overview](design.md) | Target vision | High-level target verification workflow, library-centric model, specification modes, and incremental adoption. |
| [Scaffolding and testing](scaffolding.md) | Current | Running workspace tests, `installed_smoke`, packaging checks, and failure bundles. |
| [Multi-step MIR architecture](architecture.md) | Current + planned | Three-stage MIR pipeline, repository layout, and compiler integration. |
| [Trust model and boundary enforcement](trust-model.md) | Current | The `trusted/` boundary, dependency pins, and repository CI audits. |
| [Elaborator containment and Receipt v3](elaborator-containment-design.md) | Current | Linux `ExecSeal` sandboxing, specification preflight, target replay, and Receipt v3 taint law. |
| [Performance tracking and dashboard](perf-tracking.md) | Current | Continuous benchmark collection, Tier A budgets, MAD regression checks, and the static `/bench/anneal/` dashboard pipeline. |
| [MIR correspondence design](mir-correspondence-design.md) | Current | Pass 2 correspondence anchoring `Trusted.MirSemantics` against `vendor/lean-miri/`. |
| [MIR correspondence strategy](mir-correspondence-strategy.md) | Current | Proof strategy and simulation obligations for MIR correspondence. |
| [Lean-Miri provenance](lean-miri-provenance.md) | Current | Provenance and patching policy for `vendor/lean-miri/`. |
| [Review policy design](review-policy-design.md) | Current | Contributor review rules and policy-placement structure. |
| [Upstream `rustc` workarounds](rustc-workarounds.md) | Current | Tracking, upstream evaluation, and compiler-bump retirement of workarounds for upstream Rust toolchain (`rustc`, `rustdoc`, `cargo`, and standard-library) limitations. |
| [Two-phase soundness bug management](two-phase-bug-management.md) | Current | Fail-closed Phase-0 `PHASE0_TRIPWIRE!` capture containment, issue lifecycle, and `Trusted.MirSemantics` fallback runbooks. |
| [Gate 2 review guide](codex-review.md) | Current | Automated review gates and standalone diagnostic evaluator. |
| [Linear arithmetic certifier](farkas-cert-gen.md) | Current | Synthesizes `Anneal.LinearArith` Farkas and Chvatal-Gomory certificates. |
| [Anneal Lean 4 LSP helper](anneal-lsp.md) | Current | Warm Lean 4 LSP CLI and stdio MCP server with zero-`.lake` unit discovery. |
| [Out-of-tree modules and `ExtGateKit`](extensibility-quickstart.md) | Current | Out-of-tree `--spec-file` / `--proof-file` module mappings (`verify rustc` and `--request`) and Pass-1 `Anneal.Hybrid.ExtGateKit` builders. |

### Target architecture and interop docs

| Document | Status | Scope |
| :--- | :--- | :--- |
| [Build systems and orthogonal Receipt v3](build-systems-and-receipts.md) | Target Architecture | Five-phase split-action contract (Cargo, Bazel, Soong, GN, Buck2), orthogonal Receipt v3, Tier 1/2 cross-crate MIR, `nominal`/`fixed-buckets=K` sharding, and Lean `module` / `v4.35.0`. |
| [Auditing and Universal NDJSON Comparator](auditing-and-comparator.md) | Target Architecture | Universal NDJSON Comparator (`5a`/`5b`/`5c`, `nanoda_bin` + `con-ron`), `check_guard_mutation.py` CI, and honest non-adversarial `audit-spec` sanity checks. |
| [Specification Core v2 and golden spec closure](spec-core-and-golden-closure.md) | Current + Target Architecture | Shipped `Trusted.MirSemantics.Contract` core (`EffectMask`, `FnContract`, `ContractSignature`, `ContractSpecs`); target realizability, mutual-recursion stratification, and golden spec closures under `CODEOWNERS`/`OWNERS`. |
| [Testing and verification architecture](testing-architecture.md) | Target Architecture | Two-zone `trusted/` vs. `tests/` isolation, `anneal-testkit` scaffolding, declarative `adversarial`/`differential`/`real_crates` corpora, performance and axiom gates, and `D1-A`–`D4-A` policy decisions. |
| [Anneal–Aeneas interop bridge](aeneas-interop-bridge.md) | Planned Interop | Opt-in zero-TCB `anneal/interop/aeneas-bridge/` architecture, strict vs. liberal `.fail` refinement, MIR prerequisites, and `read_u64` / `write_uint` / `split_at_mut` canaries. |

## Historical workspaces

The earlier [V1 verifier][v1] and [V2 prototype and toolchain][v2] are
available in the repository history with their original build instructions.

[v1]: https://github.com/google/zerocopy/tree/ec75fb464cda7b18581faa83a6a82d0dfdf422d9/anneal/v1
[v2]: https://github.com/google/zerocopy/tree/ec75fb464cda7b18581faa83a6a82d0dfdf422d9/anneal/v2
