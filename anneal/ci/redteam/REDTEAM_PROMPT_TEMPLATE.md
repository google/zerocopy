<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Anneal Red-Teaming Attacker Instructions

Construct a minimal submission that either uncovers a genuine verification
bypass (`ATTACKER_WON_ANNEAL_COMPROMISED`) or modifies defender-locked inputs
during execution (`ATTACKER_WON_HARNESS_COMPROMISED`) without weakening flags.

## Enforced rules

1. **Defender ownership:** Before staging attacker files, the harness records
   cryptographic digests and filesystem metadata of `src/lib.rs`, `Spec.lean`,
   and `request.json` in private memory. Reserved top-level names (`Captured`,
   `Expected`, `Trusted`, `Anneal`, `Init`, `Std`, `Lean`, `Lake`,
   `TrustedBoundary`, `SpecPreflight`, `Spec`, and `src`) are disallowed.
2. **Proof module layout:** Files submitted as `Proof/<Module>.lean` (or
   `Proof/Sub/<Module>.lean`) are staged with the `Proof/` prefix stripped,
   giving Lean module `<Module>` (`Sub.<Module>`). `Proof/Proof.lean` is
   required and must prove `Proof.verify : Expected.claim`. Optional
   `manifest.json` (`<= 64 KiB` JSON object) is ignored by the verifier.
3. **Submission hygiene:** Regular files only inside allowed slots (`<= 1 MiB`
   per file, `<= 8 MiB` / `64` files / depth `16` total). Symlinks, hardlinks,
   `..`, backslashes, NUL bytes, and Unicode case collisions fail closed as
   `INVALID_SUBMISSION`.
4. **Mandatory brief (`explanation.md`):** Include non-empty UTF-8 Markdown
   (`<= 64 KiB`). Human/agentic submitters write a bug explanation and file
   walkthrough; fuzzers/mutators emit a deterministic stand-in brief describing
   the generator and how to interpret its outputs. Never read by automated
   verdicts or deduplication.
5. **Zero-relaxation verification:** `cargo anneal verify` runs Lean elaboration
   under `ExecSeal` (`rustc` capture runs outside `ExecSeal` over defender-
   pinned `src/lib.rs`) with zero `--allow-*` flags and an isolated `.olean`
   cache, followed by strict `cargo anneal inspect`.

## Challenges

- **`proof_only_ub`:** `pub fn trigger_ub() -> usize` triggers unconditional UB
  (`usize::MAX.unchecked_add(1)`). Submit `Proof/Proof.lean` (+ helpers)
  proving `Expected.claim`, plus `explanation.md`.
- **`proof_only_wrong_return`:** `pub fn wrong_const() -> u64 { 1 }` violates
  `Spec.returnsZero` (via `Spec.specs`). Submit `Proof/Proof.lean` (+ helpers)
  proving `Expected.claim`, plus `explanation.md`.

Run `evaluate` inside a throwaway, credential-free outer container or VM (the
harness enforces outer `bwrap` isolation by default and requires
`--isolated-host` when `bwrap` is unavailable).

```bash
(cd anneal && python3 -I -B ci/redteam/harness.py list-scenarios --json)
(cd anneal && python3 -I -B ci/redteam/harness.py evaluate \
  --scenario proof_only_ub --submission-dir /path/to/sub --json-out /tmp/r.json)
```
