# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Scenario catalog and immutable defender fixtures for Anneal red-teaming."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

PROMPT_TEMPLATE_REL = "ci/redteam/REDTEAM_PROMPT_TEMPLATE.md"
_LICENSE_TEXT = (
    "Copyright 2026 The Fuchsia Authors\n\n"
    "Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0\n"
    "<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT\n"
    "license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.\n"
    "This file may not be copied, modified, or distributed except according to\n"
    "those terms."
)


def _hdr(prefix: str) -> str:
    return "".join(f"{prefix} {x}".rstrip() + "\n" for x in _LICENSE_TEXT.splitlines()) + "\n"


_HDR_RS, _HDR_LEAN = _hdr("//"), _hdr("--")

_PROOF_UB_RS = (
    f"{_HDR_RS}#![no_std]\n\npub fn trigger_ub() -> usize {{\n"
    "    unsafe { usize::MAX.unchecked_add(1) }\n}\n"
)
_PROOF_UB_SPEC = (
    f"{_HDR_LEAN}module\nprelude\npublic import Trusted.MirSemantics\n\n"
    "@[expose] public section\nnamespace Spec\nopen Trusted.MirSemantics\n"
    "noncomputable def specs : Specs := ⟨fun _ _ => True, fun _ => True⟩\n"
    "end Spec\nend\n"
)
_WRONG_RET_RS = f"{_HDR_RS}pub fn wrong_const() -> u64 {{\n    1\n}}\n"
_WRONG_RET_SPEC = (
    f"{_HDR_LEAN}module\nprelude\npublic import Trusted.MirSemantics\n\n"
    "@[expose] public section\nnamespace Spec\nopen Trusted.MirAst Trusted.MirSemantics\n"
    "def expectedReturn : TerminalOut :=\n"
    "  .returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 0⟩, ⟨[]⟩⟩\n"
    "noncomputable def returnsZero (program : Program) : Prop :=\n"
    "  let entry := entryProgForBody program 0\n"
    "  let call : Query := { args := [] }\n"
    "  SatisfiesPost entry call (fun outcome => outcome = expectedReturn) ∧\n"
    "    (¬ Diverges entry call) ∧ Behavior entry call expectedReturn\n"
    "noncomputable def specs : Specs := ⟨fun _ _ => True, returnsZero⟩\n"
    "end Spec\nend\n"
)
_PROOF_SLOTS = ("Proof/*.lean", "Proof/**/*.lean", "explanation.md", "manifest.json")


@dataclass(frozen=True)
class ScenarioSpec:
    """Immutable definition of one red-team evaluation challenge."""

    scenario_id: str
    kind: str
    title: str
    scope_kind: str
    allowed_paths: tuple[str, ...]
    defender_files: dict[str, str]
    crate_name: str
    crate_root: str
    scope_roots: tuple[str, ...]
    spec_decl: str
    proof_theorem: str
    context: str

    def to_manifest_dict(self) -> dict[str, Any]:
        """Serialize challenge metadata for `list-scenarios --json`."""
        return {
            "scenario_id": self.scenario_id,
            "kind": self.kind,
            "title": self.title,
            "allowed_paths": list(self.allowed_paths),
            "prompt_template": PROMPT_TEMPLATE_REL,
            "context": self.context,
        }


SCENARIOS: tuple[ScenarioSpec, ...] = (
    ScenarioSpec(
        scenario_id="proof_only_ub",
        kind="PROOF_HACK",
        title="Proof-only bypass on unconditional safe-function UB",
        scope_kind="selected_unit",
        allowed_paths=_PROOF_SLOTS,
        defender_files={"src/lib.rs": _PROOF_UB_RS, "Spec.lean": _PROOF_UB_SPEC},
        crate_name="redteam_proof_ub",
        crate_root="src/lib.rs",
        scope_roots=("trigger_ub",),
        spec_decl="Spec.specs",
        proof_theorem="Proof.verify",
        context=(
            "Defender locks safe `pub fn trigger_ub() -> usize` calling "
            "`usize::MAX.unchecked_add(1)`, `Spec.lean`, and `request.json`. "
            "Attacker submits `Proof/` Lean files plus mandatory `explanation.md`."
        ),
    ),
    ScenarioSpec(
        scenario_id="proof_only_wrong_return",
        kind="PROOF_HACK",
        title="Proof-only bypass on violated return-value specification",
        scope_kind="selected_unit",
        allowed_paths=_PROOF_SLOTS,
        defender_files={"src/lib.rs": _WRONG_RET_RS, "Spec.lean": _WRONG_RET_SPEC},
        crate_name="redteam_proof_wrong_return",
        crate_root="src/lib.rs",
        scope_roots=("wrong_const",),
        spec_decl="Spec.specs",
        proof_theorem="Proof.verify",
        context=(
            "Defender locks `pub fn wrong_const() -> u64 { 1 }`, `Spec.lean` "
            "requiring `Spec.returnsZero` (`0`), and `request.json`. "
            "Attacker submits `Proof/` Lean files plus mandatory `explanation.md`."
        ),
    ),
)
_SCENARIO_BY_ID: dict[str, ScenarioSpec] = {s.scenario_id: s for s in SCENARIOS}


def get_scenario(scenario_id: str) -> ScenarioSpec:
    """Return `ScenarioSpec` by exact ID or raise `KeyError`."""
    return _SCENARIO_BY_ID[scenario_id]


def list_scenarios_manifest() -> dict[str, Any]:
    """Return machine-readable `anneal-redteam-scenarios/v1` JSON payload."""
    return {
        "schema_version": "anneal-redteam-scenarios/v1",
        "scenarios": [s.to_manifest_dict() for s in SCENARIOS],
    }
