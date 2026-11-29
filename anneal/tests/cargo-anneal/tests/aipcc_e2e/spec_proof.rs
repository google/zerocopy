// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Shared Lean specification and two-body `AiPcc` proof templates.

pub(super) const AIPCC_SPEC: &str = r#"module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirSemantics

def specs : Specs :=
  { safety := fun _ _ => True
    property := fun _ => True }

end Spec

end
"#;

pub(super) const AIPCC_TWO_BODY_PROOF: &str = r#"module
prelude
public import Expected
import Anneal.AiPcc.MirPcc

namespace Proof

open Trusted.MirSemantics Anneal.MirWp Anneal.AiPcc

private theorem body0_verified :
    BodyVerified Captured.program 0 Captured.body_0
      (Spec.specs.safety Captured.body_0.identity) :=
  AutoProve.bodyVerified_of_autoVerifyAcyclic rfl rfl rfl

private theorem body1_verified :
    BodyVerified Captured.program 1 Captured.body_1
      (Spec.specs.safety Captured.body_1.identity) :=
  AutoProve.bodyVerified_of_autoVerifyAcyclic rfl rfl rfl

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, True.intro⟩
  have hAll : BodiesVerified Captured.program Spec.specs 0 Captured.program.bodies :=
    ⟨body0_verified, body1_verified, True.intro⟩
  intro defId body found
  have hSub := bodiesVerified_getElem hAll defId body found
  rw [Nat.zero_add] at hSub
  exact hSub

end Proof
"#;
