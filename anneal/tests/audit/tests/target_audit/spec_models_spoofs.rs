// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Negative `TrustedBoundary` envelope spoof regressions asserting fatal
//! `missing_model_law` and `vacuity_check_truncated` warnings on non-literal
//! `laws` spines, trivialized law wrappers, inline `ModelView.mk` constructors,
//! `.dec` / recursor / `match` eliminator bypasses, non-constant or unapplied
//! `ModelView.decodeAt` receivers, and undisclosed partial-singleton views.

use anneal_audit::Checker;

use super::spec_envelope_positive::EnvelopeAuditCase;

#[test]
fn model_view_and_laws_spine_spoofs_emit_fatal_warnings() {
    let sorry_proof = "prelude\nimport Expected\ntheorem Proof.verify : Expected.claim := sorry\n";
    let base_gaps = concat!(
        "  claimShapes := [.forallSafety, .termination]\n",
        "  gaps := .selectedUnitScope ::\n",
        "          .unbridgedSemantics \"mir_profile_v2\" ::\n",
        "          .callerMemoryThreadIsolation \"mir_profile_v2\" ::\n",
        "          defaultMirDownstreamGaps",
    );

    type SpoofCase = (&'static str, String, &'static [(&'static str, &'static str)]);
    let spoof_cases: Vec<SpoofCase> = vec![
        (
            "or_true_model_law",
            format!(
                "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
noncomputable def decUnit (v : Val) (_cm__anneal : CallerMemory) : Option Unit :=
  match v with
  | .unit => some ()
  | _ => none
noncomputable def viewUnit : ModelView Unit :=
  {{ ty := .unit, dec := decUnit, inv := fun _ => True, totalDec := true }}
noncomputable def specs : MirEnvelopeSpec := {{
  entries := [{{
    identity := \"demo::zero\"
    sig := {{ isUnsafe := false, abi := .rust, params := [], ret := .unit }}
    contract := {{
      postReturn := fun _ r m => viewUnit.decodeAt r m = some ()
      effects := {{ terminates := true, noUnwind := true, noAbort := true }}
    }}
  }}]
{base_gaps}
  laws := [ModelLawSingleton viewUnit ∨ True]
}}
end Spec
"
            ),
            &[("missing_model_law", "Spec.viewUnit")],
        ),
        (
            "imp_true_model_law",
            format!(
                "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
noncomputable def decUnit (v : Val) (_cm__anneal : CallerMemory) : Option Unit :=
  match v with
  | .unit => some ()
  | _ => none
noncomputable def viewUnit : ModelView Unit :=
  {{ ty := .unit, dec := decUnit, inv := fun _ => True, totalDec := true }}
noncomputable def specs : MirEnvelopeSpec := {{
  entries := [{{
    identity := \"demo::zero\"
    sig := {{ isUnsafe := false, abi := .rust, params := [], ret := .unit }}
    contract := {{
      postReturn := fun _ r m => viewUnit.decodeAt r m = some ()
      effects := {{ terminates := true, noUnwind := true, noAbort := true }}
    }}
  }}]
{base_gaps}
  laws := [True → ModelLawSingleton viewUnit]
}}
end Spec
"
            ),
            &[("missing_model_law", "Spec.viewUnit")],
        ),
        (
            "non_literal_laws_spine",
            format!(
                "\
prelude
import Init.NotationExtra
import Init.Data.List.Basic
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
noncomputable def decUnit (v : Val) (_cm__anneal : CallerMemory) : Option Unit :=
  match v with
  | .unit => some ()
  | _ => none
noncomputable def viewUnit : ModelView Unit :=
  {{ ty := .unit, dec := decUnit, inv := fun _ => True, totalDec := true }}
noncomputable def specs : MirEnvelopeSpec := {{
  entries := [{{
    identity := \"demo::zero\"
    sig := {{ isUnsafe := false, abi := .rust, params := [], ret := .unit }}
    contract := {{
      postReturn := fun _ r m => viewUnit.decodeAt r m = some ()
      effects := {{ terminates := true, noUnwind := true, noAbort := true }}
    }}
  }}]
{base_gaps}
  laws := List.append [ModelLawSingleton viewUnit] []
}}
end Spec
"
            ),
            &[("missing_model_law", "Spec.viewUnit"), ("vacuity_check_truncated", "Spec.specs")],
        ),
        (
            "inline_model_view_mk",
            format!(
                "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
noncomputable def inlinePost (_q__anneal : Query) (r : Val) (m : CallerMemory) : Prop :=
  (ModelView.mk .unit (fun v _ =>
      match v with
      | .unit => some ()
      | _ => none)
    (fun _ => True) true).decodeAt r m = some ()
noncomputable def specs : MirEnvelopeSpec := {{
  entries := [{{
    identity := \"demo::zero\"
    sig := {{ isUnsafe := false, abi := .rust, params := [], ret := .unit }}
    contract := {{
      postReturn := inlinePost
      effects := {{ terminates := true, noUnwind := true, noAbort := true }}
    }}
  }}]
{base_gaps}
  laws := []
}}
end Spec
"
            ),
            &[("missing_model_law", "Spec.inlinePost")],
        ),
        (
            "non_const_decode_at",
            format!(
                "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
noncomputable def decUnit (v : Val) (_cm__anneal : CallerMemory) : Option Unit :=
  match v with
  | .unit => some ()
  | _ => none
noncomputable def viewUnit : ModelView Unit :=
  {{ ty := .unit, dec := decUnit, inv := fun _ => True, totalDec := true }}
noncomputable def dynPost (_q__anneal : Query) (r : Val) (m : CallerMemory) : Prop :=
  (if true then viewUnit else viewUnit).decodeAt r m = some ()
noncomputable def specs : MirEnvelopeSpec := {{
  entries := [{{
    identity := \"demo::zero\"
    sig := {{ isUnsafe := false, abi := .rust, params := [], ret := .unit }}
    contract := {{
      postReturn := dynPost
      effects := {{ terminates := true, noUnwind := true, noAbort := true }}
    }}
  }}]
{base_gaps}
  laws := [ModelLawSingleton viewUnit]
}}
end Spec
"
            ),
            &[("missing_model_law", "Spec.dynPost")],
        ),
        (
            "unapplied_decode_at_alias",
            format!(
                "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
noncomputable def decUnit (v : Val) (_cm__anneal : CallerMemory) : Option Unit :=
  match v with
  | .unit => some ()
  | _ => none
noncomputable def viewUnit : ModelView Unit :=
  {{ ty := .unit, dec := decUnit, inv := fun _ => True, totalDec := true }}
noncomputable def aliasDecode : ModelView Unit → Val → CallerMemory → Option Unit :=
  @ModelView.decodeAt Unit
noncomputable def aliasPost (_q__anneal : Query) (r : Val) (m : CallerMemory) : Prop :=
  aliasDecode viewUnit r m = some ()
noncomputable def specs : MirEnvelopeSpec := {{
  entries := [{{
    identity := \"demo::zero\"
    sig := {{ isUnsafe := false, abi := .rust, params := [], ret := .unit }}
    contract := {{
      postReturn := aliasPost
      effects := {{ terminates := true, noUnwind := true, noAbort := true }}
    }}
  }}]
{base_gaps}
  laws := [ModelLawSingleton viewUnit]
}}
end Spec
"
            ),
            &[("missing_model_law", "Spec.aliasDecode")],
        ),
        (
            "direct_dec_proj_bypass",
            format!(
                "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
noncomputable def decUnit (v : Val) (_cm__anneal : CallerMemory) : Option Unit :=
  match v with
  | .unit => some ()
  | _ => none
noncomputable def viewUnit : ModelView Unit :=
  {{ ty := .unit, dec := decUnit, inv := fun _ => True, totalDec := true }}
noncomputable def projPost (_q__anneal : Query) (r : Val) (m : CallerMemory) : Prop :=
  viewUnit.dec r m = some ()
noncomputable def specs : MirEnvelopeSpec := {{
  entries := [{{
    identity := \"demo::zero\"
    sig := {{ isUnsafe := false, abi := .rust, params := [], ret := .unit }}
    contract := {{
      postReturn := projPost
      effects := {{ terminates := true, noUnwind := true, noAbort := true }}
    }}
  }}]
{base_gaps}
  laws := [ModelLawSingleton viewUnit]
}}
end Spec
"
            ),
            &[("missing_model_law", "Spec.projPost")],
        ),
        (
            "cases_on_model_view_bypass",
            format!(
                "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
noncomputable def decUnit (v : Val) (_cm__anneal : CallerMemory) : Option Unit :=
  match v with
  | .unit => some ()
  | _ => none
noncomputable def viewUnit : ModelView Unit :=
  {{ ty := .unit, dec := decUnit, inv := fun _ => True, totalDec := true }}
noncomputable def casesPost (_q__anneal : Query) (r : Val) (m : CallerMemory) : Prop :=
  ModelView.casesOn (motive := fun _ => Prop) viewUnit (fun _ d _ _ => d r m = some ())
noncomputable def specs : MirEnvelopeSpec := {{
  entries := [{{
    identity := \"demo::zero\"
    sig := {{ isUnsafe := false, abi := .rust, params := [], ret := .unit }}
    contract := {{
      postReturn := casesPost
      effects := {{ terminates := true, noUnwind := true, noAbort := true }}
    }}
  }}]
{base_gaps}
  laws := [ModelLawSingleton viewUnit]
}}
end Spec
"
            ),
            &[("missing_model_law", "Spec.casesPost")],
        ),
        (
            "undisclosed_partial_singleton_model_law",
            format!(
                "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
noncomputable def decPartialUnit (v : Val) (_cm__anneal : CallerMemory) : Option Unit :=
  match v with
  | .unit => some ()
  | _ => none
noncomputable def partialSing : ModelView Unit :=
  {{ ty := .unit, dec := decPartialUnit, inv := fun _ => True, totalDec := false }}
noncomputable def specs : MirEnvelopeSpec := {{
  entries := [{{
    identity := \"demo::zero\"
    sig := {{ isUnsafe := false, abi := .rust, params := [], ret := .unit }}
    contract := {{
      postReturn := fun _ r m => partialSing.decodeAt r m = some ()
      effects := {{ terminates := true, noUnwind := true, noAbort := true }}
    }}
  }}]
{base_gaps}
  laws := [ModelLawSingleton partialSing]
}}
end Spec
"
            ),
            &[("missing_model_law", "Spec.partialSing")],
        ),
        (
            "match_model_view_bypass",
            format!(
                "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
noncomputable def decUnit (v : Val) (_cm__anneal : CallerMemory) : Option Unit :=
  match v with
  | .unit => some ()
  | _ => none
noncomputable def viewUnit : ModelView Unit :=
  {{ ty := .unit, dec := decUnit, inv := fun _ => True, totalDec := true }}
noncomputable def matchViewPost (_q__anneal : Query) (r : Val) (m : CallerMemory) : Prop :=
  let d := match viewUnit with | ⟨_, dec, _, _⟩ => dec
  d r m = some ()
noncomputable def specs : MirEnvelopeSpec := {{
  entries := [{{
    identity := \"demo::zero\"
    sig := {{ isUnsafe := false, abi := .rust, params := [], ret := .unit }}
    contract := {{
      postReturn := matchViewPost
      effects := {{ terminates := true, noUnwind := true, noAbort := true }}
    }}
  }}]
{base_gaps}
  laws := [ModelLawSingleton viewUnit]
}}
end Spec
"
            ),
            &[("missing_model_law", "Spec.matchViewPost")],
        ),
    ];

    for (label, spec_src, expected_warnings) in spoof_cases {
        let case = EnvelopeAuditCase::new(
            "Trusted.Framework.UnitMirEnvelopeTheorem",
            ".unit",
            &spec_src,
            sorry_proof,
        );
        let mut req = case.request();
        req.allow_sorry_in_proof = true;
        let env = case.fix.checker_env().unwrap();
        let mut checker = Checker::new_with_env(case.fix.root(), None, env).unwrap();
        let rep = checker.run_target(&req).unwrap_or_else(|e| panic!("{label} failed: {e}"));
        let warns = rep["specWarnings"].as_array().unwrap();
        for (exp_code, exp_decl) in expected_warnings {
            assert!(
                warns.iter().any(|w| w["code"] == *exp_code && w["declaration"] == *exp_decl),
                "{label}: missing expected warning ({exp_code}, {exp_decl}) in {warns:?}"
            );
        }
    }
}
