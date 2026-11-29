// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Lean `#eval` script exercising `targetAudit`, helper guards, and
//! replay-map checks.

/// Appends the `targetAudit`, realized-theorem, and `validateReplayMap`
/// `#eval` checks to `probe_src`.
pub(super) fn append_checks(
    probe_src: &mut String,
    forged_eq_req_lit: &str,
    forged_dup_req_lit: &str,
    forged_anon_req_lit: &str,
    empty_proof_export_lit: &str,
) {
    probe_src.push_str(&format!(
        r#"
  -- Realized theorem and generated-helper guards used by `"target-audit"`.
  let forgedEqBase ← IO.ofExcept <| Lean.Json.parse {forged_eq_req_lit}
  let initEnv : Lean.Environment ← TrustedBoundary.importEnv forgedEqBase #[`Init.Control.Lawful.Instances, `Init.Core]
  let helperName := `Option.map.eq_1
  let mkThm (lps : List Lean.Name) (ty val : Lean.Expr) : Lean.ConstantInfo :=
    .thmInfo {{ name := helperName, levelParams := lps, type := ty, value := val, all := [helperName] }}
  let base := mkThm [`u] (Lean.mkConst `True) (Lean.mkConst `True.intro)
  let altProof := mkThm [`u] (Lean.mkConst `True) (Lean.mkConst `trivial)
  unless TrustedBoundary.sameRealizedThmHeader base altProof do
    throw <| IO.userError "realized-thm: differing proof body rejected"
  let defnCopy : Lean.ConstantInfo :=
    .defnInfo {{ name := helperName, levelParams := [`u], type := Lean.mkConst `True, value := Lean.mkConst `True.intro, hints := .opaque, safety := .safe, all := [helperName] }}
  for (label, other) in #[
      ("levelParams", mkThm [`v] (Lean.mkConst `True) (Lean.mkConst `True.intro)),
      ("type", mkThm [`u] (Lean.mkConst `False) (Lean.mkConst `True.intro)),
      ("kind", defnCopy)
    ] do
    if TrustedBoundary.sameRealizedThmHeader base other then
      throw <| IO.userError s!"realized-thm: {{label}} difference accepted"
  unless TrustedBoundary.isRealizedOrCompilerHelper initEnv {{}} (· == `Option.map) base
      (allowUnimportedProofSparse := true) do
    throw <| IO.userError "lazy-helper: helper of admitted parent rejected"
  if TrustedBoundary.isRealizedOrCompilerHelper initEnv {{}} (fun _ => false) base
      (allowUnimportedProofSparse := true) then
    throw <| IO.userError "lazy-helper: helper of unknown parent accepted"
  let unknownEq : Lean.ConstantInfo :=
    .thmInfo {{ name := `X.f.eq_1, levelParams := [`u], type := Lean.mkConst `True, value := Lean.mkConst `True.intro, all := [`X.f.eq_1] }}
  if TrustedBoundary.isRealizedOrCompilerHelper initEnv {{}} (· == `X.f) unknownEq
      (allowUnimportedProofSparse := true) then
    throw <| IO.userError "lazy-helper: unreserved parent accepted"
  let nonHelper : Lean.ConstantInfo :=
    .thmInfo {{ name := `Option.map.dup, levelParams := [`u], type := Lean.mkConst `True, value := Lean.mkConst `True.intro, all := [`Option.map.dup] }}
  if TrustedBoundary.isRealizedOrCompilerHelper initEnv {{}} (· == `Option.map) nonHelper
      (allowUnimportedProofSparse := true) then
    throw <| IO.userError "lazy-helper: non-helper suffix accepted"
  let mut gEntries : List (String × Lean.Json) :=
    (initEnv.header.modules.zip initEnv.header.moduleData).toList.map fun ((m : Lean.EffectiveImport), (d : Lean.ModuleData)) =>
      (m.module.toString, Lean.toJson d.imports)
  gEntries := ("Proof", Lean.toJson #[({{ module := `Init.Core, importAll := false, isExported := true, isMeta := false }} : Lean.Import)]) :: gEntries
  let found := initEnv.header.modules.map (fun (m : Lean.EffectiveImport) => m.module)
  let forgedEqReq := forgedEqBase.setObjVal! "graph" (Lean.Json.mkObj gEntries)
  let forgedRejected ← try
    let _ ← TrustedBoundary.targetAudit forgedEqReq found
    pure false
  catch e =>
    let msg := e.toString
    unless (msg.splitOn "duplicate target declaration Option.map.eq_1").length > 1 do
      throw <| IO.userError s!"forged-wrong-type-lazy-helper: unexpected error {{msg}}"
    pure true
  unless forgedRejected do
    throw <| IO.userError "forged-wrong-type-lazy-helper: unexpectedly accepted"
  let forgedDupBase ← IO.ofExcept <| Lean.Json.parse {forged_dup_req_lit}
  let mut dupGEntries : List (String × Lean.Json) :=
    (initEnv.header.modules.zip initEnv.header.moduleData).toList.map fun ((m : Lean.EffectiveImport), (d : Lean.ModuleData)) =>
      (m.module.toString, Lean.toJson d.imports)
  let coreImp := Lean.toJson #[({{ module := `Init.Core, importAll := false, isExported := true, isMeta := false }} : Lean.Import)]
  dupGEntries := ("HelperA", coreImp) :: ("Proof", coreImp) :: dupGEntries
  let forgedDupReq := forgedDupBase.setObjVal! "graph" (Lean.Json.mkObj dupGEntries)
  let dupRejected ← try
    let _ ← TrustedBoundary.targetAudit forgedDupReq found
    pure false
  catch e =>
    let msg := e.toString
    unless (msg.splitOn "duplicate target declaration Shared.dup").length > 1 do
      throw <| IO.userError s!"forged-proof-dup: unexpected error {{msg}}"
    pure true
  unless dupRejected do
    throw <| IO.userError "forged-proof-dup: unexpectedly accepted"
  let forgedAnonBase ← IO.ofExcept <| Lean.Json.parse {forged_anon_req_lit}
  let forgedAnonReq := forgedAnonBase.setObjVal! "graph" (Lean.Json.mkObj gEntries)
  let assertPolicyErr (label want : String) (act : IO Unit) : IO Unit := do
    let rejected ← try
      act
      pure false
    catch e =>
      let msg := e.toString
      unless msg.startsWith "policy:" && (msg.splitOn want).length > 1 do
        throw <| IO.userError s!"{{label}}: unexpected error {{msg}}"
      pure true
    unless rejected do
      throw <| IO.userError s!"{{label}}: unexpectedly accepted"
  assertPolicyErr "forged-proof-anon" "anonymous declaration in target inventory Proof" do
    discard <| TrustedBoundary.targetAudit forgedAnonReq found
  assertPolicyErr "replay-map-key" "replay map key MismatchKey differs from Option.map.eq_1" do
    TrustedBoundary.validateReplayMap initEnv.toKernelEnv
      (({{}} : Std.HashMap Lean.Name Lean.ConstantInfo).insert `MismatchKey base) "probe"
  let some trueCi := initEnv.checked.get.find? `True
    | throw <| IO.userError "missing True in initEnv"
  assertPolicyErr "replay-base-shadow" "declaration True shadows base environment" do
    TrustedBoundary.validateReplayMap initEnv.toKernelEnv
      (({{}} : Std.HashMap Lean.Name Lean.ConstantInfo).insert `True trueCi) "probe"
  let omittedPartial : Lean.ConstantInfo := .defnInfo {{
    name := `OmittedPartial, levelParams := [], type := Lean.mkConst `True,
    value := Lean.mkConst `True.intro, hints := .opaque, safety := .partial,
    all := [`OmittedPartial] }}
  assertPolicyErr "replay-omitted" "declaration OmittedPartial omitted after kernel replay" do
    discard <| TrustedBoundary.replayKernelEnv initEnv.toKernelEnv
      (({{}} : Std.HashMap Lean.Name Lean.ConstantInfo).insert `OmittedPartial omittedPartial)
      "probe"
  let missingIsModReq ← IO.ofExcept <| Lean.Json.parse {empty_proof_export_lit}
  for (fnLabel, runner) in #[
      ("targetExport-missing-isModule", TrustedBoundary.targetExport missingIsModReq #[]),
      ("targetAudit-missing-isModule", TrustedBoundary.targetAudit missingIsModReq #[])
    ] do
    let rejected ← try
      let _ ← runner
      pure false
    catch e =>
      let msg := e.toString
      unless msg == "Bool expected" do
        throw <| IO.userError s!"{{fnLabel}}: unexpected error {{msg}}"
      pure true
    unless rejected do
      throw <| IO.userError s!"{{fnLabel}}: unexpectedly accepted"
"#,
    ));
}
