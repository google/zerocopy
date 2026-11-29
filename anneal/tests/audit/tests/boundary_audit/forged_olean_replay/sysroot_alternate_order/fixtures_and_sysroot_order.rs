// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Fixture module synthesis and `.sysrootFoundation` / `.foundation`
//! alternate-order probe setup for `checks_sysroot_alternate_order`.

use std::path::Path;

/// Appends the `#eval` header, initial `.sysrootFoundation` / `.foundation`
/// alternate-order check, and remaining fixture `.olean` setup to
/// `probe_src`.
pub(super) fn append_setup_and_sysroot_order(probe_src: &mut String, probe_dir: &Path) {
    probe_src.push_str(&format!(
        r#"

#eval
  show IO Unit from do
    let dir := System.FilePath.mk {:?}
    let propImp : Lean.Expr := .forallE `x (.sort .zero) (.sort .zero) .default
    let idLam : Lean.Expr := .lam `x (.sort .zero) (.bvar 0) .default
    let m0 : Lean.ConstantInfo := .thmInfo {{
      name := `External.Alt.t, levelParams := [],
      type := propImp, value := idLam,
      all := [`External.Alt.t] }}
    let sysHelper : Lean.ConstantInfo := .thmInfo {{
      name := `External.SysHelper.t, levelParams := [],
      type := propImp, value := idLam,
      all := [`External.SysHelper.t] }}
    let altVal := Lean.Expr.letE `h propImp
      (.const `External.SysHelper.t []) idLam false
    let altThm : Lean.ConstantInfo := .thmInfo {{
      name := `External.Alt.t, levelParams := [],
      type := propImp, value := altVal,
      all := [`External.Alt.t] }}
    let altVal2 := Lean.Expr.letE `h2 propImp altVal idLam false
    let altThm2 : Lean.ConstantInfo := .thmInfo {{
      name := `External.Alt.t, levelParams := [],
      type := propImp, value := altVal2,
      all := [`External.Alt.t] }}
    Lean.saveModuleData (dir / "F0.olean") `External.F0 {{
      isModule := false, imports := #[],
      constNames := #[`External.Alt.t], constants := #[m0],
      extraConstNames := #[], entries := #[] }}
    Lean.saveModuleData (dir / "SysH.olean") `External.SysHelper {{
      isModule := false, imports := #[],
      constNames := #[`External.SysHelper.t], constants := #[sysHelper],
      extraConstNames := #[], entries := #[] }}
    Lean.saveModuleData (dir / "SysA.olean") `External.SysAlt {{
      isModule := false,
      imports := #[{{ module := `External.F0 }}, {{ module := `External.SysHelper }}],
      constNames := #[`External.Alt.t], constants := #[altThm],
      extraConstNames := #[], entries := #[] }}
    Lean.saveModuleData (dir / "F1.olean") `External.F1 {{
      isModule := false, imports := #[],
      constNames := #[`External.Alt.t], constants := #[altThm2],
      extraConstNames := #[], entries := #[] }}
    Lean.saveModuleData (dir / "DrvOk.olean") `Anneal.DrvOk {{
      isModule := false, imports := #[{{ module := `External.SysAlt }}],
      constNames := #[], constants := #[],
      extraConstNames := #[], entries := #[] }}
    Lean.saveModuleData (dir / "DrvBad.olean") `Anneal.DrvBad {{
      isModule := false,
      imports := #[{{ module := `External.SysAlt }}, {{ module := `External.F1 }}],
      constNames := #[], constants := #[],
      extraConstNames := #[], entries := #[] }}
    let mut arts : Lean.NameMap Lean.ImportArtifacts := {{}}
    for (n, f) in [(`External.F0, "F0.olean"), (`External.SysHelper, "SysH.olean"),
        (`External.SysAlt, "SysA.olean"), (`External.F1, "F1.olean"),
        (`Anneal.DrvOk, "DrvOk.olean"), (`Anneal.DrvBad, "DrvBad.olean")] do
      arts := arts.insert n (Lean.ImportArtifacts.ofArrays #[#[dir / f], #[]])
    let baseRoles : Std.HashMap Lean.Name TrustedBoundary.CorrOrigin :=
      Std.HashMap.ofList [
        (`External.F0, .foundation),
        (`External.SysHelper, .sysrootFoundation),
        (`External.SysAlt, .sysrootFoundation),
        (`External.F1, .foundation),
        (`Anneal.DrvOk, .repo .theory),
        (`Anneal.DrvBad, .repo .theory)]
    let envOk ← Lean.importModules #[{{ module := `Anneal.DrvOk }}] {{}}
      (trustLevel := 0) (plugins := #[]) (loadExts := false)
      (level := .private) (arts := arts)
    let envOk ← TrustedBoundary.finalizeImportedEnv envOk
    let _ ← TrustedBoundary.verifyAndCollectCorrLocals envOk baseRoles {{}}
    let envBad ← Lean.importModules #[{{ module := `Anneal.DrvBad }}] {{}}
      (trustLevel := 0) (plugins := #[]) (loadExts := false)
      (level := .private) (arts := arts)
    let envBad ← TrustedBoundary.finalizeImportedEnv envBad
    let rejected ← try
      let _ ← TrustedBoundary.verifyAndCollectCorrLocals envBad baseRoles {{}}
      pure false
    catch err =>
      unless err.toString.startsWith
          "policy:authority violation: External.Alt.t references External.SysHelper.t" do
        throw err
      pure true
    unless rejected do
      throw <| IO.userError "late foundation alternate referencing sysroot was accepted"
    let repoHelper : Lean.ConstantInfo := .thmInfo {{
      name := `Anneal.Helper.t, levelParams := [],
      type := propImp, value := idLam,
      all := [`Anneal.Helper.t] }}
    let repoAltVal := Lean.Expr.letE `h propImp
      (.const `Anneal.Helper.t []) idLam false
    let repoAltThm : Lean.ConstantInfo := .thmInfo {{
      name := `External.Alt.t, levelParams := [],
      type := propImp, value := repoAltVal,
      all := [`External.Alt.t] }}
    Lean.saveModuleData (dir / "RepoH.olean") `Anneal.Helper {{
      isModule := false, imports := #[],
      constNames := #[`Anneal.Helper.t], constants := #[repoHelper],
      extraConstNames := #[], entries := #[] }}
    Lean.saveModuleData (dir / "FRepoBad.olean") `External.FRepoBad {{
      isModule := false, imports := #[{{ module := `External.F0 }}],
      constNames := #[`External.Alt.t], constants := #[repoAltThm],
      extraConstNames := #[], entries := #[] }}
    Lean.saveModuleData (dir / "DrvFRepoBad.olean") `Anneal.DrvFRepoBad {{
      isModule := false, imports := #[{{ module := `External.FRepoBad }}, {{ module := `Anneal.Helper }}],
      constNames := #[], constants := #[],
      extraConstNames := #[], entries := #[] }}
    Lean.saveModuleData (dir / "TheoryBadCopy.olean") `Anneal.TheoryBadCopy {{
      isModule := false,
      imports := #[{{ module := `External.F0 }}, {{ module := `Anneal.Helper }}],
      constNames := #[`External.Alt.t], constants := #[repoAltThm],
      extraConstNames := #[], entries := #[] }}
    Lean.saveModuleData (dir / "DrvFRepoBadDup.olean") `Anneal.DrvFRepoBadDup {{
      isModule := false,
      imports := #[{{ module := `External.FRepoBad }}, {{ module := `Anneal.Helper }},
        {{ module := `Anneal.TheoryBadCopy }}],
      constNames := #[], constants := #[],
      extraConstNames := #[], entries := #[] }}
    Lean.saveModuleData (dir / "SysRepoBad.olean") `External.SysRepoBad {{
      isModule := false, imports := #[{{ module := `External.F0 }}],
      constNames := #[`External.Alt.t], constants := #[repoAltThm],
      extraConstNames := #[], entries := #[] }}
    Lean.saveModuleData (dir / "DrvSysRepoBadDup.olean") `Anneal.DrvSysRepoBadDup {{
      isModule := false,
      imports := #[{{ module := `External.SysRepoBad }}, {{ module := `Anneal.Helper }},
        {{ module := `Anneal.TheoryBadCopy }}],
      constNames := #[], constants := #[],
      extraConstNames := #[], entries := #[] }}
    Lean.saveModuleData (dir / "SysAlt2.olean") `External.SysAlt2 {{
      isModule := false,
      imports := #[{{ module := `External.F0 }}, {{ module := `External.SysHelper }}],
      constNames := #[`External.Alt.t], constants := #[altThm2],
      extraConstNames := #[], entries := #[] }}
    Lean.saveModuleData (dir / "DrvF1SysDup.olean") `Anneal.DrvF1SysDup {{
      isModule := false,
      imports := #[{{ module := `External.F1 }}, {{ module := `External.SysHelper }},
        {{ module := `External.SysAlt2 }}],
      constNames := #[], constants := #[],
      extraConstNames := #[], entries := #[] }}
    Lean.saveModuleData (dir / "TheoryRealized.olean") `Anneal.TheoryRealized {{
      isModule := false, imports := #[{{ module := `External.F0 }}, {{ module := `Anneal.Helper }}],
      constNames := #[`External.Alt.t], constants := #[repoAltThm],
      extraConstNames := #[], entries := #[] }}
    Lean.saveModuleData (dir / "FExtraCollide.olean") `External.FExtraCollide {{
      isModule := false, imports := #[{{ module := `External.F0 }}],
      constNames := #[], constants := #[],
      extraConstNames := #[`External.Alt.t], entries := #[] }}
    Lean.saveModuleData (dir / "SysExtraCollide.olean") `External.SysExtraCollide {{
      isModule := false, imports := #[{{ module := `External.F0 }}],
      constNames := #[], constants := #[],
      extraConstNames := #[`External.Alt.t], entries := #[] }}
    for (n, f) in [(`Anneal.Helper, "RepoH.olean"), (`External.FRepoBad, "FRepoBad.olean"),
        (`Anneal.DrvFRepoBad, "DrvFRepoBad.olean"),
        (`Anneal.TheoryBadCopy, "TheoryBadCopy.olean"),
        (`Anneal.DrvFRepoBadDup, "DrvFRepoBadDup.olean"),
        (`External.SysRepoBad, "SysRepoBad.olean"),
        (`Anneal.DrvSysRepoBadDup, "DrvSysRepoBadDup.olean"),
        (`External.SysAlt2, "SysAlt2.olean"),
        (`Anneal.DrvF1SysDup, "DrvF1SysDup.olean"),
        (`Anneal.TheoryRealized, "TheoryRealized.olean"),
        (`External.FExtraCollide, "FExtraCollide.olean"), (`External.SysExtraCollide, "SysExtraCollide.olean")] do
      arts := arts.insert n (Lean.ImportArtifacts.ofArrays #[#[dir / f], #[]])
"#,
        probe_dir.to_string_lossy()
    ));
}
