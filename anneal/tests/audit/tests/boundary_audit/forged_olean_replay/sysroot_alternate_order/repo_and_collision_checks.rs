// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Repository-edge masking, realized-theorem sharing, and
//! `extraConstNames` collision checks for `checks_sysroot_alternate_order`.

/// Appends Pass-1 and Pass-2 repo-alternate, sysroot-masking, realization,
/// and `extraConstNames` collision assertions to `probe_src`.
pub(super) fn append_repo_and_collision_checks(probe_src: &mut String) {
    probe_src.push_str(
        r#"    let p2SharedRoles : Std.HashMap Lean.Name TrustedBoundary.CorrOrigin :=
      Std.HashMap.ofList [
        (`External.F0, .foundation),
        (`Anneal.Helper, .repo .theory)]
    let p2BadRoles := p2SharedRoles
      |>.insert `External.FRepoBad .foundation
      |>.insert `Anneal.DrvFRepoBad (.repo .theory)
    let p1SharedRoles : Std.HashMap Lean.Name TrustedBoundary.RepoOrigin :=
      Std.HashMap.ofList [
        (`External.F0, .foundation),
        (`Anneal.Helper, .repo .theory)]
    let p1BadRoles := p1SharedRoles
      |>.insert `External.FRepoBad .foundation
      |>.insert `Anneal.DrvFRepoBad (.repo .theory)
    let envFRepoBad ← Lean.importModules #[{ module := `Anneal.DrvFRepoBad }] {}
      (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private) (arts := arts)
    let envFRepoBad ← TrustedBoundary.finalizeImportedEnv envFRepoBad
    for label in ["pass1", "pass2"] do
      let fBadRejected ← try
        if label == "pass1" then
          discard <| TrustedBoundary.verifyAndCollectLocals envFRepoBad p1BadRoles
        else
          discard <| TrustedBoundary.verifyAndCollectCorrLocals envFRepoBad p2BadRoles {}
        pure false
      catch err =>
        unless err.toString.startsWith
            "policy:authority violation: External.Alt.t references Anneal.Helper.t" do
          throw err
        pure true
      unless fBadRejected do
        throw <| IO.userError s!"{label} foundation alternate referencing repo was accepted"
    let p1BadDupRoles := p1SharedRoles
      |>.insert `External.FRepoBad .foundation
      |>.insert `Anneal.TheoryBadCopy (.repo .theory)
      |>.insert `Anneal.DrvFRepoBadDup (.repo .theory)
    let p2BadDupRoles := p2SharedRoles
      |>.insert `External.FRepoBad .foundation
      |>.insert `Anneal.TheoryBadCopy (.repo .theory)
      |>.insert `Anneal.DrvFRepoBadDup (.repo .theory)
    let envFRepoBadDup ← Lean.importModules #[{ module := `Anneal.DrvFRepoBadDup }] {}
      (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private) (arts := arts)
    let envFRepoBadDup ← TrustedBoundary.finalizeImportedEnv envFRepoBadDup
    for label in ["pass1-dup", "pass2-dup"] do
      let fBadDupRejected ← try
        if label == "pass1-dup" then
          discard <| TrustedBoundary.verifyAndCollectLocals envFRepoBadDup p1BadDupRoles
        else
          discard <| TrustedBoundary.verifyAndCollectCorrLocals envFRepoBadDup p2BadDupRoles {}
        pure false
      catch err =>
        unless err.toString.startsWith
            "policy:authority violation: External.Alt.t references Anneal.Helper.t" do
          throw err
        pure true
      unless fBadDupRejected do
        throw <| IO.userError s!"{label} trailing repo copy masked foundation violation"
    let p2SysRepoDupRoles := p2SharedRoles
      |>.insert `External.SysRepoBad .sysrootFoundation
      |>.insert `Anneal.TheoryBadCopy (.repo .theory)
      |>.insert `Anneal.DrvSysRepoBadDup (.repo .theory)
    let envSysRepoBadDup ← Lean.importModules #[{ module := `Anneal.DrvSysRepoBadDup }] {}
      (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private) (arts := arts)
    let envSysRepoBadDup ← TrustedBoundary.finalizeImportedEnv envSysRepoBadDup
    let sysDupRejected ← try
      discard <| TrustedBoundary.verifyAndCollectCorrLocals envSysRepoBadDup p2SysRepoDupRoles {}
      pure false
    catch err =>
      unless err.toString.startsWith
          "policy:authority violation: External.Alt.t references Anneal.Helper.t" do
        throw err
      pure true
    unless sysDupRejected do
      throw <| IO.userError "pass2 trailing repo copy masked sysrootFoundation violation"
    let p2F1SysDupRoles : Std.HashMap Lean.Name TrustedBoundary.CorrOrigin :=
      Std.HashMap.ofList [
        (`External.F0, .foundation),
        (`External.SysHelper, .sysrootFoundation),
        (`External.F1, .foundation),
        (`External.SysAlt2, .sysrootFoundation),
        (`Anneal.DrvF1SysDup, .repo .theory)]
    let envF1SysDup ← Lean.importModules #[{ module := `Anneal.DrvF1SysDup }] {}
      (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private) (arts := arts)
    let envF1SysDup ← TrustedBoundary.finalizeImportedEnv envF1SysDup
    let f1SysDupRejected ← try
      discard <| TrustedBoundary.verifyAndCollectCorrLocals envF1SysDup p2F1SysDupRoles {}
      pure false
    catch err =>
      unless err.toString.startsWith
          "policy:authority violation: External.Alt.t references External.SysHelper.t" do
        throw err
      pure true
    unless f1SysDupRejected do
      throw <| IO.userError "pass2 trailing sysroot copy masked foundation violation"
    let envRepoOk ← Lean.importModules #[{ module := `Anneal.TheoryRealized }] {}
      (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private) (arts := arts)
    let envRepoOk ← TrustedBoundary.finalizeImportedEnv envRepoOk
    let (_, _, _, p1Alts, _) ← TrustedBoundary.verifyAndCollectLocals envRepoOk
      (p1SharedRoles.insert `Anneal.TheoryRealized (.repo .theory))
    unless p1Alts.size == 2 do
      throw <| IO.userError s!"expected 2 Pass-1 alternates for .repo .theory realization, got {p1Alts.size}"
    let (_, _, _, p2RepoAlts, p2VendorAlts, _, _) ← TrustedBoundary.verifyAndCollectCorrLocals envRepoOk
      (p2SharedRoles.insert `Anneal.TheoryRealized (.repo .theory))
      {}
    unless p2VendorAlts.size == 1 && p2RepoAlts.size == 1 do
      throw <| IO.userError s!"expected 1 vendor + 1 repo alternate, got {p2VendorAlts.size}/{p2RepoAlts.size}"
    let envFExtra ← Lean.importModules #[{ module := `External.FExtraCollide }] {}
      (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private) (arts := arts)
    let envFExtra ← TrustedBoundary.finalizeImportedEnv envFExtra
    let p1FExtraBad ← try
      discard <| TrustedBoundary.verifyAndCollectLocals envFExtra
        (Std.HashMap.ofList [(`External.F0, .foundation), (`External.FExtraCollide, .foundation)])
      pure false
    catch err =>
      unless err.toString == "policy:uninventoried kernel compiler helper External.Alt.t" do
        throw err
      pure true
    unless p1FExtraBad do
      throw <| IO.userError "Pass-1 foundation extraConstNames collision with earlier module was accepted"
    let p2FExtraBad ← try
      discard <| TrustedBoundary.verifyAndCollectCorrLocals envFExtra
        (Std.HashMap.ofList [(`External.F0, .foundation), (`External.FExtraCollide, .foundation)]) {}
      pure false
    catch err =>
      unless err.toString == "policy:uninventoried kernel compiler helper External.Alt.t" do
        throw err
      pure true
    unless p2FExtraBad do
      throw <| IO.userError "Pass-2 foundation extraConstNames collision with earlier module was accepted"
    let envSysExtra ← Lean.importModules #[{ module := `External.SysExtraCollide }] {}
      (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private) (arts := arts)
    let envSysExtra ← TrustedBoundary.finalizeImportedEnv envSysExtra
    let p2SysExtraBad ← try
      discard <| TrustedBoundary.verifyAndCollectCorrLocals envSysExtra
        (Std.HashMap.ofList [(`External.F0, .foundation), (`External.SysExtraCollide, .sysrootFoundation)]) {}
      pure false
    catch err =>
      unless err.toString == "policy:uninventoried kernel compiler helper External.Alt.t" do
        throw err
      pure true
    unless p2SysExtraBad do
      throw <| IO.userError "Pass-2 sysrootFoundation extraConstNames collision with earlier module was accepted"
"#,
    );
}
