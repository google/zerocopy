// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Forged `.olean` fixtures for Pass 1 target-root and panic-ref audits.

pub(super) const FORGED_CASES: &[(&str, &[&str], &str, &str)] = &[
    (
        "Anneal.ForgeSquatProof",
        &[],
        "prelude\nimport Init.Core\ntheorem Proof.verify : True := True.intro\n",
        "in reserved kernel namespace Proof",
    ),
    (
        "Anneal.ForgeSquatIncorrectnessCheck",
        &[],
        "prelude\nimport Init.Core\ntheorem IncorrectnessCheck.verified : True := True.intro\n",
        "in reserved kernel namespace IncorrectnessCheck",
    ),
    (
        "Anneal.ForgeSquatIncorrectnessExpected",
        &[],
        "prelude\nimport Init.Core\ndef IncorrectnessExpected.claim : Prop := True\n",
        "in reserved kernel namespace IncorrectnessExpected",
    ),
    (
        "Anneal.ForgeSquatSpec",
        &[],
        "prelude\nimport Init.Core\ndef Spec.targetSpec : Prop := True\n",
        "in reserved kernel namespace Spec",
    ),
    (
        "Anneal.ForgeSquatSpecs",
        &[],
        "prelude\nimport Init.Core\ndef Specs.helper : Prop := True\n",
        "in reserved kernel namespace Specs",
    ),
    (
        "Anneal.ForgeExportSpecAlias",
        &[],
        "prelude\nimport Init.Core\n\
             namespace Anneal.Foo.Spec\ndef targetSpec : Prop := True\nend Anneal.Foo.Spec\n\
             export Anneal.Foo (Spec.targetSpec)\n",
        "cannot export alias Spec.targetSpec in reserved kernel namespace Spec",
    ),
    (
        "Anneal.ForgePanicCore",
        &[],
        "prelude\nimport Init.Core\ndef Anneal.ForgePanicCore.x : Nat := panicCore \"p\"\n",
        "disallowed reference panicCore",
    ),
    (
        "Anneal.ForgePanic",
        &[],
        "prelude\nimport Init.Core\ndef Anneal.ForgePanic.x : Nat := panic \"p\"\n",
        "disallowed reference panic",
    ),
    (
        "Anneal.ForgePanicWithPos",
        &["Init.Util", "Init.NotationExtra"],
        "prelude\nimport Init.Util\nimport Init.NotationExtra\n\
             def Anneal.ForgePanicWithPos.x : Nat := panicWithPos \"m\" 1 1 \"p\"\n",
        "disallowed reference panicWithPos",
    ),
    (
        "Anneal.ForgePanicWithPosWithDecl",
        &["Init.Util", "Init.NotationExtra"],
        "prelude\nimport Init.Util\nimport Init.NotationExtra\n\
             def Anneal.ForgePanicWithPosWithDecl.x : Nat := panicWithPosWithDecl \"m\" \"d\" 1 1 \"p\"\n",
        "disallowed reference panicWithPosWithDecl",
    ),
    (
        "Anneal.ForgeOutOfBounds",
        &["Init.GetElem", "Init.NotationExtra"],
        "prelude\nimport Init.GetElem\nimport Init.NotationExtra\n\
             def Anneal.ForgeOutOfBounds.x : Nat := outOfBounds\n",
        "disallowed reference outOfBounds",
    ),
    (
        "Anneal.ForgeGetElemBang",
        &["Init.GetElem", "Init.Data.Array.Basic", "Init.NotationExtra"],
        "prelude\nimport Init.GetElem\nimport Init.Data.Array.Basic\nimport Init.NotationExtra\n\
             def Anneal.ForgeGetElemBang.x (xs : Array Nat) (i : Nat) : Nat := GetElem?.getElem! xs i\n",
        "disallowed reference GetElem?.getElem!",
    ),
    (
        "Anneal.ForgeListGetBangDef",
        &["Init.GetElem", "Init.NotationExtra"],
        "prelude\nimport Init.GetElem\nimport Init.NotationExtra\n\
             def Anneal.ForgeListGetBangDef.x (xs : List Nat) (i : Nat) : Nat := List.get!Internal xs i\n",
        "disallowed reference List.get!Internal",
    ),
    (
        "Anneal.ForgeListGetBangThmType",
        &["Init.GetElem", "Init.NotationExtra"],
        "prelude\nimport Init.GetElem\nimport Init.NotationExtra\n\
             theorem Anneal.ForgeListGetBangThmType.x : List.get!Internal [1] 0 = 1 := rfl\n",
        "disallowed reference List.get!Internal",
    ),
    (
        "Anneal.ForgePanicInThmProof",
        &[],
        "prelude\nimport Init.Core\n\
             theorem Anneal.ForgePanicInThmProof.x : (0 : Nat) = 0 := Eq.refl (panicCore \"p\")\n",
        "disallowed reference panicCore",
    ),
    (
        "Anneal.ForgeWithPtrAddr",
        &["Init.Util"],
        "prelude\nimport Init.Util\n\
             def Anneal.ForgeWithPtrAddr.x (n : Nat) : Nat := withPtrAddr n (fun _ => n) (fun _ _ => rfl)\n",
        "disallowed reference withPtrAddr",
    ),
    (
        "Anneal.ForgeWithPtrEq",
        &["Init.Util", "Init.Data.Nat.Basic"],
        "prelude\nimport Init.Util\nimport Init.Data.Nat.Basic\n\
             def Anneal.ForgeWithPtrEq.x (a b : Nat) : Bool := withPtrEq a b (fun _ => Nat.beq a b) (fun h => h ▸ Nat.beq_refl a)\n",
        "disallowed reference withPtrEq",
    ),
    (
        "Anneal.ForgeWithPtrEqDecEq",
        &["Init.Util", "Init.Data.Nat.Basic"],
        "prelude\nimport Init.Util\nimport Init.Data.Nat.Basic\n\
             def Anneal.ForgeWithPtrEqDecEq.x (a b : Nat) : Decidable (a = b) := withPtrEqDecEq a b (fun _ => inferInstance)\n",
        "disallowed reference withPtrEqDecEq",
    ),
    (
        "Anneal.ForgePanicPreresolvedAuto",
        &[],
        "prelude\nimport Init.Core\n\
             def Anneal.ForgePanicPreresolvedAuto.f._auto_1 : Lean.Syntax :=\n  \
               Lean.Syntax.ident Lean.SourceInfo.none (String.toRawSubstring \"x\")\n    \
                 (Lean.Name.mkStr1 \"x\")\n    \
                 (List.cons (Lean.Syntax.Preresolved.decl (Lean.Name.mkStr1 \"panicCore\") List.nil) List.nil)\n\
             def Anneal.ForgePanicPreresolvedAuto.f (_h : autoParam (0 = 0) Anneal.ForgePanicPreresolvedAuto.f._auto_1) : Nat := 0\n",
        "disallowed reference x",
    ),
    (
        "Anneal.ForgeBangPreresolvedAuto",
        &[],
        "prelude\nimport Init.Core\n\
             def Anneal.ForgeBangPreresolvedAuto.f._auto_1 : Lean.Syntax :=\n  \
               Lean.Syntax.ident Lean.SourceInfo.none (String.toRawSubstring \"x\")\n    \
                 (Lean.Name.mkStr1 \"x\")\n    \
                 (List.cons (Lean.Syntax.Preresolved.decl (Lean.Name.mkStr2 \"GetElem?\" \"getElem!\") List.nil) List.nil)\n\
             def Anneal.ForgeBangPreresolvedAuto.f (_h : autoParam (0 = 0) Anneal.ForgeBangPreresolvedAuto.f._auto_1) : Nat := 0\n",
        "disallowed reference x",
    ),
];
