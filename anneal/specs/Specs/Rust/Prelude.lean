-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Trusted.MirSemantics
public import Trusted.Framework.Bridge

@[expose] public section

namespace Specs.Rust.Prelude

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

/-- Canonical primitive integer decoder (`0` `ModelView` law tax on primitives
and container elements). -/
@[reducible] noncomputable def specDecodeInt
    (_w__anneal : IntWidth) (_signed__anneal : Bool)
    (_v__anneal : Val) (_cm__anneal : CallerMemory) : Option Int :=
  if checkValV2 _v__anneal (.int _w__anneal _signed__anneal) then
    match _v__anneal with
    | .scalar _s__anneal => some (decodeScalar _s__anneal)
    | _ => none
  else
    none

/-- Canonical primitive `bool` decoder (`0` `ModelView` law tax). -/
@[reducible] def specDecodeBool
    (_v__anneal : Val) (_cm__anneal : CallerMemory) : Option Bool :=
  match _v__anneal with
  | .bool _b__anneal => some _b__anneal
  | _ => none

/-- Canonical primitive `char` decoder (`0` `ModelView` law tax). -/
@[reducible] def specDecodeChar
    (_v__anneal : Val) (_cm__anneal : CallerMemory) : Option Char :=
  match _v__anneal with
  | .char _c__anneal => some _c__anneal
  | _ => none

/-- Canonical primitive `()` / ZST unit decoder (`0` `ModelView` law tax). -/
@[reducible] def specDecodeUnit
    (_v__anneal : Val) (_cm__anneal : CallerMemory) : Option Unit :=
  match _v__anneal with
  | .unit | .tuple [] => some ()
  | _ => none

/-- Canonical `Option<T>` structural decoder combinator. -/
@[reducible] noncomputable def specDecodeOption {_α__anneal : Type}
    (_dec__anneal : Val → CallerMemory → Option _α__anneal)
    (_v__anneal : Val) (_cm__anneal : CallerMemory) :
    Option (Option _α__anneal) :=
  match _v__anneal with
  | .optionVal none => some none
  | .optionVal (some _inner__anneal) =>
    match _dec__anneal _inner__anneal _cm__anneal with
    | some _a__anneal => some (some _a__anneal)
    | none => none
  | _ => none

/-- Canonical binary tuple `(A, B)` structural decoder combinator. -/
@[reducible] noncomputable def specDecodePair {_α__anneal _β__anneal : Type}
    (_decA__anneal : Val → CallerMemory → Option _α__anneal)
    (_decB__anneal : Val → CallerMemory → Option _β__anneal)
    (_v__anneal : Val) (_cm__anneal : CallerMemory) :
    Option (_α__anneal × _β__anneal) :=
  match _v__anneal with
  | .tuple [_va__anneal, _vb__anneal] =>
    match _decA__anneal _va__anneal _cm__anneal,
        _decB__anneal _vb__anneal _cm__anneal with
    | some _a__anneal, some _b__anneal => some (_a__anneal, _b__anneal)
    | _, _ => none
  | _ => none

/-- Closed-instantiation `0`-TCB `Type 0` trait specification bundle. -/
structure TraitSpecBundle (W I : Type) : Type where
  witnessTy     : MirTy
  witnessDecode : Val → CallerMemory → Option W
  witnessInv    : W → Prop
  laws          : I → Prop
  methods       : I → List (MirSignature × FnContract Query Val CallerMemory)

/-- Closed-instantiation trait specification realizability law, certifying an
inhabited witness model and a law-satisfying instance whose method contracts
all satisfy `SigStubRealizableV2`. -/
def TraitSpecLaw {W I : Type} (B : TraitSpecBundle W I) : Prop :=
  (∃ _cm__anneal _v__anneal _w__anneal,
    SpecValidValV2 B.witnessTy _v__anneal _cm__anneal ∧
    B.witnessDecode _v__anneal _cm__anneal = some _w__anneal ∧
    B.witnessInv _w__anneal) ∧
  (∃ _inst__anneal : I, B.laws _inst__anneal ∧
    ∀ _m__anneal, _m__anneal ∈ B.methods _inst__anneal →
      SigStubRealizableV2 _m__anneal.1 _m__anneal.2)

end Specs.Rust.Prelude

end
