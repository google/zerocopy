-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

def rodataEmptyAlloc : Allocation :=
  { allocId := 1, alignLog2 := 0, mutability := .shared, live := true,
    bytes := [] }

def rodataByteAlloc : Allocation :=
  { allocId := 1, alignLog2 := 0, mutability := .shared, live := true,
    bytes := [AllocByte.init 42 none] }

def qRoEmptySlice : Query :=
  { args := [.slicePtr ⟨some 1, 0, .isize⟩ 0],
    callerMem := ⟨[rodataEmptyAlloc]⟩ }

def qRoUnitRef : Query :=
  { args := [.ptr ⟨some 1, 0, .isize⟩],
    callerMem := ⟨[rodataEmptyAlloc]⟩ }

def safetyPre (_ : String) (_ : Query) : Prop := True

def property (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 0,
        Trusted.MirSemantics.getElem? p.bodies 1 with
  | some body0, some body1 =>
    ValidEntryArgsV2 body0 qRoEmptySlice ∧
    BehaviorV2 (entryProgForBody p 0) qRoEmptySlice
      (.returned ⟨.scalar ⟨.isize, false, BitVec.ofNat 128 0⟩,
        qRoEmptySlice.callerMem⟩) ∧
    ValidEntryArgsV2 body1 qRoUnitRef ∧
    BehaviorV2 (entryProgForBody p 1) qRoUnitRef
      (.returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 0⟩,
        qRoUnitRef.callerMem⟩) ∧
    refValidInMem ⟨2, [rodataByteAlloc]⟩ .mut (.slice (.int .i8 false))
      (.slicePtr ⟨some 1, 0, .isize⟩ 1) = .error .undefined ∧
    refValidInMem ⟨2, [rodataByteAlloc]⟩ .mut (.int .i8 false)
      (.ptr ⟨some 1, 0, .isize⟩) = .error .undefined
  | _, _ => False

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
