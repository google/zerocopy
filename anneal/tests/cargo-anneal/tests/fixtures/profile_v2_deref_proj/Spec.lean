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

def emptyMem : CallerMemory := ⟨[]⟩

private def zeroBytes (n : Nat) : List AllocByte :=
  List.replicate n (AllocByte.init 0 none)

def live4Mut : CallerMemory :=
  ⟨[{ allocId := 2, alignLog2 := 2, mutability := .mut,
      bytes := zeroBytes 4, live := true }]⟩

def live4Shared : CallerMemory :=
  ⟨[{ allocId := 2, alignLog2 := 2, mutability := .shared,
      bytes := zeroBytes 4, live := true }]⟩

def live2Mut : CallerMemory :=
  ⟨[{ allocId := 2, alignLog2 := 1, mutability := .mut,
      bytes := zeroBytes 2, live := true }]⟩

def dead8Mut : CallerMemory :=
  ⟨[{ allocId := 2, alignLog2 := 2, mutability := .mut,
      bytes := zeroBytes 8, live := false }]⟩

def live8MutAlign0 : CallerMemory :=
  ⟨[{ allocId := 2, alignLog2 := 0, mutability := .mut,
      bytes := zeroBytes 8, live := true }]⟩

def live8MutAlign2 : CallerMemory :=
  ⟨[{ allocId := 2, alignLog2 := 2, mutability := .mut,
      bytes := zeroBytes 8, live := true }]⟩

def live8SharedAlign0 : CallerMemory :=
  ⟨[{ allocId := 2, alignLog2 := 0, mutability := .shared,
      bytes := zeroBytes 8, live := true }]⟩

def live8SharedAlign2 : CallerMemory :=
  ⟨[{ allocId := 2, alignLog2 := 2, mutability := .shared,
      bytes := zeroBytes 8, live := true }]⟩

def live4Written99 : CallerMemory :=
  ⟨[{ allocId := 2, alignLog2 := 2, mutability := .mut,
      bytes := [AllocByte.init 99 none, AllocByte.init 0 none,
                AllocByte.init 0 none, AllocByte.init 0 none],
      live := true }]⟩

def live8Written99 : CallerMemory :=
  ⟨[{ allocId := 2, alignLog2 := 2, mutability := .mut,
      bytes := [AllocByte.init 99 none, AllocByte.init 0 none,
                AllocByte.init 0 none, AllocByte.init 0 none,
                AllocByte.init 0 none, AllocByte.init 0 none,
                AllocByte.init 0 none, AllocByte.init 0 none],
      live := true }]⟩

def u64Val (n : Nat) : Val :=
  .scalar ⟨.i64, false, BitVec.ofNat 128 n⟩

def u32Val (n : Nat) : Val :=
  .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩

def ptrQ (aid : Option AllocId) (off : Nat) (cm : CallerMemory) : Query :=
  { args := [.ptr ⟨aid, UInt64.ofNat off, .isize⟩], callerMem := cm }

def writeU32Q (aid : Option AllocId) (off : Nat) (v : Nat)
    (cm : CallerMemory) : Query :=
  { args := [.ptr ⟨aid, UInt64.ofNat off, .isize⟩, u32Val v],
    callerMem := cm }

def qTailReadValid : Query := ptrQ (some 2) 0 live4Shared
def qTailReadDangling : Query := ptrQ none 4 emptyMem
def qTailReadDead : Query := ptrQ (some 2) 0 dead8Mut
def qTailReadUndersized : Query := ptrQ (some 2) 0 live2Mut
def qTailReadOnePast : Query := ptrQ (some 2) 4 live4Mut

def qArrTailReadValid : Query := ptrQ (some 2) 0 live8SharedAlign2
def qArrTailReadDangling : Query := ptrQ none 4 emptyMem

def qHeadReadDangling : Query := ptrQ none 4 emptyMem
def qHeadReadLive : Query := ptrQ (some 2) 0 live4Shared
def qHeadReadOnePast : Query := ptrQ (some 2) 4 live4Mut

def qAddrAMisalignedConst : Query := ptrQ (some 2) 1 live8SharedAlign0
def qAddrAUndersized : Query := ptrQ (some 2) 0 live4Shared
def qAddrAOnePast : Query := ptrQ (some 2) 4 live4Mut
def qAddrADead : Query := ptrQ (some 2) 0 dead8Mut
def qAddrAMisalignedMut : Query := ptrQ (some 2) 1 live8MutAlign0
def qAddrBMisaligned : Query := ptrQ (some 2) 1 live8SharedAlign0
def qAddrBDead : Query := ptrQ (some 2) 0 dead8Mut
def qAddrArrElemMisaligned : Query := ptrQ (some 2) 1 live8SharedAlign0

def qReadFieldAValid : Query := ptrQ (some 2) 0 live4Written99
def qReadFieldAMisaligned : Query := ptrQ (some 2) 1 live8SharedAlign0

def qWriteFieldAUndersized : Query := writeU32Q (some 2) 0 99 live4Mut
def qWriteFieldAFull : Query := writeU32Q (some 2) 0 99 live8MutAlign2
def qWriteFieldAMisaligned : Query := writeU32Q (some 2) 1 99 live8MutAlign0
def qWriteTailZstValid : Query := ptrQ (some 2) 0 live4Mut
def qWriteTailZstDangling : Query := ptrQ none 4 emptyMem
def qWriteHeadZstDangling : Query := ptrQ none 4 emptyMem

def safetyPre (ident : String) (q : Query) : Prop :=
  if ident == "rust-path-v1::read_tail_zst" then
    q = qTailReadValid
  else if ident == "rust-path-v1::read_arr_tail_zst" then
    q = qArrTailReadValid
  else if ident == "rust-path-v1::read_head_zst" then
    q = qHeadReadDangling ∨ q = qHeadReadLive ∨ q = qHeadReadOnePast
  else if ident == "rust-path-v1::addr_of_field_a_const" then
    q = qAddrAMisalignedConst ∨ q = qAddrAUndersized ∨
      q = qAddrAOnePast ∨ q = qAddrADead
  else if ident == "rust-path-v1::addr_of_field_a_mut" then
    q = qAddrAMisalignedMut
  else if ident == "rust-path-v1::addr_of_field_b_const" then
    q = qAddrBMisaligned
  else if ident == "rust-path-v1::addr_of_arr_elem_const" then
    q = qAddrArrElemMisaligned
  else if ident == "rust-path-v1::read_field_a_direct" then
    q = qReadFieldAValid
  else if ident == "rust-path-v1::write_field_a" then
    q = qWriteFieldAUndersized ∨ q = qWriteFieldAFull
  else if ident == "rust-path-v1::write_tail_zst" then
    q = qWriteTailZstValid
  else if ident == "rust-path-v1::write_head_zst" then
    q = qWriteHeadZstDangling
  else
    False

def property (p : Program) : Prop :=
  -- Bug #1: 5/5 ZST-off>0 UB cases and 3/3 off=0 controls.
  BehaviorV2 (entryProgForBody p 0) qTailReadValid
    (TerminalOut.returned ⟨u64Val 42, live4Shared⟩) ∧
  ReachesResultV2 (entryProgForBody p 0) qTailReadDangling
    (.fault .undefined) ∧
  ReachesResultV2 (entryProgForBody p 0) qTailReadDead
    (.fault .undefined) ∧
  ReachesResultV2 (entryProgForBody p 0) qTailReadUndersized
    (.fault .undefined) ∧
  ReachesResultV2 (entryProgForBody p 0) qTailReadOnePast
    (.fault .undefined) ∧
  BehaviorV2 (entryProgForBody p 1) qArrTailReadValid
    (TerminalOut.returned ⟨u64Val 43, live8SharedAlign2⟩) ∧
  ReachesResultV2 (entryProgForBody p 1) qArrTailReadDangling
    (.fault .undefined) ∧
  BehaviorV2 (entryProgForBody p 2) qHeadReadDangling
    (TerminalOut.returned ⟨u64Val 44, emptyMem⟩) ∧
  BehaviorV2 (entryProgForBody p 2) qHeadReadLive
    (TerminalOut.returned ⟨u64Val 44, live4Shared⟩) ∧
  BehaviorV2 (entryProgForBody p 2) qHeadReadOnePast
    (TerminalOut.returned ⟨u64Val 44, live4Mut⟩) ∧
  -- Bug #2: 7/7 `&raw (*p).f` valid cases and 2/2 UB controls.
  BehaviorV2 (entryProgForBody p 3) qAddrAMisalignedConst
    (TerminalOut.returned ⟨.ptr ⟨some 2, 1, .isize⟩, live8SharedAlign0⟩) ∧
  BehaviorV2 (entryProgForBody p 3) qAddrAUndersized
    (TerminalOut.returned ⟨.ptr ⟨some 2, 0, .isize⟩, live4Shared⟩) ∧
  BehaviorV2 (entryProgForBody p 3) qAddrAOnePast
    (TerminalOut.returned ⟨.ptr ⟨some 2, 4, .isize⟩, live4Mut⟩) ∧
  BehaviorV2 (entryProgForBody p 3) qAddrADead
    (TerminalOut.returned ⟨.ptr ⟨some 2, 0, .isize⟩, dead8Mut⟩) ∧
  BehaviorV2 (entryProgForBody p 4) qAddrAMisalignedMut
    (TerminalOut.returned ⟨.ptr ⟨some 2, 1, .isize⟩, live8MutAlign0⟩) ∧
  BehaviorV2 (entryProgForBody p 5) qAddrBMisaligned
    (TerminalOut.returned ⟨.ptr ⟨some 2, 5, .isize⟩, live8SharedAlign0⟩) ∧
  ReachesResultV2 (entryProgForBody p 5) qAddrBDead
    (.fault .undefined) ∧
  BehaviorV2 (entryProgForBody p 6) qAddrArrElemMisaligned
    (TerminalOut.returned ⟨.ptr ⟨some 2, 1, .isize⟩, live8SharedAlign0⟩) ∧
  BehaviorV2 (entryProgForBody p 7) qReadFieldAValid
    (TerminalOut.returned ⟨u32Val 99, live4Written99⟩) ∧
  ReachesResultV2 (entryProgForBody p 7) qReadFieldAMisaligned
    (.fault .undefined) ∧
  -- Bug #3: `writePlaceDestV2` valid writes and 2/2 UB controls.
  BehaviorV2 (entryProgForBody p 8) qWriteFieldAUndersized
    (TerminalOut.returned ⟨u32Val 99, live4Written99⟩) ∧
  BehaviorV2 (entryProgForBody p 8) qWriteFieldAFull
    (TerminalOut.returned ⟨u32Val 99, live8Written99⟩) ∧
  ReachesResultV2 (entryProgForBody p 8) qWriteFieldAMisaligned
    (.fault .undefined) ∧
  BehaviorV2 (entryProgForBody p 9) qWriteTailZstValid
    (TerminalOut.returned ⟨u64Val 55, live4Mut⟩) ∧
  ReachesResultV2 (entryProgForBody p 9) qWriteTailZstDangling
    (.fault .undefined) ∧
  BehaviorV2 (entryProgForBody p 10) qWriteHeadZstDangling
    (TerminalOut.returned ⟨u64Val 56, emptyMem⟩) ∧
  -- __EXTRA_CLAIM__ placeholder replaced in negative test twins.
  True

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
