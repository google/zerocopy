-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.BitVec.BasicAux
public import Init.Data.UInt.BasicAux
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Layout
public import Trusted.MirSemantics.Memory
public import Trusted.MirSemantics.Bytes
public import Anneal.InitLemmas
public import Anneal.Generic.MemFrameExt

@[expose] public section

/-!
# Signature-List-Generic Open Trait-Call Framing
(`Anneal.Generic.TraitCallFrame`)

Standalone `anneal/theory/` (`prelude` + locked `Init.*` +
`Trusted.MirSemantics`, `0` `._unsafe_rec`) framing model over
`Trusted.MirSemantics` `MemoryState` and `CallerMemory` for span-projected
trait-call memory updates.

Note on operational connection: the definitions in this module
(`OpenTraitCallSpan`, `projectTraitCallMem`, `mergeTraitCallMem`,
`OpenCallArgDesc`, `OpenCallArgDesc.extractSpans`, and `extractDescListSpans`)
are standalone `theory/` helpers defined here; they are not wired into
`Trusted.MirSemantics` or `Anneal.Generic.OpenSemantics`
(`AssumeGuaranteeTraitCall` and `concreteTraitCallStep` do not perform span
projection or post-call memory merge). Any proof connecting these lemmas to an
operational step relation must establish that bridge explicitly.

1. **Access Spans, Projection, & Write-Back Merge:** Defines
   `OpenTraitCallSpan`, `openTraitSpansCompatible`,
   `openTraitSpansHasWrRoOverlap`, `projectTraitCallMem`, and
   `mergeTraitCallMem` (shared-span invariance, writable-window bounds, byte
   provenance checks, fresh-id remapping, and unprojected frame preservation).
2. **Signature-List Argument Descriptors (`OpenCallArgDesc`):** Represents mixed
   open/closed argument lists via `sharedParamRef` (`&P`), `mutParamRef`
   (`&mut H`), `closedSliceRef` (`&[uN]` / `&mut [uN]`), and `closedScalar`
   (`u64`, `usize`, `bool`, etc.).
3. **Arity-Generic Structural-Induction Framing Theorems:** Proves span
   extraction, read-only and mutable-head compatibility, projected memory
   validity, read-only merge identity (`cm' = callCm → mem2 = mem1`),
   unprojected caller allocation preservation, and single-mutable-window
   write-back (`[&mut H, ...]` preserving `MemFrameExt (keepExcept aidH)` and
   post-call argument validity) by induction over `List OpenCallArgDesc`.
-/

namespace Anneal.Generic

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-! ## 1. Open Trait-Call Spans, Compatibility, Projection, & Merge -/

/-- Memory access span extracted from an open or closed trait-call argument:
`isMut` tracks exclusive borrow disjointness, `isWritable` tracks byte
mutability (`isMut || hasUnsafeCell`), and `isOwnedHeap` marks owned heap
buffers whose liveness the callee may consume. -/
structure OpenTraitCallSpan where
  isMut : Bool
  isWritable : Bool
  isOwnedHeap : Bool
  allocId : AllocId
  offset : Nat
  size : Nat

/-- Pairwise UB-aliasing and heap-ownership compatibility of two spans. -/
noncomputable def openTraitSpanPairOk (a b : OpenTraitCallSpan) : Bool :=
  let rawOk :=
    spanDisjoint (a.isMut, a.allocId, a.offset, a.size)
      (b.isMut, b.allocId, b.offset, b.size)
  let heapOk :=
    !(a.isOwnedHeap || b.isOwnedHeap) || !Nat.beq a.allocId b.allocId
  rawOk && heapOk

noncomputable def openTraitSpanOkWith (a : OpenTraitCallSpan) :
    List OpenTraitCallSpan → Bool
  | [] => true
  | b :: rest => openTraitSpanPairOk a b && openTraitSpanOkWith a rest

/-- Pairwise compatibility across all argument spans at a trait call site. -/
noncomputable def openTraitSpansCompatible : List OpenTraitCallSpan → Bool
  | [] => true
  | a :: rest => openTraitSpanOkWith a rest && openTraitSpansCompatible rest

/-- Whether two shared spans overlap on a non-empty byte range while one is
writable (`UnsafeCell`) and the other is read-only. -/
noncomputable def openTraitSpanPairWrRoOverlap
    (a b : OpenTraitCallSpan) : Bool :=
  !a.isMut && !b.isMut && (a.isWritable != b.isWritable) &&
    Nat.beq a.allocId b.allocId && !Nat.beq a.size 0 && !Nat.beq b.size 0 &&
    !(Nat.ble (a.offset + a.size) b.offset ||
      Nat.ble (b.offset + b.size) a.offset)

noncomputable def openTraitSpanWrRoWith (a : OpenTraitCallSpan) :
    List OpenTraitCallSpan → Bool
  | [] => false
  | b :: rest =>
    openTraitSpanPairWrRoOverlap a b || openTraitSpanWrRoWith a rest

/-- Whether any pair of spans in the list has an unsupported shared
writable/read-only overlap. -/
noncomputable def openTraitSpansHasWrRoOverlap : List OpenTraitCallSpan → Bool
  | [] => false
  | a :: rest =>
    openTraitSpanWrRoWith a rest || openTraitSpansHasWrRoOverlap rest

/-- Project caller memory for an open trait call: retain only allocations in
`mem` referenced by `spans`, in `mem.allocations` order. -/
noncomputable def projectTraitCallMem (mem : MemoryState)
    (spans : List OpenTraitCallSpan) : CallerMemory :=
  ⟨mem.allocations.filter (fun a =>
    spans.any (fun sp => Nat.beq sp.allocId a.allocId))⟩

/-- Structural equality on `AllocByte` including provenance `AllocId`. -/
noncomputable def allocByteBeq : AllocByte → AllocByte → Bool
  | .uninit, .uninit => true
  | .init b1 p1, .init b2 p2 =>
    Nat.beq b1.toNat b2.toNat &&
      match p1, p2 with
      | none, none => true
      | some id1, some id2 => Nat.beq id1 id2
      | _, _ => false
  | _, _ => false

/-- Structural equality on `List AllocByte`. -/
noncomputable def allocBytesBeq : List AllocByte → List AllocByte → Bool
  | [], [] => true
  | b1 :: r1, b2 :: r2 => allocByteBeq b1 b2 && allocBytesBeq r1 r2
  | _, _ => false

/-- Advance `cur` past `a.allocId` and every byte-provenance id in `allocs`. -/
noncomputable def nextAllocIdAfterAllocs (cur : AllocId) :
    List Allocation → AllocId
  | [] => cur
  | a :: rest =>
    let hi := Nat.max a.allocId (maxByteProvAllocId a.bytes)
    nextAllocIdAfterAllocs (Nat.max cur (hi + 1)) rest

noncomputable def remapTraitAllocId (tbl : List (AllocId × AllocId))
    (aid : AllocId) : AllocId :=
  match tbl with
  | [] => aid
  | (oldId, newId) :: rest =>
    if Nat.beq oldId aid then newId else remapTraitAllocId rest aid

noncomputable def remapTraitAllocBytes (tbl : List (AllocId × AllocId))
    (bs : List AllocByte) : List AllocByte :=
  match tbl with
  | [] => bs
  | _ =>
    bs.map (fun b =>
      match b with
      | .uninit => .uninit
      | .init byte none => .init byte none
      | .init byte (some aid) =>
        .init byte (some (remapTraitAllocId tbl aid)))

noncomputable def remapChangedTraitAllocBytes
    (tbl : List (AllocId × AllocId)) :
    List AllocByte → List AllocByte → List AllocByte
  | [], _ => []
  | b1 :: r1, b2 :: r2 =>
    let b' :=
      if allocByteBeq b1 b2 then b1
      else
        match b2 with
        | .uninit => .uninit
        | .init byte none => .init byte none
        | .init byte (some aid) =>
          .init byte (some (remapTraitAllocId tbl aid))
    b' :: remapChangedTraitAllocBytes tbl r1 r2
  | bs1, [] => bs1

noncomputable def remapTraitPtrVal (tbl : List (AllocId × AllocId))
    (p : PtrVal) : PtrVal :=
  match p.allocId with
  | none => p
  | some aid => { p with allocId := some (remapTraitAllocId tbl aid) }

mutual
  noncomputable def remapTraitValCore (tbl : List (AllocId × AllocId)) :
      Val → Val
    | .ptr p => .ptr (remapTraitPtrVal tbl p)
    | .slicePtr p len => .slicePtr (remapTraitPtrVal tbl p) len
    | .vec p cap len => .vec (remapTraitPtrVal tbl p) cap len
    | .boxPtr p optLen => .boxPtr (remapTraitPtrVal tbl p) optLen
    | .optionVal (some iv) => .optionVal (some (remapTraitValCore tbl iv))
    | .tuple vs => .tuple (remapTraitValListCore tbl vs)
    | .array vs => .array (remapTraitValListCore tbl vs)
    | .bytes bs => .bytes (remapTraitAllocBytes tbl bs)
    | other => other

  noncomputable def remapTraitValListCore (tbl : List (AllocId × AllocId)) :
      List Val → List Val
    | [] => []
    | v :: vs => remapTraitValCore tbl v :: remapTraitValListCore tbl vs
end

noncomputable def remapTraitVal (tbl : List (AllocId × AllocId))
    (v : Val) : Val :=
  match tbl with
  | [] => v
  | _ => remapTraitValCore tbl v

noncomputable def byteInWritableTraitSpan (spans : List OpenTraitCallSpan)
    (aid : AllocId) (i : Nat) : Bool :=
  spans.any (fun sp =>
    sp.isWritable && Nat.beq sp.allocId aid &&
      Nat.ble sp.offset i && Nat.blt i (sp.offset + sp.size))

noncomputable def allocByteProvOk (allocs : List Allocation) :
    AllocByte → Bool
  | .init _ (some aid) => (findAllocation aid allocs).isSome
  | _ => true

noncomputable def bytesProvInTraitAllocs (allocs : List Allocation) :
    List AllocByte → Bool
  | [] => true
  | b :: rest => allocByteProvOk allocs b && bytesProvInTraitAllocs allocs rest

noncomputable def checkTraitAllocByteUpdates (spans : List OpenTraitCallSpan)
    (cmAllocs : List Allocation) (aid : AllocId) (isAllocMut : Bool) :
    Nat → List AllocByte → List AllocByte → Option Bool
  | _, [], [] => some false
  | i, b1 :: r1, b2 :: r2 =>
    if allocByteBeq b1 b2 then
      checkTraitAllocByteUpdates spans cmAllocs aid isAllocMut (i + 1) r1 r2
    else if isAllocMut && byteInWritableTraitSpan spans aid i &&
        allocByteProvOk cmAllocs b2 then
      match checkTraitAllocByteUpdates spans cmAllocs aid isAllocMut
          (i + 1) r1 r2 with
      | some _ => some true
      | none => none
    else
      none
  | _, _, _ => none

/-- Shared-span frame check: every non-writable span in `spans` must preserve
liveness and byte contents between `callCm` and `cm'`. -/
noncomputable def sharedTraitSpansUnchanged (callCm cm' : CallerMemory) :
    List OpenTraitCallSpan → Bool
  | [] => true
  | sp :: rest =>
    let headOk :=
      if sp.isWritable then true
      else
        match findAllocation sp.allocId callCm.allocations,
              findAllocation sp.allocId cm'.allocations with
        | some a, some a' =>
          (a'.live == a.live) &&
            allocBytesBeq ((a.bytes.drop sp.offset).take sp.size)
              ((a'.bytes.drop sp.offset).take sp.size)
        | _, _ => false
    headOk && sharedTraitSpansUnchanged callCm cm' rest

noncomputable def allocBytesHaveTraitProvId (aid : AllocId) :
    List AllocByte → Bool
  | [] => false
  | .init _ (some pid) :: rest =>
    Nat.beq pid aid || allocBytesHaveTraitProvId aid rest
  | _ :: rest => allocBytesHaveTraitProvId aid rest

noncomputable def allocsHaveTraitProvId (aid : AllocId) :
    List Allocation → Bool
  | [] => false
  | a :: rest =>
    allocBytesHaveTraitProvId aid a.bytes || allocsHaveTraitProvId aid rest

noncomputable def collectNewTraitAllocs (callCm cm' : CallerMemory)
    (freshMinId : AllocId) :
    Nat → List Allocation →
      Option (List Allocation × List (AllocId × AllocId))
  | _, [] => some ([], [])
  | nextRemap, a' :: rest =>
    match findAllocation a'.allocId callCm.allocations with
    | some _ => collectNewTraitAllocs callCm cm' freshMinId nextRemap rest
    | none =>
      if !Mutability.beq a'.mutability .mut ||
          allocsHaveTraitProvId a'.allocId callCm.allocations ||
          !bytesProvInTraitAllocs cm'.allocations a'.bytes then
        none
      else if Nat.ble freshMinId a'.allocId then
        match collectNewTraitAllocs callCm cm' freshMinId nextRemap rest with
        | none => none
        | some (news, tbl) => some (a' :: news, tbl)
      else
        match collectNewTraitAllocs callCm cm' freshMinId
            (nextRemap + 1) rest with
        | none => none
        | some (news, tbl) =>
          some (a' :: news, (a'.allocId, nextRemap) :: tbl)

noncomputable def collectProjectedOneUpdate (spans : List OpenTraitCallSpan)
    (cm' : CallerMemory) (tbl : List (AllocId × AllocId)) (a : Allocation) :
    Option (Option Allocation × Bool) :=
  let isOwnedMutHeap :=
    spans.any (fun sp => sp.isOwnedHeap && Nat.beq sp.allocId a.allocId)
  match findAllocation a.allocId cm'.allocations with
  | none =>
    if isOwnedMutHeap then some (some { a with live := false }, false)
    else none
  | some a' =>
    if !a'.live then
      if isOwnedMutHeap then
        some (some { a with live := false }, false)
      else if !a.live then
        some (none, false)
      else
        none
    else if !a.live || !Nat.beq a'.alignLog2 a.alignLog2 ||
        !Mutability.beq a'.mutability a.mutability ||
        !Nat.beq a'.bytes.length a.bytes.length then
      none
    else
      match checkTraitAllocByteUpdates spans cm'.allocations a.allocId
          (Mutability.beq a.mutability .mut) 0 a.bytes a'.bytes with
      | none => none
      | some false => some (none, false)
      | some true =>
        let bs' :=
          match tbl with
          | [] => a'.bytes
          | _ => remapChangedTraitAllocBytes tbl a.bytes a'.bytes
        some (some { a with bytes := bs' }, true)

noncomputable def collectProjectedTraitUpdates (spans : List OpenTraitCallSpan)
    (cm' : CallerMemory) (tbl : List (AllocId × AllocId)) :
    List Allocation → Option (List Allocation × List Allocation)
  | [] => some ([], [])
  | a :: rest =>
    match collectProjectedOneUpdate spans cm' tbl a,
          collectProjectedTraitUpdates spans cm' tbl rest with
    | some (none, _), some (upds, muts) => some (upds, muts)
    | some (some u, false), some (upds, muts) => some (u :: upds, muts)
    | some (some u, true), some (upds, muts) => some (u :: upds, u :: muts)
    | _, _ => none

noncomputable def replaceTraitAllocationsList (allocs : List Allocation) :
    List Allocation → List Allocation
  | [] => allocs
  | a' :: rest =>
    replaceTraitAllocationsList (replaceAllocation a' allocs) rest

noncomputable def remapNewTraitAllocs (tbl : List (AllocId × AllocId))
    (news : List Allocation) : List Allocation :=
  match tbl with
  | [] => news
  | _ =>
    news.map (fun a =>
      { a with
        allocId := remapTraitAllocId tbl a.allocId
        bytes := remapTraitAllocBytes tbl a.bytes })

/-- Merge a trait call's post-state `cm'` and return value `retVal` back into
caller memory `mem1`, enforcing `validCallerMemory cm'`, read-only span
invariance, writable-window bounds, and byte-exact frame preservation on all
unprojected caller allocations. -/
noncomputable def mergeTraitCallMem (mem1 : MemoryState)
    (spans : List OpenTraitCallSpan) (callCm cm' : CallerMemory)
    (retVal : Val) : Except FaultKind (MemoryState × CallerMemory × Val) :=
  if !validCallerMemory cm' || !sharedTraitSpansUnchanged callCm cm' spans then
    .error .undefined
  else
    let freshMinId :=
      Nat.max (Nat.max entryMemory.nextAllocId mem1.nextAllocId)
        (maxAllocAndProvId mem1.allocations + 1)
    let remapBase :=
      Nat.max freshMinId (maxAllocAndProvId cm'.allocations + 1)
    match collectNewTraitAllocs callCm cm' freshMinId remapBase
        cm'.allocations with
    | none => .error .undefined
    | some (newAllocs, tbl) =>
      match collectProjectedTraitUpdates spans cm' tbl callCm.allocations with
      | none => .error .undefined
      | some (upds, muts) =>
        let newAllocs' := remapNewTraitAllocs tbl newAllocs
        let allocs1 := replaceTraitAllocationsList mem1.allocations upds
        let allocs2 :=
          match newAllocs' with
          | [] => allocs1
          | _ => allocs1 ++ newAllocs'
        let nextId :=
          nextAllocIdAfterAllocs mem1.nextAllocId (muts ++ newAllocs')
        let mem2 : MemoryState :=
          { nextAllocId := nextId, allocations := allocs2 }
        let cmRemapped : CallerMemory :=
          match tbl with
          | [] => cm'
          | _ =>
            ⟨cm'.allocations.map (fun a =>
              match findAllocation a.allocId callCm.allocations with
              | some orig =>
                { a with
                  bytes := remapChangedTraitAllocBytes tbl orig.bytes a.bytes }
              | none =>
                { a with
                  allocId := remapTraitAllocId tbl a.allocId
                  bytes := remapTraitAllocBytes tbl a.bytes })⟩
        .ok (mem2, cmRemapped, remapTraitVal tbl retVal)

/-! ## 2. Signature-List Argument Descriptors (`OpenCallArgDesc`) -/

/-- Descriptor for a single open or closed argument at a trait call site. -/
inductive OpenCallArgDesc where
  /-- Shared open reference `&P` (`hasUnsafeCell = false` gives a read-only
  span). -/
  | sharedParamRef (size alignLog2 : Nat) (hasUnsafeCell : Bool) (ptr : PtrVal)
  /-- Exclusive mutable open reference `&mut H`. -/
  | mutParamRef (size alignLog2 : Nat) (ptr : PtrVal)
  /-- Closed integer slice reference `&[uN]` or `&mut [uN]`. -/
  | closedSliceRef (isMut : Bool) (elemWidth : IntWidth) (elemSigned : Bool)
      (ptr : PtrVal) (len : UInt64)
  /-- Closed scalar or non-reference value carrying no memory span. -/
  | closedScalar (ty : MirTy) (val : Val)

/-- Runtime `Val` passed for `d`. -/
noncomputable def OpenCallArgDesc.runtimeVal : OpenCallArgDesc → Val
  | .sharedParamRef _ _ _ ptr => .ptr ptr
  | .mutParamRef _ _ ptr => .ptr ptr
  | .closedSliceRef _ _ _ ptr len => .slicePtr ptr len
  | .closedScalar _ val => val

/-- Runtime argument value list for a descriptor signature `ds`. -/
noncomputable def descListVals : List OpenCallArgDesc → List Val
  | [] => []
  | d :: ds => d.runtimeVal :: descListVals ds

/-- Whether `d` carries no writable span (`&P` without `UnsafeCell`, `&[uN]`,
or scalar). -/
noncomputable def OpenCallArgDesc.isReadOnly : OpenCallArgDesc → Bool
  | .sharedParamRef _ _ hasUnsafeCell _ => !hasUnsafeCell
  | .mutParamRef _ _ _ => false
  | .closedSliceRef isMut _ _ _ _ => !isMut
  | .closedScalar _ _ => true

/-- Whether every argument descriptor in `ds` is read-only. -/
noncomputable def descListAllReadOnly : List OpenCallArgDesc → Bool
  | [] => true
  | d :: ds => d.isReadOnly && descListAllReadOnly ds

/-- Provenance `AllocId`s referenced by `d`. -/
noncomputable def OpenCallArgDesc.allocIds : OpenCallArgDesc → List AllocId
  | .sharedParamRef _ _ _ ptr | .mutParamRef _ _ ptr
  | .closedSliceRef _ _ _ ptr _ =>
    match ptr.allocId with
    | some aid => [aid]
    | none => []
  | .closedScalar _ _ => []

/-- All provenance `AllocId`s referenced across `ds`. -/
noncomputable def descListAllocIds : List OpenCallArgDesc → List AllocId
  | [] => []
  | d :: ds => d.allocIds ++ descListAllocIds ds

/-- Argument validity in `m` (`SizedRefValidInMem`, `sliceFromRawPartsCheck`,
or `checkVal`). -/
noncomputable def OpenCallArgDesc.validInMem (m : MemoryState) :
    OpenCallArgDesc → Bool
  | .sharedParamRef sz al _ ptr =>
    SizedRefValidInMem m false sz al (.ptr ptr)
  | .mutParamRef sz al ptr =>
    SizedRefValidInMem m true sz al (.ptr ptr)
  | .closedSliceRef isMut w _ ptr len =>
    match sliceFromRawPartsCheck m isMut w.byteSize (intLayout w).alignLog2
        ptr len with
    | .ok _ => true
    | .error _ => false
  | .closedScalar ty val => checkVal val ty

/-- Conjunction of `OpenCallArgDesc.validInMem m` across `ds`. -/
noncomputable def descListValidInMem (m : MemoryState) :
    List OpenCallArgDesc → Bool
  | [] => true
  | d :: ds => d.validInMem m && descListValidInMem m ds

/-- Pure canonical span list for a validated argument descriptor `d`. -/
noncomputable def OpenCallArgDesc.pureSpans :
    OpenCallArgDesc → List OpenTraitCallSpan
  | .sharedParamRef sz _ hasUnsafeCell ptr =>
    match ptr.allocId with
    | none => []
    | some aid =>
      [{ isMut := false
       , isWritable := hasUnsafeCell
       , isOwnedHeap := false
       , allocId := aid
       , offset := ptr.offsetBytes.toNat
       , size := sz }]
  | .mutParamRef sz _ ptr =>
    match ptr.allocId with
    | none => []
    | some aid =>
      [{ isMut := true
       , isWritable := true
       , isOwnedHeap := false
       , allocId := aid
       , offset := ptr.offsetBytes.toNat
       , size := sz }]
  | .closedSliceRef isMut w _ ptr len =>
    match ptr.allocId with
    | none => []
    | some aid =>
      [{ isMut := isMut
       , isWritable := isMut
       , isOwnedHeap := false
       , allocId := aid
       , offset := ptr.offsetBytes.toNat
       , size := len.toNat * w.byteSize }]
  | .closedScalar _ _ => []

/-- Pure canonical span list concatenated across `ds`. -/
noncomputable def descListSpans :
    List OpenCallArgDesc → List OpenTraitCallSpan
  | [] => []
  | d :: ds => d.pureSpans ++ descListSpans ds

/-- Fallible memory-checked span extraction for `d` in `m` (standalone theory
helper): clamps out-of-bounds `sharedParamRef` spans to
`a.bytes.length - offset`, rejects non-live, non-mutable, or out-of-bounds
`mutParamRef` targets with `.error .undefined`, and agrees with
`OpenCallArgDesc.pureSpans` whenever `d.validInMem m = true`. -/
noncomputable def OpenCallArgDesc.extractSpans (m : MemoryState) :
    OpenCallArgDesc → Except FaultKind (List OpenTraitCallSpan)
  | .sharedParamRef sz _ hasUnsafeCell ptr =>
    match ptr.allocId with
    | none => .ok []
    | some aid =>
      match findAllocation aid m.allocations with
      | none => .ok []
      | some a =>
        let effSz :=
          if Nat.ble (ptr.offsetBytes.toNat + sz) a.bytes.length then sz
          else a.bytes.length - ptr.offsetBytes.toNat
        .ok [{ isMut := false
             , isWritable := hasUnsafeCell
             , isOwnedHeap := false
             , allocId := aid
             , offset := ptr.offsetBytes.toNat
             , size := effSz }]
  | .mutParamRef sz _ ptr =>
    match ptr.allocId with
    | none => .ok []
    | some aid =>
      match findAllocation aid m.allocations with
      | none => .ok []
      | some a =>
        if !a.live || !Mutability.beq a.mutability .mut ||
            !Nat.ble (ptr.offsetBytes.toNat + sz) a.bytes.length then
          .error .undefined
        else
          .ok [{ isMut := true
               , isWritable := true
               , isOwnedHeap := false
               , allocId := aid
               , offset := ptr.offsetBytes.toNat
               , size := sz }]
  | .closedSliceRef isMut w _ ptr len =>
    match ptr.allocId with
    | none => .ok []
    | some aid =>
      .ok [{ isMut := isMut
           , isWritable := isMut
           , isOwnedHeap := false
           , allocId := aid
           , offset := ptr.offsetBytes.toNat
           , size := len.toNat * w.byteSize }]
  | .closedScalar _ _ => .ok []

/-- Fallible memory-checked span extraction across `ds`, returning the first
fault if any descriptor fails. -/
noncomputable def extractDescListSpans (m : MemoryState) :
    List OpenCallArgDesc → Except FaultKind (List OpenTraitCallSpan)
  | [] => .ok []
  | d :: ds =>
    match d.extractSpans m, extractDescListSpans m ds with
    | .ok s1, .ok s2 => .ok (s1 ++ s2)
    | .error k, _ => .error k
    | _, .error k => .error k

/-! ## 3. Structural-Induction Theorems Over `List OpenCallArgDesc` -/

theorem extractSpans_eq_of_valid {m : MemoryState} {d : OpenCallArgDesc}
    (hValid : d.validInMem m = true) :
    d.extractSpans m = .ok d.pureSpans := by
  cases d with
  | sharedParamRef sz al uc ptr =>
    dsimp only [OpenCallArgDesc.validInMem] at hValid
    dsimp only [OpenCallArgDesc.extractSpans, OpenCallArgDesc.pureSpans]
    cases hAid : ptr.allocId with
    | none => rfl
    | some aid =>
      have ⟨a, hFind, _, _, hIb, _⟩ := sizedRefValidInMem_some_props hValid hAid
      dsimp only
      rw [hFind]
      dsimp only [isInBounds] at hIb
      dsimp only
      rw [hIb]
      rfl
  | mutParamRef sz al ptr =>
    dsimp only [OpenCallArgDesc.validInMem] at hValid
    dsimp only [OpenCallArgDesc.extractSpans, OpenCallArgDesc.pureSpans]
    cases hAid : ptr.allocId with
    | none => rfl
    | some aid =>
      have ⟨a, hFind, hLive, hMut, hIb, _⟩ :=
        sizedRefValidInMem_some_props hValid hAid
      have hMutEq : Mutability.beq a.mutability .mut = true := hMut
      dsimp only
      rw [hFind]
      dsimp only [isInBounds] at hIb
      dsimp only
      rw [hLive, hMutEq, hIb]
      rfl
  | closedSliceRef isMut w s ptr len =>
    dsimp only [OpenCallArgDesc.extractSpans, OpenCallArgDesc.pureSpans]
    cases ptr.allocId <;> rfl
  | closedScalar ty val => rfl

/-- Theorem 1: Validated descriptor lists extract `.ok (descListSpans ds)`
without faulting, for any arity `ds.length`. -/
theorem extractDescListSpans_eq_of_valid {m : MemoryState} :
    ∀ {ds : List OpenCallArgDesc},
      descListValidInMem m ds = true →
      extractDescListSpans m ds = .ok (descListSpans ds)
  | [], _ => rfl
  | d :: ds, hValid => by
    unfold descListValidInMem at hValid
    unfold extractDescListSpans descListSpans
    rw [extractSpans_eq_of_valid (bool_and_left hValid),
        extractDescListSpans_eq_of_valid (bool_and_right hValid)]

/-- Every span produced by a valid descriptor list resolves a live allocation
in `m` and has `isOwnedHeap = false`. -/
theorem descListSpans_live_in_mem {m : MemoryState} :
    ∀ {ds : List OpenCallArgDesc},
      descListValidInMem m ds = true →
      ∀ sp, sp ∈ descListSpans ds →
        sp.isOwnedHeap = false ∧
          ∃ a, findAllocation sp.allocId m.allocations = some a ∧ a.live = true
  | [], _, _, hMem => by nomatch hMem
  | d :: ds, hValid, sp, hMem => by
    unfold descListValidInMem at hValid
    have hVHead := bool_and_left hValid
    have hVTail := bool_and_right hValid
    have hSplit :
        ∀ (xs ys : List OpenTraitCallSpan),
          sp ∈ xs ++ ys → sp ∈ xs ∨ sp ∈ ys := by
      intro xs ys hIn
      induction xs with
      | nil => exact .inr hIn
      | cons x rest ih =>
        cases hIn with
        | head _ => exact .inl (.head _)
        | tail _ ht =>
          cases ih ht with
          | inl hl => exact .inl (.tail _ hl)
          | inr hr => exact .inr hr
    cases hSplit d.pureSpans (descListSpans ds) hMem with
    | inr hInTail => exact descListSpans_live_in_mem hVTail sp hInTail
    | inl hInHead =>
      cases d with
      | sharedParamRef sz al uc ptr =>
        dsimp only [OpenCallArgDesc.validInMem] at hVHead
        dsimp only [OpenCallArgDesc.pureSpans] at hInHead
        cases hAid : ptr.allocId with
        | none => rw [hAid] at hInHead; nomatch hInHead
        | some aid =>
          rw [hAid] at hInHead
          cases hInHead with
          | head _ =>
            have ⟨a, hFind, hLive, _, _, _⟩ :=
              sizedRefValidInMem_some_props hVHead hAid
            exact ⟨rfl, a, hFind, hLive⟩
          | tail _ ht => nomatch ht
      | mutParamRef sz al ptr =>
        dsimp only [OpenCallArgDesc.validInMem] at hVHead
        dsimp only [OpenCallArgDesc.pureSpans] at hInHead
        cases hAid : ptr.allocId with
        | none => rw [hAid] at hInHead; nomatch hInHead
        | some aid =>
          rw [hAid] at hInHead
          cases hInHead with
          | head _ =>
            have ⟨a, hFind, hLive, _, _, _⟩ :=
              sizedRefValidInMem_some_props hVHead hAid
            exact ⟨rfl, a, hFind, hLive⟩
          | tail _ ht => nomatch ht
      | closedSliceRef isMut w s ptr len =>
        dsimp only [OpenCallArgDesc.pureSpans] at hInHead
        cases hAid : ptr.allocId with
        | none => rw [hAid] at hInHead; nomatch hInHead
        | some aid =>
          rw [hAid] at hInHead
          cases hInHead with
          | head _ =>
            dsimp only [OpenCallArgDesc.validInMem] at hVHead
            cases hChk :
                sliceFromRawPartsCheck m isMut w.byteSize
                  (intLayout w).alignLog2 ptr len with
            | error _ => rw [hChk] at hVHead; nomatch hVHead
            | ok _ =>
              dsimp only [sliceFromRawPartsCheck, sliceRefRawCheck] at hChk
              cases hTot :
                  (!Nat.blt (len.toNat * w.byteSize) isizeMaxBytes) with
              | true => rw [hTot] at hChk; nomatch hChk
              | false =>
                rw [hTot, hAid] at hChk
                dsimp only at hChk
                cases hFind : findAllocation aid m.allocations with
                | none => rw [hFind] at hChk; nomatch hChk
                | some a =>
                  rw [hFind] at hChk
                  dsimp only at hChk
                  cases hLive : a.live with
                  | false => rw [hLive] at hChk; nomatch hChk
                  | true => exact ⟨rfl, a, rfl, hLive⟩
          | tail _ ht => nomatch ht
      | closedScalar _ _ => nomatch hInHead

/-- `descListValidInMem` is monotonic along `MemFrameExt keep` for any signature
list `ds` whose referenced `AllocId`s satisfy `keep`. -/
theorem descListValidInMem_mono_memFrameExt {keep : AllocId → Bool}
    {m m' : MemoryState} :
    ∀ {ds : List OpenCallArgDesc},
      MemFrameExt keep m m' →
      (∀ aid, aid ∈ descListAllocIds ds → keep aid = true) →
      descListValidInMem m ds = true →
      descListValidInMem m' ds = true
  | [], _, _, _ => rfl
  | d :: ds, hExt, hKeep, hValid => by
    unfold descListValidInMem at hValid
    unfold descListValidInMem
    have hHead := bool_and_left hValid
    have hTail := bool_and_right hValid
    have hMemAppendLeft :
        ∀ (xs ys : List AllocId) (z : AllocId), z ∈ xs → z ∈ xs ++ ys := by
      intro xs ys z hz
      induction xs with
      | nil => nomatch hz
      | cons x rest ih =>
        cases hz with
        | head _ => exact .head _
        | tail _ ht => exact .tail _ (ih ht)
    have hMemAppendRight :
        ∀ (xs ys : List AllocId) (z : AllocId), z ∈ ys → z ∈ xs ++ ys := by
      intro xs ys z hz
      induction xs with
      | nil => exact hz
      | cons _ rest ih => exact .tail _ (ih)
    have hHead' : d.validInMem m' = true := by
      cases d with
      | sharedParamRef sz al uc ptr =>
        dsimp only [OpenCallArgDesc.validInMem] at hHead
        dsimp only [OpenCallArgDesc.validInMem]
        exact hExt.sizedRefValidInMem_mono
          (fun p aid hEq hAid => by
            injection hEq with hP
            subst hP
            apply hKeep aid
            dsimp only [descListAllocIds, OpenCallArgDesc.allocIds]
            rw [hAid]
            exact .head _)
          hHead
      | mutParamRef sz al ptr =>
        dsimp only [OpenCallArgDesc.validInMem] at hHead
        dsimp only [OpenCallArgDesc.validInMem]
        exact hExt.sizedRefValidInMem_mono
          (fun p aid hEq hAid => by
            injection hEq with hP
            subst hP
            apply hKeep aid
            dsimp only [descListAllocIds, OpenCallArgDesc.allocIds]
            rw [hAid]
            exact .head _)
          hHead
      | closedSliceRef isMut w s ptr len =>
        dsimp only [OpenCallArgDesc.validInMem] at hHead
        dsimp only [OpenCallArgDesc.validInMem]
        cases hChk :
            sliceFromRawPartsCheck m isMut w.byteSize (intLayout w).alignLog2
              ptr len with
        | error _ => rw [hChk] at hHead; nomatch hHead
        | ok v =>
          rw [hExt.sliceFromRawPartsCheck_ok
                (fun aid hAid => by
                  apply hKeep aid
                  dsimp only [descListAllocIds, OpenCallArgDesc.allocIds]
                  rw [hAid]
                  exact .head _)
                hChk]
      | closedScalar _ _ => exact hHead
    have hTail' : descListValidInMem m' ds = true :=
      descListValidInMem_mono_memFrameExt hExt
        (fun aid hIn =>
          hKeep aid (hMemAppendRight d.allocIds (descListAllocIds ds) aid hIn))
        hTail
    rw [hHead', hTail']
    rfl

theorem readOnly_spans_props :
    ∀ {ds : List OpenCallArgDesc},
      descListAllReadOnly ds = true →
      ∀ sp, sp ∈ descListSpans ds →
        sp.isMut = false ∧ sp.isWritable = false ∧ sp.isOwnedHeap = false
  | [], _, _, hMem => by nomatch hMem
  | d :: ds, hRo, sp, hMem => by
    unfold descListAllReadOnly at hRo
    have hHeadRo := bool_and_left hRo
    have hTailRo := bool_and_right hRo
    have hSplit :
        ∀ (xs ys : List OpenTraitCallSpan),
          sp ∈ xs ++ ys → sp ∈ xs ∨ sp ∈ ys := by
      intro xs ys hIn
      induction xs with
      | nil => exact .inr hIn
      | cons _ rest ih =>
        cases hIn with
        | head _ => exact .inl (.head _)
        | tail _ ht =>
          cases ih ht with
          | inl hl => exact .inl (.tail _ hl)
          | inr hr => exact .inr hr
    cases hSplit d.pureSpans (descListSpans ds) hMem with
    | inr hTail => exact readOnly_spans_props hTailRo sp hTail
    | inl hHead =>
      cases d with
      | sharedParamRef sz al uc ptr =>
        dsimp only [OpenCallArgDesc.isReadOnly] at hHeadRo
        have hUc : uc = false := bool_not_true_eq_false hHeadRo
        dsimp only [OpenCallArgDesc.pureSpans] at hHead
        cases hAid : ptr.allocId with
        | none => rw [hAid] at hHead; nomatch hHead
        | some aid =>
          rw [hAid] at hHead
          cases hHead with
          | head _ => exact ⟨rfl, hUc, rfl⟩
          | tail _ ht => nomatch ht
      | mutParamRef _ _ _ => nomatch hHeadRo
      | closedSliceRef isMut w s ptr len =>
        dsimp only [OpenCallArgDesc.isReadOnly] at hHeadRo
        have hMutF : isMut = false := bool_not_true_eq_false hHeadRo
        dsimp only [OpenCallArgDesc.pureSpans] at hHead
        cases hAid : ptr.allocId with
        | none => rw [hAid] at hHead; nomatch hHead
        | some aid =>
          rw [hAid] at hHead
          cases hHead with
          | head _ => exact ⟨hMutF, hMutF, rfl⟩
          | tail _ ht => nomatch ht
      | closedScalar _ _ => nomatch hHead

theorem spans_all_readOnly_compat :
    ∀ {spans : List OpenTraitCallSpan},
      (∀ sp, sp ∈ spans →
        sp.isMut = false ∧ sp.isWritable = false ∧ sp.isOwnedHeap = false) →
      openTraitSpansCompatible spans = true ∧
        openTraitSpansHasWrRoOverlap spans = false
  | [], _ => ⟨rfl, rfl⟩
  | a :: rest, hAll => by
    have ⟨haMut, haWr, haHeap⟩ := hAll a (.head _)
    have ⟨hRestCompat, hRestWrRo⟩ :=
      spans_all_readOnly_compat (fun sp hsp => hAll sp (.tail _ hsp))
    have hWith :
        ∀ xs : List OpenTraitCallSpan,
          (∀ b, b ∈ xs →
            b.isMut = false ∧ b.isWritable = false ∧ b.isOwnedHeap = false) →
          openTraitSpanOkWith a xs = true ∧
            openTraitSpanWrRoWith a xs = false := by
      intro xs hXs
      induction xs with
      | nil => exact ⟨rfl, rfl⟩
      | cons b bs ih =>
        have ⟨hbMut, hbWr, hbHeap⟩ := hXs b (.head _)
        have ⟨hIhOk, hIhWrRo⟩ := ih (fun c hc => hXs c (.tail _ hc))
        have hPairOk : openTraitSpanPairOk a b = true := by
          unfold openTraitSpanPairOk spanDisjoint
          rw [haMut, hbMut, haHeap, hbHeap]
          rfl
        have hPairWrRo : openTraitSpanPairWrRoOverlap a b = false := by
          unfold openTraitSpanPairWrRoOverlap
          rw [haMut, hbMut, haWr, hbWr]
          rfl
        unfold openTraitSpanOkWith openTraitSpanWrRoWith
        rw [hPairOk, hIhOk, hPairWrRo, hIhWrRo]
        exact ⟨rfl, rfl⟩
    have ⟨hHeadOk, hHeadWrRo⟩ :=
      hWith rest (fun sp hsp => hAll sp (.tail _ hsp))
    unfold openTraitSpansCompatible openTraitSpansHasWrRoOverlap
    rw [hHeadOk, hRestCompat, hHeadWrRo, hRestWrRo]
    exact ⟨rfl, rfl⟩

/-- Theorem 2: Any read-only signature list `ds` (such as `[&P]`,
`[&P, u64, usize, usize, usize]`, or `[&Self, &[u8], usize]`) has compatible
spans and zero writable/read-only overlap, even when shared spans alias. -/
theorem descList_readOnly_compatible {ds : List OpenCallArgDesc}
    (hRo : descListAllReadOnly ds = true) :
    openTraitSpansCompatible (descListSpans ds) = true ∧
      openTraitSpansHasWrRoOverlap (descListSpans ds) = false :=
  spans_all_readOnly_compat (readOnly_spans_props hRo)

/-- Theorem 3: A mutable-head signature `(.mutParamRef szH alH ptrH) :: dsRo`
with a read-only tail `dsRo` (such as `[&mut H, &[u8]]`) is span-compatible
with zero `WrRo` overlap whenever every span in `dsRo` is byte-disjoint from
`(ptrH, szH)`. -/
theorem descList_mut_head_compatible {szH alH : Nat} {ptrH : PtrVal}
    {dsRo : List OpenCallArgDesc}
    (hRo : descListAllReadOnly dsRo = true)
    (hDisj : ∀ sp, sp ∈ descListSpans dsRo →
      ptrH.allocId ≠ some sp.allocId ∨
        szH = 0 ∨ sp.size = 0 ∨
        ptrH.offsetBytes.toNat + szH ≤ sp.offset ∨
        sp.offset + sp.size ≤ ptrH.offsetBytes.toNat) :
    openTraitSpansCompatible
        (descListSpans (.mutParamRef szH alH ptrH :: dsRo)) = true ∧
      openTraitSpansHasWrRoOverlap
        (descListSpans (.mutParamRef szH alH ptrH :: dsRo)) = false := by
  have ⟨hTailCompat, hTailWrRo⟩ := descList_readOnly_compatible hRo
  dsimp only [descListSpans, OpenCallArgDesc.pureSpans]
  cases hAid : ptrH.allocId with
  | none =>
    dsimp only [List.nil_append]
    exact ⟨hTailCompat, hTailWrRo⟩
  | some aidH =>
    dsimp only [List.cons_append, List.nil_append]
    let spH : OpenTraitCallSpan :=
      { isMut := true
      , isWritable := true
      , isOwnedHeap := false
      , allocId := aidH
      , offset := ptrH.offsetBytes.toNat
      , size := szH }
    have hHeadWalk :
        ∀ (xs : List OpenTraitCallSpan),
          (∀ sp, sp ∈ xs →
            sp.isMut = false ∧ sp.isWritable = false ∧ sp.isOwnedHeap = false) →
          (∀ sp, sp ∈ xs →
            some aidH ≠ some sp.allocId ∨
              szH = 0 ∨ sp.size = 0 ∨
              ptrH.offsetBytes.toNat + szH ≤ sp.offset ∨
              sp.offset + sp.size ≤ ptrH.offsetBytes.toNat) →
          openTraitSpanOkWith spH xs = true ∧
            openTraitSpanWrRoWith spH xs = false := by
      intro xs hProps hD
      induction xs with
      | nil => exact ⟨rfl, rfl⟩
      | cons b bs ih =>
        have ⟨hbMut, _, hbHeap⟩ := hProps b (.head _)
        have ⟨hIhOk, hIhWrRo⟩ :=
          ih (fun c hc => hProps c (.tail _ hc))
             (fun c hc => hD c (.tail _ hc))
        have hPairWrRo : openTraitSpanPairWrRoOverlap spH b = false := rfl
        have hPairOk : openTraitSpanPairOk spH b = true := by
          dsimp only [openTraitSpanPairOk, spanDisjoint, spH]
          rw [hbMut, hbHeap]
          have hRaw :
              (if (Nat.beq szH 0 || Nat.beq b.size 0 ||
                    !Nat.beq aidH b.allocId) = true then
                true
              else
                Nat.ble (ptrH.offsetBytes.toNat + szH) b.offset ||
                  Nat.ble (b.offset + b.size) ptrH.offsetBytes.toNat) =
                true := by
            cases hCond :
                (Nat.beq szH 0 || Nat.beq b.size 0 ||
                  !Nat.beq aidH b.allocId) with
            | true => rfl
            | false =>
              have ⟨hC1, hIdNotF⟩ := (bool_or_eq_false_iff _ _).mp hCond
              have ⟨hSzHF, hSzBF⟩ := (bool_or_eq_false_iff _ _).mp hC1
              have hIdEq : aidH = b.allocId :=
                Nat.eq_of_beq_eq_true (bool_not_false_eq_true hIdNotF)
              cases hD b (.head _) with
              | inl hNeSome => exact False.elim (hNeSome (congrArg some hIdEq))
              | inr hRest =>
                cases hRest with
                | inl hZ1 =>
                  rw [hZ1, nat_beq_refl 0] at hSzHF; nomatch hSzHF
                | inr hRest2 =>
                  cases hRest2 with
                  | inl hZ2 =>
                    rw [hZ2, nat_beq_refl 0] at hSzBF; nomatch hSzBF
                  | inr hOrd =>
                    cases hOrd with
                    | inl hL =>
                      rw [(nat_ble_iff _ _).mpr hL]; rfl
                    | inr hR =>
                      rw [(nat_ble_iff _ _).mpr hR, Bool.or_true]; rfl
          change
            ((if (Nat.beq szH 0 || Nat.beq b.size 0 ||
                    !Nat.beq aidH b.allocId) = true then
                true
              else
                Nat.ble (ptrH.offsetBytes.toNat + szH) b.offset ||
                  Nat.ble (b.offset + b.size) ptrH.offsetBytes.toNat) &&
              true) = true
          rw [hRaw]
          rfl
        dsimp only [openTraitSpanOkWith, openTraitSpanWrRoWith]
        rw [hPairOk, hIhOk, hPairWrRo, hIhWrRo]
        exact ⟨rfl, rfl⟩
    have hDisj' :
        ∀ sp, sp ∈ descListSpans dsRo →
          some aidH ≠ some sp.allocId ∨
            szH = 0 ∨ sp.size = 0 ∨
            ptrH.offsetBytes.toNat + szH ≤ sp.offset ∨
            sp.offset + sp.size ≤ ptrH.offsetBytes.toNat := by
      intro sp hsp
      have h := hDisj sp hsp
      rw [hAid] at h
      exact h
    have ⟨hOkH, hWrRoH⟩ :=
      hHeadWalk (descListSpans dsRo) (readOnly_spans_props hRo) hDisj'
    change (openTraitSpanOkWith spH (descListSpans dsRo) &&
              openTraitSpansCompatible (descListSpans dsRo)) = true ∧
      (openTraitSpanWrRoWith spH (descListSpans dsRo) ||
        openTraitSpansHasWrRoOverlap (descListSpans dsRo)) = false
    rw [hOkH, hTailCompat, hWrRoH, hTailWrRo]
    exact ⟨rfl, rfl⟩

/-! ## 4. Projected Memory Validity & Lookup Laws -/

theorem allocIdsValid_weaken_seen :
    ∀ (xs : List Allocation) (s₁ s₂ : List AllocId),
      (∀ z, z ∈ s₂ → z ∈ s₁) →
      allocIdsValid s₁ xs = true →
      allocIdsValid s₂ xs = true
  | [], _, _, _, _ => rfl
  | x :: xs, s₁, s₂, hSub, hValid => by
    have ⟨hxNz, hxNot1, hxSz, hxAl, hTail⟩ := allocIdsValid_head_props hValid
    have hAll1 := (natNotElem_iff_forall_ne x.allocId s₁).mp hxNot1
    have hxNot2 : natNotElem x.allocId s₂ = true :=
      (natNotElem_iff_forall_ne x.allocId s₂).mpr
        (fun z hz => hAll1 z (hSub z hz))
    exact allocIdsValid_mk_cons hxNz hxNot2 hxSz hxAl
      (allocIdsValid_weaken_seen xs (x.allocId :: s₁) (x.allocId :: s₂)
        (fun z hz => by
          cases hz with
          | head _ => exact .head _
          | tail _ hm => exact .tail _ (hSub z hm))
        hTail)

theorem allocIdsValid_filter (pred : Allocation → Bool) :
    ∀ (seen : List AllocId) (xs : List Allocation),
      allocIdsValid seen xs = true →
      allocIdsValid seen (xs.filter pred) = true
  | _, [], _ => rfl
  | seen, x :: xs, hValid => by
    have ⟨hxNz, hxNot, hxSz, hxAl, hTail⟩ := allocIdsValid_head_props hValid
    dsimp only [List.filter]
    cases pred x with
    | true =>
      exact allocIdsValid_mk_cons hxNz hxNot hxSz hxAl
        (allocIdsValid_filter pred (x.allocId :: seen) xs hTail)
    | false =>
      exact allocIdsValid_filter pred seen xs
        (allocIdsValid_weaken_seen xs (x.allocId :: seen) seen
          (fun _ hz => .tail _ hz) hTail)

/-- Theorem 4a: Projecting caller memory from any `CanonicalMem` produces a
valid `CallerMemory`. -/
theorem projectTraitCallMem_valid {mem : MemoryState}
    (spans : List OpenTraitCallSpan) (hCan : CanonicalMem mem) :
    validCallerMemory (projectTraitCallMem mem spans) = true :=
  allocIdsValid_filter _ [] mem.allocations hCan.validAllocs

theorem findAllocation_filter_true {pred : Allocation → Bool} {aid : AllocId}
    (hPredId : ∀ a, a.allocId = aid → pred a = true) :
    ∀ {xs : List Allocation} {a : Allocation},
      findAllocation aid xs = some a →
      findAllocation aid (xs.filter pred) = some a
  | [], _, h => by nomatch h
  | x :: xs, a, h => by
    unfold findAllocation at h
    dsimp only [List.filter]
    cases hEq : Nat.beq x.allocId aid with
    | true =>
      rw [hEq] at h
      injection h with hXA
      subst hXA
      rw [hPredId x (Nat.eq_of_beq_eq_true hEq)]
      change (if Nat.beq x.allocId aid then some x
              else findAllocation aid (xs.filter pred)) = some x
      rw [hEq]
      rfl
    | false =>
      rw [hEq] at h
      cases pred x with
      | false => exact findAllocation_filter_true hPredId h
      | true =>
        change (if Nat.beq x.allocId aid then some x
                else findAllocation aid (xs.filter pred)) = some a
        rw [hEq]
        exact findAllocation_filter_true hPredId h

theorem findAllocation_filter_false {pred : Allocation → Bool} {aid : AllocId}
    (hPredId : ∀ a, a.allocId = aid → pred a = false) :
    ∀ xs : List Allocation,
      findAllocation aid (xs.filter pred) = none
  | [] => rfl
  | x :: xs => by
    dsimp only [List.filter]
    cases hEq : Nat.beq x.allocId aid with
    | true =>
      rw [hPredId x (Nat.eq_of_beq_eq_true hEq)]
      exact findAllocation_filter_false hPredId xs
    | false =>
      cases pred x with
      | false => exact findAllocation_filter_false hPredId xs
      | true =>
        unfold findAllocation
        rw [hEq]
        exact findAllocation_filter_false hPredId xs

/-- Theorem 4b: Every allocation referenced by `spans` resolves to the exact
same `Allocation` inside `projectTraitCallMem mem spans`. -/
theorem findAllocation_projectTraitCallMem_of_any {mem : MemoryState}
    {spans : List OpenTraitCallSpan} {aid : AllocId} {a : Allocation}
    (hAny : spans.any (fun sp => Nat.beq sp.allocId aid) = true)
    (hFind : findAllocation aid mem.allocations = some a) :
    findAllocation aid (projectTraitCallMem mem spans).allocations = some a :=
  findAllocation_filter_true
    (fun b hb => by rw [hb]; exact hAny) hFind

/-- Theorem 4c: Any allocation NOT referenced by `spans` is hidden (`none`) in
`projectTraitCallMem mem spans`. -/
theorem findAllocation_projectTraitCallMem_none {mem : MemoryState}
    {spans : List OpenTraitCallSpan} {aid : AllocId}
    (hNotAny : spans.any (fun sp => Nat.beq sp.allocId aid) = false) :
    findAllocation aid (projectTraitCallMem mem spans).allocations = none :=
  findAllocation_filter_false (fun b hb => by rw [hb]; exact hNotAny)
    mem.allocations

/-! ## 5. Unchanged / Read-Only Call Merge Identity (`cm' = callCm`) -/

theorem allocByteBeq_refl : ∀ b : AllocByte, allocByteBeq b b = true
  | .uninit => rfl
  | .init byte none => by
    dsimp only [allocByteBeq]
    rw [nat_beq_refl byte.toNat]
    rfl
  | .init byte (some id) => by
    dsimp only [allocByteBeq]
    rw [nat_beq_refl byte.toNat, nat_beq_refl id]
    rfl

theorem eq_of_allocByteBeq :
    ∀ {b1 b2 : AllocByte}, allocByteBeq b1 b2 = true → b1 = b2
  | .uninit, .uninit, _ => rfl
  | .uninit, .init _ _, h => by nomatch h
  | .init _ _, .uninit, h => by nomatch h
  | .init byte1 p1, .init byte2 p2, h => by
    unfold allocByteBeq at h
    have hb : byte1 = byte2 :=
      u8_eq_of_toNat_eq (Nat.eq_of_beq_eq_true (bool_and_left h))
    have hp := bool_and_right h
    subst hb
    cases p1 with
    | none =>
      cases p2 with
      | none => rfl
      | some _ => nomatch hp
    | some id1 =>
      cases p2 with
      | none => nomatch hp
      | some id2 =>
        rw [Nat.eq_of_beq_eq_true hp]

theorem allocBytesBeq_refl : ∀ bs : List AllocByte, allocBytesBeq bs bs = true
  | [] => rfl
  | b :: bs => by
    unfold allocBytesBeq
    rw [allocByteBeq_refl b, allocBytesBeq_refl bs]
    rfl

theorem checkTraitAllocByteUpdates_self (spans : List OpenTraitCallSpan)
    (cmAllocs : List Allocation) (aid : AllocId) (isAllocMut : Bool) :
    ∀ (i : Nat) (bs : List AllocByte),
      checkTraitAllocByteUpdates spans cmAllocs aid isAllocMut i bs bs =
        some false
  | _, [] => rfl
  | i, b :: bs => by
    unfold checkTraitAllocByteUpdates
    rw [allocByteBeq_refl b]
    exact checkTraitAllocByteUpdates_self spans cmAllocs aid isAllocMut
      (i + 1) bs

theorem any_span_of_mem {aid : AllocId} :
    ∀ {spans : List OpenTraitCallSpan} {sp : OpenTraitCallSpan},
      sp ∈ spans → sp.allocId = aid →
      spans.any (fun s => Nat.beq s.allocId aid) = true
  | [], _, h, _ => by nomatch h
  | s :: rest, _, .head _, hEq => by
    dsimp only [List.any]
    rw [hEq, nat_beq_refl aid]
    rfl
  | s :: rest, sp, .tail _ hm, hEq => by
    dsimp only [List.any]
    rw [any_span_of_mem hm hEq, Bool.or_true]

theorem sharedTraitSpansUnchanged_self {mem : MemoryState}
    {spans : List OpenTraitCallSpan}
    (hPresent : ∀ sp, sp ∈ spans →
      ∃ a, findAllocation sp.allocId mem.allocations = some a) :
    let callCm := projectTraitCallMem mem spans
    sharedTraitSpansUnchanged callCm callCm spans = true := by
  intro callCm
  have hWalk :
      ∀ rest : List OpenTraitCallSpan,
        (∀ sp, sp ∈ rest → sp ∈ spans) →
        sharedTraitSpansUnchanged callCm callCm rest = true := by
    intro rest hSub
    induction rest with
    | nil => rfl
    | cons sp tl ih =>
      unfold sharedTraitSpansUnchanged
      rw [ih (fun s hs => hSub s (.tail _ hs))]
      cases sp.isWritable with
      | true => rfl
      | false =>
        dsimp only
        have ⟨a, hFindM⟩ := hPresent sp (hSub sp (.head _))
        have hFindCm : findAllocation sp.allocId callCm.allocations = some a :=
          findAllocation_projectTraitCallMem_of_any
            (any_span_of_mem (hSub sp (.head _)) rfl) hFindM
        rw [hFindCm]
        dsimp only
        have hLiveRefl : (a.live == a.live) = true := by
          cases a.live <;> rfl
        rw [hLiveRefl,
            allocBytesBeq_refl ((a.bytes.drop sp.offset).take sp.size)]
        rfl
  exact hWalk spans (fun _ h => h)

theorem findAllocation_self_of_allocIdsValid (pref : List Allocation) :
    ∀ (xs : List Allocation) (seen : List AllocId),
      (∀ p, p ∈ pref → p.allocId ∈ seen) →
      allocIdsValid seen xs = true →
      ∀ a, a ∈ xs → findAllocation a.allocId (pref ++ xs) = some a
  | [], _, _, _, _, ha => by nomatch ha
  | x :: xs, seen, hPrefSub, hValid, _, .head _ => by
    have ⟨_, hxNot, _, _, _⟩ := allocIdsValid_head_props hValid
    have hAllNe := (natNotElem_iff_forall_ne x.allocId seen).mp hxNot
    have hNonePref : findAllocation x.allocId pref = none :=
      findAllocation_none_of_forall_ne
        (fun p hp hEq => hAllNe p.allocId (hPrefSub p hp) hEq.symm)
    rw [findAllocation_append_of_none hNonePref]
    change (if Nat.beq x.allocId x.allocId then some x
            else findAllocation x.allocId xs) = some x
    rw [nat_beq_refl x.allocId]
    rfl
  | x :: xs, seen, hPrefSub, hValid, a, .tail _ hm => by
    have ⟨_, _, _, _, hTail⟩ := allocIdsValid_head_props hValid
    have hAssoc : pref ++ (x :: xs) = (pref ++ [x]) ++ xs := by
      rw [List.append_assoc]; rfl
    rw [hAssoc]
    exact findAllocation_self_of_allocIdsValid (pref ++ [x]) xs
      (x.allocId :: seen)
      (fun p hp => by
        have hMemApp :
            ∀ (ys : List Allocation), p ∈ ys ++ [x] → p ∈ ys ∨ p = x := by
          intro ys hIn
          induction ys with
          | nil =>
            cases hIn with
            | head _ => exact .inr rfl
            | tail _ ht => nomatch ht
          | cons y yr ih =>
            cases hIn with
            | head _ => exact .inl (.head _)
            | tail _ ht =>
              cases ih ht with
              | inl hl => exact .inl (.tail _ hl)
              | inr hr => exact .inr hr
        cases hMemApp pref hp with
        | inl hInP => exact .tail _ (hPrefSub p hInP)
        | inr hEqX => rw [hEqX]; exact .head _)
      hTail a hm

theorem collectNewTraitAllocs_self {callCm : CallerMemory}
    (hValid : validCallerMemory callCm = true) (freshMinId : AllocId) :
    ∀ (nextRemap : Nat) (xs : List Allocation),
      (∀ a, a ∈ xs → a ∈ callCm.allocations) →
      collectNewTraitAllocs callCm callCm freshMinId nextRemap xs =
        some ([], [])
  | _, [], _ => rfl
  | nextRemap, a :: rest, hSub => by
    unfold collectNewTraitAllocs
    have hFind : findAllocation a.allocId callCm.allocations = some a :=
      findAllocation_self_of_allocIdsValid [] callCm.allocations []
        (fun _ hp => by nomatch hp) hValid a (hSub a (.head _))
    rw [hFind]
    exact collectNewTraitAllocs_self hValid freshMinId nextRemap rest
      (fun b hb => hSub b (.tail _ hb))

theorem mutability_beq_refl : ∀ m : Mutability, Mutability.beq m m = true
  | .shared => rfl
  | .mut => rfl

theorem collectProjectedTraitUpdates_self {spans : List OpenTraitCallSpan}
    {callCm : CallerMemory}
    (hValid : validCallerMemory callCm = true)
    (hNoOwned : ∀ sp, sp ∈ spans → sp.isOwnedHeap = false) :
    ∀ xs : List Allocation,
      (∀ a, a ∈ xs → a ∈ callCm.allocations) →
      collectProjectedTraitUpdates spans callCm [] xs = some ([], [])
  | [], _ => rfl
  | a :: rest, hSub => by
    dsimp only [collectProjectedTraitUpdates, collectProjectedOneUpdate]
    have hFind : findAllocation a.allocId callCm.allocations = some a :=
      findAllocation_self_of_allocIdsValid [] callCm.allocations []
        (fun _ hp => by nomatch hp) hValid a (hSub a (.head _))
    have hNoOwnedAny :
        spans.any (fun sp => sp.isOwnedHeap && Nat.beq sp.allocId a.allocId) =
          false := by
      have hWalk :
          ∀ ss : List OpenTraitCallSpan,
            (∀ sp, sp ∈ ss → sp.isOwnedHeap = false) →
            ss.any (fun sp =>
              sp.isOwnedHeap && Nat.beq sp.allocId a.allocId) = false := by
        intro ss hAll
        induction ss with
        | nil => rfl
        | cons s sr ih =>
          dsimp only [List.any]
          rw [hAll s (.head _)]
          exact ih (fun t ht => hAll t (.tail _ ht))
      exact hWalk spans hNoOwned
    rw [hFind, hNoOwnedAny,
        collectProjectedTraitUpdates_self hValid hNoOwned rest
          (fun b hb => hSub b (.tail _ hb))]
    dsimp only
    cases hLive : a.live with
    | false => rfl
    | true =>
      rw [nat_beq_refl a.alignLog2, mutability_beq_refl a.mutability,
          nat_beq_refl a.bytes.length]
      rw [checkTraitAllocByteUpdates_self spans callCm.allocations a.allocId
            (Mutability.beq a.mutability .mut) 0 a.bytes]
      rfl

/-- Theorem 5a: Merging an unchanged projected memory (`cm' = callCm`) leaves
`mem1` completely identical (`mem2 = mem1`) for any non-owned span list. -/
theorem mergeTraitCallMem_unchanged {mem1 : MemoryState}
    {spans : List OpenTraitCallSpan} (retVal : Val)
    (hCan : CanonicalMem mem1)
    (hSpans : ∀ sp, sp ∈ spans →
      sp.isOwnedHeap = false ∧
        ∃ a, findAllocation sp.allocId mem1.allocations = some a) :
    let callCm := projectTraitCallMem mem1 spans
    mergeTraitCallMem mem1 spans callCm callCm retVal =
      .ok (mem1, callCm, retVal) := by
  intro callCm
  have hValidCm : validCallerMemory callCm = true :=
    projectTraitCallMem_valid spans hCan
  have hShared : sharedTraitSpansUnchanged callCm callCm spans = true :=
    sharedTraitSpansUnchanged_self (fun sp hsp => (hSpans sp hsp).2)
  dsimp only [mergeTraitCallMem]
  rw [hValidCm, hShared]
  rw [collectNewTraitAllocs_self hValidCm _ _ callCm.allocations
        (fun _ h => h)]
  dsimp only
  rw [collectProjectedTraitUpdates_self hValidCm
        (fun sp hsp => (hSpans sp hsp).1) callCm.allocations (fun _ h => h)]
  cases mem1
  rfl

/-- Theorem 5b: Signature-list-generic read-only trait-call merge identity:
for ANY valid `ds : List OpenCallArgDesc`, an unchanged post-call memory
`cm' = callCm` merges to `.ok (mem1, callCm, retVal)` with
`MemFrameExt keepAll mem1 mem1` and preserves `descListValidInMem mem1 ds`. -/
theorem mergeTraitCallMem_unchanged_of_descList {mem1 : MemoryState}
    {ds : List OpenCallArgDesc} (retVal : Val)
    (hCan : CanonicalMem mem1)
    (hValid : descListValidInMem mem1 ds = true) :
    let spans := descListSpans ds
    let callCm := projectTraitCallMem mem1 spans
    mergeTraitCallMem mem1 spans callCm callCm retVal =
      .ok (mem1, callCm, retVal) ∧
      MemFrameExt keepAll mem1 mem1 ∧
      descListValidInMem mem1 ds = true := by
  intro spans callCm
  have hLive := descListSpans_live_in_mem hValid
  exact ⟨mergeTraitCallMem_unchanged retVal hCan
          (fun sp hsp =>
            let ⟨hNo, a, hFind, _⟩ := hLive sp hsp
            ⟨hNo, a, hFind⟩),
         MemFrameExt.refl keepAll hCan,
         hValid⟩

/-! ## 6. General Unprojected Frame Preservation & Mutable Window Write-Back -/

theorem nextAllocIdAfterAllocs_ge :
    ∀ (cur : AllocId) (xs : List Allocation),
      cur ≤ nextAllocIdAfterAllocs cur xs
  | cur, [] => Nat.le_refl cur
  | cur, a :: rest =>
    Nat.le_trans
      (nat_le_max_left cur
        (Nat.max a.allocId (maxByteProvAllocId a.bytes) + 1))
      (nextAllocIdAfterAllocs_ge _ rest)

theorem collectProjectedOneUpdate_allocId {spans : List OpenTraitCallSpan}
    {cm' : CallerMemory} {tbl : List (AllocId × AllocId)}
    {a u : Allocation} {b : Bool}
    (h : collectProjectedOneUpdate spans cm' tbl a = some (some u, b)) :
    u.allocId = a.allocId := by
  dsimp only [collectProjectedOneUpdate] at h
  cases hFind : findAllocation a.allocId cm'.allocations with
  | none =>
    rw [hFind] at h
    dsimp only at h
    cases hOwn :
        spans.any
          (fun sp => sp.isOwnedHeap && Nat.beq sp.allocId a.allocId) with
    | false => rw [hOwn] at h; nomatch h
    | true =>
      rw [hOwn] at h
      injection h with hp
      injection hp with hu _
      injection hu with hu'
      rw [← hu']
  | some a' =>
    rw [hFind] at h
    dsimp only at h
    cases hDead' : (!a'.live) with
    | true =>
      rw [hDead'] at h
      cases hOwn :
          spans.any
            (fun sp => sp.isOwnedHeap && Nat.beq sp.allocId a.allocId) with
      | true =>
        rw [hOwn] at h
        injection h with hp
        injection hp with hu _
        injection hu with hu'
        rw [← hu']
      | false =>
        rw [hOwn] at h
        cases hDeadA : (!a.live) with
        | true => rw [hDeadA] at h; nomatch h
        | false => rw [hDeadA] at h; nomatch h
    | false =>
      rw [hDead'] at h
      cases hMeta :
          (!a.live || !Nat.beq a'.alignLog2 a.alignLog2 ||
            !Mutability.beq a'.mutability a.mutability ||
            !Nat.beq a'.bytes.length a.bytes.length) with
      | true => rw [hMeta] at h; nomatch h
      | false =>
        rw [hMeta] at h
        cases hBytes :
            checkTraitAllocByteUpdates spans cm'.allocations a.allocId
              (Mutability.beq a.mutability .mut) 0 a.bytes a'.bytes with
        | none => rw [hBytes] at h; nomatch h
        | some chg =>
          rw [hBytes] at h
          cases chg with
          | false => nomatch h
          | true =>
            injection h with hp
            injection hp with hu _
            injection hu with hu'
            rw [← hu']

theorem collectProjectedUpdates_sub_ids {spans : List OpenTraitCallSpan}
    {cm' : CallerMemory} {tbl : List (AllocId × AllocId)} :
    ∀ {xs upds muts : List Allocation},
      collectProjectedTraitUpdates spans cm' tbl xs = some (upds, muts) →
      ∀ u, u ∈ upds → ∃ a, a ∈ xs ∧ u.allocId = a.allocId
  | [], _, _, h, _, hu => by
    injection h with hEq
    injection hEq with hUpds _
    rw [← hUpds] at hu
    nomatch hu
  | a :: rest, upds, muts, h, v, hv => by
    dsimp only [collectProjectedTraitUpdates] at h
    cases hOne : collectProjectedOneUpdate spans cm' tbl a with
    | none => rw [hOne] at h; nomatch h
    | some onePair =>
      rw [hOne] at h
      cases hTail : collectProjectedTraitUpdates spans cm' tbl rest with
      | none =>
        rw [hTail] at h
        cases onePair with
        | mk optU b =>
          cases optU with
          | none => nomatch h
          | some _ => cases b <;> nomatch h
      | some tailPair =>
        rw [hTail] at h
        cases onePair with
        | mk optU b =>
          cases tailPair with
          | mk updsR mutsR =>
            cases optU with
            | none =>
              injection h with hp
              injection hp with hU _
              rw [← hU] at hv
              have ⟨src, hIn, hId⟩ := collectProjectedUpdates_sub_ids hTail v hv
              exact ⟨src, .tail _ hIn, hId⟩
            | some w =>
              cases b with
              | false =>
                injection h with hp
                injection hp with hU _
                rw [← hU] at hv
                cases hv with
                | head _ =>
                  exact ⟨a, .head _, collectProjectedOneUpdate_allocId hOne⟩
                | tail _ ht =>
                  have ⟨src, hIn, hId⟩ :=
                    collectProjectedUpdates_sub_ids hTail v ht
                  exact ⟨src, .tail _ hIn, hId⟩
              | true =>
                injection h with hp
                injection hp with hU _
                rw [← hU] at hv
                cases hv with
                | head _ =>
                  exact ⟨a, .head _, collectProjectedOneUpdate_allocId hOne⟩
                | tail _ ht =>
                  have ⟨src, hIn, hId⟩ :=
                    collectProjectedUpdates_sub_ids hTail v ht
                  exact ⟨src, .tail _ hIn, hId⟩

theorem findAllocation_replaceTraitAllocationsList_ne {aid : AllocId} :
    ∀ (upds allocs : List Allocation),
      (∀ u, u ∈ upds → aid ≠ u.allocId) →
      findAllocation aid (replaceTraitAllocationsList allocs upds) =
        findAllocation aid allocs
  | [], _, _ => rfl
  | u :: rest, allocs, hNe => by
    unfold replaceTraitAllocationsList
    rw [findAllocation_replaceTraitAllocationsList_ne rest
          (replaceAllocation u allocs) (fun v hv => hNe v (.tail _ hv)),
        findAllocation_replaceAllocation_ne (hNe u (.head _))]

theorem mem_filter_pred {α : Type} {pred : α → Bool} :
    ∀ {xs : List α} {x : α}, x ∈ xs.filter pred → pred x = true
  | [], _, h => by nomatch h
  | y :: ys, x, h => by
    dsimp only [List.filter] at h
    cases hPy : pred y with
    | false => rw [hPy] at h; exact mem_filter_pred h
    | true =>
      rw [hPy] at h
      cases h with
      | head _ => exact hPy
      | tail _ ht => exact mem_filter_pred ht

/-- Theorem 6a: Every `.ok` outcome of `mergeTraitCallMem` monotonically
advances `nextAllocId` and preserves byte-for-byte every caller allocation in
`mem1` not referenced by `spans`. -/
theorem mergeTraitCallMem_preserves_unprojected {mem1 mem2 : MemoryState}
    {spans : List OpenTraitCallSpan} {cm' cmRemapped : CallerMemory}
    {retVal retVal' : Val}
    (hMerge :
      mergeTraitCallMem mem1 spans (projectTraitCallMem mem1 spans) cm' retVal =
        .ok (mem2, cmRemapped, retVal')) :
    mem1.nextAllocId ≤ mem2.nextAllocId ∧
      ∀ aid a,
        spans.any (fun sp => Nat.beq sp.allocId aid) = false →
        findAllocation aid mem1.allocations = some a →
        findAllocation aid mem2.allocations = some a := by
  unfold mergeTraitCallMem at hMerge
  cases hG :
      (!validCallerMemory cm' ||
        !sharedTraitSpansUnchanged
          (projectTraitCallMem mem1 spans) cm' spans) with
  | true => rw [hG] at hMerge; nomatch hMerge
  | false =>
    rw [hG] at hMerge
    dsimp only at hMerge
    cases hNew :
        collectNewTraitAllocs (projectTraitCallMem mem1 spans) cm' _ _
          cm'.allocations with
    | none => rw [hNew] at hMerge; nomatch hMerge
    | some newPair =>
      cases newPair with
      | mk newAllocs tbl =>
        rw [hNew] at hMerge
        dsimp only at hMerge
        cases hUpd :
            collectProjectedTraitUpdates spans cm' tbl
              (projectTraitCallMem mem1 spans).allocations with
        | none => rw [hUpd] at hMerge; nomatch hMerge
        | some updPair =>
          cases updPair with
          | mk upds muts =>
            rw [hUpd] at hMerge
            injection hMerge with hTup
            injection hTup with hMem2 _
            rw [← hMem2]
            refine ⟨nextAllocIdAfterAllocs_ge mem1.nextAllocId _, ?_⟩
            intro aid a hNotSpan hFind1
            have hAllNe : ∀ u, u ∈ upds → aid ≠ u.allocId := by
              intro u hu hEqId
              have ⟨src, hInProj, hUId⟩ :=
                collectProjectedUpdates_sub_ids hUpd u hu
              have hAnySrc := mem_filter_pred hInProj
              rw [hEqId, hUId, hAnySrc] at hNotSpan
              nomatch hNotSpan
            have hFind1' :
                findAllocation aid
                  (replaceTraitAllocationsList mem1.allocations upds) =
                    some a := by
              rw [findAllocation_replaceTraitAllocationsList_ne upds
                    mem1.allocations hAllNe]
              exact hFind1
            cases remapNewTraitAllocs tbl newAllocs with
            | nil => exact hFind1'
            | cons _ _ => exact findAllocation_append_left hFind1'

/-- Splice `newWindow` over `[off, off + newWindow.length)` inside `bs`. -/
noncomputable def spliceWindowBytes (bs : List AllocByte) (off : Nat)
    (newWindow : List AllocByte) : List AllocByte :=
  bs.take off ++ newWindow ++ bs.drop (off + newWindow.length)

/-- Functional helper producing post-call `CallerMemory` when a `&mut H` callee
updates `[off, off + newWindow.length)` of allocation `aid`. -/
noncomputable def updateCallerAllocWindow (cm : CallerMemory) (aid : AllocId)
    (off : Nat) (newWindow : List AllocByte) : CallerMemory :=
  match findAllocation aid cm.allocations with
  | none => cm
  | some a =>
    ⟨replaceAllocation
      { a with bytes := spliceWindowBytes a.bytes off newWindow }
      cm.allocations⟩

theorem spliceWindowBytes_length :
    ∀ (off : Nat) (bs patch : List AllocByte),
      off + patch.length ≤ bs.length →
      (spliceWindowBytes bs off patch).length = bs.length
  | 0, bs, patch, hLe => by
    unfold spliceWindowBytes
    dsimp only [List.take, List.nil_append]
    rw [List.length_append, Nat.zero_add]
    have hDrop :
        ∀ (n : Nat) (ys : List AllocByte),
          (ys.drop n).length = ys.length - n := by
      intro n ys
      induction n generalizing ys with
      | zero => exact (Nat.sub_zero ys.length).symm
      | succ k ih =>
        cases ys with
        | nil => exact (Nat.zero_sub (k + 1)).symm
        | cons _ rest =>
          dsimp only [List.drop, List.length]
          rw [ih rest]
          exact (Nat.succ_sub_succ_eq_sub rest.length k).symm
    rw [Nat.zero_add] at hLe
    rw [hDrop patch.length bs]
    exact Nat.add_sub_of_le hLe
  | _ + 1, [], _, hLe => by
    rw [Nat.succ_add] at hLe
    nomatch hLe
  | off + 1, b :: bs, patch, hLe => by
    unfold spliceWindowBytes
    have hLe' : off + patch.length ≤ bs.length := by
      rw [Nat.succ_add] at hLe
      exact Nat.le_of_succ_le_succ hLe
    have hShift : off + 1 + patch.length = (off + patch.length) + 1 := by
      rw [Nat.add_assoc, Nat.add_comm 1 patch.length, ← Nat.add_assoc]
    rw [hShift]
    change
      (b :: (bs.take off ++ patch ++ bs.drop (off + patch.length))).length =
        (b :: bs).length
    exact congrArg Nat.succ (spliceWindowBytes_length off bs patch hLe')

theorem spliceWindowBytes_drop_take :
    ∀ (off : Nat) (bs patch : List AllocByte),
      off + patch.length ≤ bs.length →
      ((spliceWindowBytes bs off patch).drop off).take patch.length = patch
  | 0, bs, patch, _ => by
    unfold spliceWindowBytes
    dsimp only [List.take, List.drop, List.nil_append]
    have hTakeApp :
        ∀ (xs ys : List AllocByte), (xs ++ ys).take xs.length = xs := by
      intro xs ys
      induction xs with
      | nil => rfl
      | cons x xr ih =>
        dsimp only [List.cons_append, List.length, List.take]
        exact congrArg (List.cons x) ih
    exact hTakeApp patch (bs.drop (0 + patch.length))
  | _ + 1, [], _, hLe => by
    rw [Nat.succ_add] at hLe
    nomatch hLe
  | off + 1, b :: bs, patch, hLe => by
    unfold spliceWindowBytes
    have hLe' : off + patch.length ≤ bs.length := by
      rw [Nat.succ_add] at hLe
      exact Nat.le_of_succ_le_succ hLe
    have hShift : off + 1 + patch.length = (off + patch.length) + 1 := by
      rw [Nat.add_assoc, Nat.add_comm 1 patch.length, ← Nat.add_assoc]
    rw [hShift]
    change
      ((b :: spliceWindowBytes bs off patch).drop (off + 1)).take patch.length =
        patch
    dsimp only [List.drop]
    exact spliceWindowBytes_drop_take off bs patch hLe'

theorem checkUpdates_prefix_eq (spans : List OpenTraitCallSpan)
    (cmAllocs : List Allocation) (aid : AllocId) :
    ∀ (i : Nat) (pref r1 r2 : List AllocByte),
      checkTraitAllocByteUpdates spans cmAllocs aid true i
        (pref ++ r1) (pref ++ r2) =
      checkTraitAllocByteUpdates spans cmAllocs aid true (i + pref.length)
        r1 r2
  | i, [], _, _ => by
    dsimp only [List.nil_append, List.length]
    rw [Nat.add_zero]
  | i, b :: ps, r1, r2 => by
    dsimp only [List.cons_append, List.length, checkTraitAllocByteUpdates]
    rw [allocByteBeq_refl b]
    change checkTraitAllocByteUpdates spans cmAllocs aid true (i + 1)
        (ps ++ r1) (ps ++ r2) = _
    rw [checkUpdates_prefix_eq spans cmAllocs aid (i + 1) ps r1 r2]
    have hAdd : i + 1 + ps.length = i + (ps.length + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 ps.length]
    rw [hAdd]

theorem checkUpdates_window_ok {spans : List OpenTraitCallSpan}
    {cmAllocs : List Allocation} {aid : AllocId} {baseOff sz : Nat}
    (hHeadSpan :
      ∀ i, baseOff ≤ i → i < baseOff + sz →
        byteInWritableTraitSpan spans aid i = true) :
    ∀ (k : Nat) (oldW newW tail : List AllocByte),
      k + newW.length = sz →
      oldW.length = newW.length →
      bytesProvInTraitAllocs cmAllocs newW = true →
      ∃ chg,
        checkTraitAllocByteUpdates spans cmAllocs aid true (baseOff + k)
          (oldW ++ tail) (newW ++ tail) = some chg ∧
        (chg = false → oldW = newW)
  | _, [], [], tail, _, _, _ => by
    dsimp only [List.nil_append]
    rw [checkTraitAllocByteUpdates_self]
    exact ⟨false, rfl, fun _ => rfl⟩
  | _, [], _ :: _, _, _, hLen, _ => by nomatch hLen
  | _, _ :: _, [], _, _, hLen, _ => by nomatch hLen
  | k, b1 :: r1, b2 :: r2, tail, hSum, hLen, hProv => by
    dsimp only [List.cons_append, List.length] at hSum hLen
    have hSum' : (k + 1) + r2.length = sz := by
      rw [Nat.add_assoc, Nat.add_comm 1 r2.length]
      exact hSum
    have hProvB2 : allocByteProvOk cmAllocs b2 = true := bool_and_left hProv
    have hProvTail : bytesProvInTraitAllocs cmAllocs r2 = true :=
      bool_and_right hProv
    have hShift : baseOff + k + 1 = baseOff + (k + 1) :=
      Nat.add_assoc baseOff k 1
    have ⟨chgTail, hTailChk, hEqTail⟩ :=
      checkUpdates_window_ok hHeadSpan (k + 1) r1 r2 tail hSum'
        (Nat.succ.inj hLen) hProvTail
    dsimp only [List.cons_append, checkTraitAllocByteUpdates]
    cases hEqB : allocByteBeq b1 b2 with
    | true =>
      rw [hShift, hTailChk]
      exact ⟨chgTail, rfl,
             fun hF => by rw [eq_of_allocByteBeq hEqB, hEqTail hF]⟩
    | false =>
      have hInSpan :
          byteInWritableTraitSpan spans aid (baseOff + k) = true := by
        apply hHeadSpan (baseOff + k) (Nat.le_add_right baseOff k)
        have hKLt : k < sz := by
          rw [← hSum]
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
            (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le r2.length)) k)
        exact Nat.add_lt_add_left hKLt baseOff
      rw [hInSpan, hProvB2, hShift, hTailChk]
      exact ⟨true, rfl, fun hF => by nomatch hF⟩

theorem take_drop_len_split :
    ∀ (off sz : Nat) (bs : List AllocByte),
      off + sz ≤ bs.length →
      (bs.take off).length = off ∧
        ((bs.drop off).take sz).length = sz ∧
        bs = bs.take off ++ (bs.drop off).take sz ++ bs.drop (off + sz)
  | 0, sz, bs, hLe => by
    dsimp only [List.take, List.drop, List.length, List.nil_append]
    rw [Nat.zero_add] at hLe
    rw [Nat.zero_add]
    have hSplit0 :
        ∀ (n : Nat) (xs : List AllocByte),
          n ≤ xs.length →
          (xs.take n).length = n ∧ xs = xs.take n ++ xs.drop n := by
      intro n xs hN
      induction n generalizing xs with
      | zero => exact ⟨rfl, rfl⟩
      | succ k ih =>
        cases xs with
        | nil => nomatch hN
        | cons x xr =>
          dsimp only [List.take, List.drop, List.length] at hN
          dsimp only [List.take, List.drop, List.length]
          have ⟨hL, hE⟩ := ih xr (Nat.le_of_succ_le_succ hN)
          exact ⟨congrArg Nat.succ hL, congrArg (List.cons x) hE⟩
    have ⟨hL, hE⟩ := hSplit0 sz bs hLe
    exact ⟨rfl, hL, hE⟩
  | _ + 1, _, [], hLe => by
    rw [Nat.succ_add] at hLe
    nomatch hLe
  | off + 1, sz, b :: bs, hLe => by
    have hLe' : off + sz ≤ bs.length := by
      rw [Nat.succ_add] at hLe
      exact Nat.le_of_succ_le_succ hLe
    have ⟨hL1, hL2, hE⟩ := take_drop_len_split off sz bs hLe'
    have hShift : off + 1 + sz = (off + sz) + 1 := by
      rw [Nat.add_assoc, Nat.add_comm 1 sz, ← Nat.add_assoc]
    dsimp only [List.take, List.drop, List.length]
    rw [hShift]
    dsimp only [List.drop, List.cons_append]
    exact ⟨congrArg Nat.succ hL1, hL2, congrArg (List.cons b) hE⟩

/-- Theorem 6b: Single-mutable-head trait-call merge (`[&mut H, ...]` such as
`Hasher::update(&mut self, data: &[u8])`): writing any `newWindow` of length
`szH` (with valid provenances) into `[off, off + szH)` of `aidH` succeeds in
`mergeTraitCallMem`, preserves `CanonicalMem`, satisfies
`MemFrameExt (keepExcept aidH) mem1 mem2`, updates `aidH`'s window to
`newWindow`, and preserves `descListValidInMem mem2 (dMut :: dsRo)`. -/
theorem mergeTraitCallMem_mut_head_splice {mem1 : MemoryState}
    {szH alH : Nat} {ptrH : PtrVal} {aidH : AllocId}
    {dsRo : List OpenCallArgDesc} {newWindow : List AllocByte} (retVal : Val)
    (hCan : CanonicalMem mem1)
    (hAidH : ptrH.allocId = some aidH)
    (hDisjId : ∀ aid, aid ∈ descListAllocIds dsRo → aid ≠ aidH)
    (hValid :
      descListValidInMem mem1 (.mutParamRef szH alH ptrH :: dsRo) = true)
    (hWinLen : newWindow.length = szH)
    (hWinProv : bytesProvInTraitAllocs [] newWindow = true) :
    let dMut := OpenCallArgDesc.mutParamRef szH alH ptrH
    let spans := descListSpans (dMut :: dsRo)
    let callCm := projectTraitCallMem mem1 spans
    let cm' := updateCallerAllocWindow callCm aidH ptrH.offsetBytes.toNat
      newWindow
    ∃ mem2 aOrig,
      findAllocation aidH mem1.allocations = some aOrig ∧
      mergeTraitCallMem mem1 spans callCm cm' retVal =
        .ok (mem2, cm', retVal) ∧
      MemFrameExt (keepExcept aidH) mem1 mem2 ∧
      findAllocation aidH mem2.allocations =
        some { aOrig with
               bytes :=
                 spliceWindowBytes aOrig.bytes ptrH.offsetBytes.toNat
                   newWindow } ∧
      descListValidInMem mem2 (dMut :: dsRo) = true := by
  intro dMut spans callCm cm'
  have hValidMut : dMut.validInMem mem1 = true := bool_and_left hValid
  have hValidRo : descListValidInMem mem1 dsRo = true := bool_and_right hValid
  have ⟨aOrig, hFindM1, hLiveA, hMutA, hIbA, hAlA⟩ :=
    sizedRefValidInMem_some_props hValidMut hAidH
  have ⟨hIdOrig, hMemOrig⟩ := findAllocation_some_mem hFindM1
  have ⟨hSzOrig, hAlOrig⟩ :=
    allocIdsValid_bounds_of_mem [] mem1.allocations aOrig hCan.validAllocs
      hMemOrig
  have hBoundsWin :
      ptrH.offsetBytes.toNat + newWindow.length ≤ aOrig.bytes.length := by
    rw [hWinLen]
    exact (nat_ble_iff _ _).mp hIbA
  have hSpansHead :
      spans =
        { isMut := true
        , isWritable := true
        , isOwnedHeap := false
        , allocId := aidH
        , offset := ptrH.offsetBytes.toNat
        , size := szH } :: descListSpans dsRo := by
    change (dMut.pureSpans ++ descListSpans dsRo) = _
    dsimp only [dMut, OpenCallArgDesc.pureSpans]
    rw [hAidH]
    rfl
  have hFindCmH : findAllocation aidH callCm.allocations = some aOrig := by
    apply findAllocation_projectTraitCallMem_of_any _ hFindM1
    rw [hSpansHead]
    dsimp only [List.any]
    rw [nat_beq_refl aidH]
    rfl
  let aUpd : Allocation :=
    { aOrig with
      bytes := spliceWindowBytes aOrig.bytes ptrH.offsetBytes.toNat newWindow }
  have hSpliceLen : aUpd.bytes.length = aOrig.bytes.length :=
    spliceWindowBytes_length ptrH.offsetBytes.toNat aOrig.bytes newWindow
      hBoundsWin
  have hCm'Eq : cm' = ⟨replaceAllocation aUpd callCm.allocations⟩ := by
    change updateCallerAllocWindow callCm aidH ptrH.offsetBytes.toNat
      newWindow = _
    unfold updateCallerAllocWindow
    rw [hFindCmH]
  have hValidCallCm : validCallerMemory callCm = true :=
    projectTraitCallMem_valid spans hCan
  have hValidCm' : validCallerMemory cm' = true := by
    rw [hCm'Eq]
    exact allocIdsValid_replaceAllocation (a' := aUpd)
      (by rw [hSpliceLen]; exact hSzOrig) hAlOrig [] callCm.allocations
      hValidCallCm
  have hSpanRoNotH :
      ∀ sp, sp ∈ descListSpans dsRo → sp.allocId ≠ aidH := by
    intro sp hsp
    have hInIds :
        ∀ (ds : List OpenCallArgDesc),
          sp ∈ descListSpans ds → sp.allocId ∈ descListAllocIds ds := by
      intro ds hIn
      induction ds with
      | nil => nomatch hIn
      | cons d rest ih =>
        have hSplit :
            ∀ (xs ys : List OpenTraitCallSpan),
              sp ∈ xs ++ ys → sp ∈ xs ∨ sp ∈ ys := by
          intro xs ys hS
          induction xs with
          | nil => exact .inr hS
          | cons _ xr ihx =>
            cases hS with
            | head _ => exact .inl (.head _)
            | tail _ ht =>
              cases ihx ht with
              | inl hl => exact .inl (.tail _ hl)
              | inr hr => exact .inr hr
        have hMemAppR :
            ∀ (xs ys : List AllocId) (z : AllocId), z ∈ ys → z ∈ xs ++ ys := by
          intro xs ys z hz
          induction xs with
          | nil => exact hz
          | cons _ xr ihx => exact .tail _ ihx
        have hMemAppL :
            ∀ (xs ys : List AllocId) (z : AllocId), z ∈ xs → z ∈ xs ++ ys := by
          intro xs ys z hz
          induction xs with
          | nil => nomatch hz
          | cons _ xr ihx =>
            cases hz with
            | head _ => exact .head _
            | tail _ ht => exact .tail _ (ihx ht)
        cases hSplit d.pureSpans (descListSpans rest) hIn with
        | inr hr =>
          exact hMemAppR d.allocIds (descListAllocIds rest) sp.allocId (ih hr)
        | inl hl =>
          apply hMemAppL d.allocIds (descListAllocIds rest) sp.allocId
          cases d with
          | sharedParamRef _ _ _ p | mutParamRef _ _ p
          | closedSliceRef _ _ _ p _ =>
            dsimp only [OpenCallArgDesc.pureSpans] at hl
            dsimp only [OpenCallArgDesc.allocIds]
            cases hp : p.allocId with
            | none => rw [hp] at hl; nomatch hl
            | some id =>
              rw [hp] at hl
              cases hl with
              | head _ => exact .head _
              | tail _ ht => nomatch ht
          | closedScalar _ _ => nomatch hl
    exact hDisjId sp.allocId (hInIds dsRo hsp)
  have hSharedOk : sharedTraitSpansUnchanged callCm cm' spans = true := by
    rw [hSpansHead]
    unfold sharedTraitSpansUnchanged
    dsimp only [ite_true, Bool.true_and]
    have hLiveRo := descListSpans_live_in_mem hValidRo
    have hWalkRo :
        ∀ ss : List OpenTraitCallSpan,
          (∀ sp, sp ∈ ss → sp ∈ descListSpans dsRo) →
          sharedTraitSpansUnchanged callCm cm' ss = true := by
      intro ss hSub
      induction ss with
      | nil => rfl
      | cons sp sr ih =>
        unfold sharedTraitSpansUnchanged
        rw [ih (fun t ht => hSub t (.tail _ ht))]
        cases sp.isWritable with
        | true => rfl
        | false =>
          dsimp only
          have ⟨_, aSp, hFindSpM, _⟩ := hLiveRo sp (hSub sp (.head _))
          have hInSpans : sp ∈ spans := by
            rw [hSpansHead]; exact .tail _ (hSub sp (.head _))
          have hFindSpCm :
              findAllocation sp.allocId callCm.allocations = some aSp :=
            findAllocation_projectTraitCallMem_of_any
              (any_span_of_mem hInSpans rfl) hFindSpM
          have hNeAUpd : sp.allocId ≠ aUpd.allocId := by
            change sp.allocId ≠ aOrig.allocId
            rw [hIdOrig]
            exact hSpanRoNotH sp (hSub sp (.head _))
          have hFindSpCm' :
              findAllocation sp.allocId cm'.allocations = some aSp := by
            rw [hCm'Eq, findAllocation_replaceAllocation_ne hNeAUpd]
            exact hFindSpCm
          rw [hFindSpCm, hFindSpCm']
          dsimp only
          have hLiveEq : (aSp.live == aSp.live) = true := by
            cases aSp.live <;> rfl
          rw [hLiveEq,
              allocBytesBeq_refl ((aSp.bytes.drop sp.offset).take sp.size)]
          rfl
    exact hWalkRo (descListSpans dsRo) (fun _ h => h)
  have hNewAllocs :
      ∀ (fMin rBase : AllocId) (xs : List Allocation),
        (∀ x, x ∈ xs → ∃ y, y ∈ callCm.allocations ∧ x.allocId = y.allocId) →
        collectNewTraitAllocs callCm cm' fMin rBase xs = some ([], []) := by
    intro fMin rBase xs hIds
    induction xs with
    | nil => rfl
    | cons x xr ih =>
      unfold collectNewTraitAllocs
      have ⟨y, hyIn, hxyId⟩ := hIds x (.head _)
      have hFindY : findAllocation x.allocId callCm.allocations = some y := by
        rw [hxyId]
        exact findAllocation_self_of_allocIdsValid [] callCm.allocations []
          (fun _ hp => by nomatch hp) hValidCallCm y hyIn
      rw [hFindY]
      exact ih (fun z hz => hIds z (.tail _ hz))
  have hCm'IdsInCallCm :
      ∀ x, x ∈ cm'.allocations →
        ∃ y, y ∈ callCm.allocations ∧ x.allocId = y.allocId := by
    intro x hx
    rw [hCm'Eq] at hx
    cases mem_replaceAllocation_or hx with
    | inl hEqUpd =>
      rw [hEqUpd]
      have ⟨_, hInCm⟩ := findAllocation_some_mem hFindCmH
      exact ⟨aOrig, hInCm, rfl⟩
    | inr hInCm => exact ⟨x, hInCm, rfl⟩
  have hProvLift :
      ∀ bs : List AllocByte,
        bytesProvInTraitAllocs [] bs = true →
        bytesProvInTraitAllocs cm'.allocations bs = true := by
    intro bs hP
    induction bs with
    | nil => rfl
    | cons b br ih =>
      cases b with
      | uninit => exact ih hP
      | init _ optP =>
        cases optP with
        | none => exact ih hP
        | some _ => nomatch hP
  have hHeadWritable :
      ∀ i, ptrH.offsetBytes.toNat ≤ i → i < ptrH.offsetBytes.toNat + szH →
        byteInWritableTraitSpan spans aidH i = true := by
    intro i hLo hHi
    unfold byteInWritableTraitSpan
    rw [hSpansHead]
    dsimp only [List.any, Bool.true_and]
    rw [nat_beq_refl aidH, (nat_ble_iff _ _).mpr hLo,
        (nat_blt_iff _ _).mpr hHi]
    rfl
  have ⟨hTakeLen, hMidLen, hOrigDecomp⟩ :=
    take_drop_len_split ptrH.offsetBytes.toNat szH aOrig.bytes
      (by rw [← hWinLen]; exact hBoundsWin)
  have ⟨chgH, hChkH, hChgFalseEq⟩ :=
    checkUpdates_window_ok hHeadWritable 0
      ((aOrig.bytes.drop ptrH.offsetBytes.toNat).take szH) newWindow
      (aOrig.bytes.drop (ptrH.offsetBytes.toNat + szH))
      (by rw [Nat.zero_add]; exact hWinLen)
      (by rw [hMidLen, hWinLen])
      (hProvLift newWindow hWinProv)
  have hFullChkH :
      checkTraitAllocByteUpdates spans cm'.allocations aOrig.allocId true 0
        aOrig.bytes aUpd.bytes = some chgH := by
    have hLhs :
        aOrig.bytes =
          aOrig.bytes.take ptrH.offsetBytes.toNat ++
            (((aOrig.bytes.drop ptrH.offsetBytes.toNat).take szH) ++
              aOrig.bytes.drop (ptrH.offsetBytes.toNat + szH)) := by
      rw [← List.append_assoc]
      exact hOrigDecomp
    have hRhs :
        aUpd.bytes =
          aOrig.bytes.take ptrH.offsetBytes.toNat ++
            (newWindow ++
              aOrig.bytes.drop (ptrH.offsetBytes.toNat + szH)) := by
      change spliceWindowBytes aOrig.bytes ptrH.offsetBytes.toNat newWindow = _
      unfold spliceWindowBytes
      rw [hWinLen, List.append_assoc]
    rw [hLhs, hRhs,
        checkUpdates_prefix_eq spans cm'.allocations aOrig.allocId 0
          (aOrig.bytes.take ptrH.offsetBytes.toNat),
        Nat.zero_add, hTakeLen, hIdOrig]
    exact hChkH
  have hNoOwnedSpans : ∀ sp, sp ∈ spans → sp.isOwnedHeap = false := by
    intro sp hsp
    exact (descListSpans_live_in_mem hValid sp hsp).1
  have hMutOrig : aOrig.mutability = .mut := by
    cases hm : aOrig.mutability with
    | shared => rw [hm] at hMutA; nomatch hMutA
    | «mut» => rfl
  have hNotInSeen :
      ∀ (ys : List Allocation) (sn : List AllocId),
        allocIdsValid sn ys = true →
        ∀ w, w ∈ ys → ∀ s, s ∈ sn → w.allocId ≠ s := by
    intro ys sn hV w hw
    induction ys generalizing sn with
    | nil => nomatch hw
    | cons y ys' ihy =>
      have ⟨_, hyNot, _, _, hVT⟩ := allocIdsValid_head_props hV
      cases hw with
      | head _ => exact (natNotElem_iff_forall_ne w.allocId sn).mp hyNot
      | tail _ hwt =>
        intro s hs
        exact ihy (y.allocId :: sn) hVT hwt s (.tail _ hs)
  have hCollectNone :
      ∀ (pref xs : List Allocation) (seen : List AllocId),
        callCm.allocations = pref ++ xs →
        (∀ p, p ∈ pref → p.allocId ∈ seen) →
        allocIdsValid seen xs = true →
        findAllocation aidH xs = none →
        collectProjectedTraitUpdates spans cm' [] xs = some ([], []) := by
    intro pref xs seen hSplitCm hPrefSeen hValXs hNone
    induction xs generalizing pref seen with
    | nil => rfl
    | cons x xr ih =>
      have ⟨_, _, _, _, hTailV⟩ := allocIdsValid_head_props hValXs
      unfold findAllocation at hNone
      cases hBeqX : Nat.beq x.allocId aidH with
      | true => rw [hBeqX] at hNone; nomatch hNone
      | false =>
        rw [hBeqX] at hNone
        have hxNeH : x.allocId ≠ aidH := by
          intro hEq; rw [hEq, nat_beq_refl] at hBeqX; nomatch hBeqX
        have hNoOwnX :
            spans.any
              (fun sp => sp.isOwnedHeap && Nat.beq sp.allocId x.allocId) =
                false := by
          have hW :
              ∀ ss : List OpenTraitCallSpan,
                (∀ sp, sp ∈ ss → sp.isOwnedHeap = false) →
                ss.any (fun sp =>
                  sp.isOwnedHeap && Nat.beq sp.allocId x.allocId) = false := by
            intro ss hAll
            induction ss with
            | nil => rfl
            | cons s sr ihs =>
              dsimp only [List.any]
              rw [hAll s (.head _)]
              exact ihs (fun t ht => hAll t (.tail _ ht))
          exact hW spans hNoOwnedSpans
        have hFindXCm :
            findAllocation x.allocId callCm.allocations = some x := by
          rw [hSplitCm]
          exact findAllocation_self_of_allocIdsValid pref (x :: xr) seen
            hPrefSeen hValXs x (.head _)
        have hFindXCm' :
            findAllocation x.allocId cm'.allocations = some x := by
          rw [hCm'Eq,
              findAllocation_replaceAllocation_ne
                (by
                  change x.allocId ≠ aOrig.allocId
                  rw [hIdOrig]; exact hxNeH)]
          exact hFindXCm
        have hPrefNext :
            ∀ p, p ∈ pref ++ [x] → p.allocId ∈ x.allocId :: seen := by
          intro p hp
          have hApp :
              ∀ ys : List Allocation, p ∈ ys ++ [x] → p ∈ ys ∨ p = x := by
            intro ys hIn
            induction ys with
            | nil =>
              cases hIn with
              | head _ => exact .inr rfl
              | tail _ ht => nomatch ht
            | cons _ yr ihy =>
              cases hIn with
              | head _ => exact .inl (.head _)
              | tail _ ht =>
                cases ihy ht with
                | inl hl => exact .inl (.tail _ hl)
                | inr hr => exact .inr hr
          cases hApp pref hp with
          | inl hl => exact .tail _ (hPrefSeen p hl)
          | inr hr => rw [hr]; exact .head _
        have hTailEq := ih (pref ++ [x]) (x.allocId :: seen)
          (by rw [List.append_assoc]; exact hSplitCm) hPrefNext hTailV hNone
        dsimp only [collectProjectedTraitUpdates, collectProjectedOneUpdate]
        rw [hNoOwnX, hFindXCm', hTailEq]
        dsimp only
        cases hxLive : x.live with
        | false => rfl
        | true =>
          rw [nat_beq_refl x.alignLog2, mutability_beq_refl x.mutability,
              nat_beq_refl x.bytes.length, checkTraitAllocByteUpdates_self]
          rfl
  have hCollectSome :
      ∀ (pref xs : List Allocation) (seen : List AllocId),
        callCm.allocations = pref ++ xs →
        (∀ p, p ∈ pref → p.allocId ∈ seen) →
        allocIdsValid seen xs = true →
        findAllocation aidH xs = some aOrig →
        collectProjectedTraitUpdates spans cm' [] xs =
          some (if chgH then [aUpd] else [], if chgH then [aUpd] else []) := by
    intro pref xs seen hSplitCm hPrefSeen hValXs hSome
    induction xs generalizing pref seen with
    | nil => nomatch hSome
    | cons x xr ih =>
      have ⟨_, _, _, _, hTailV⟩ := allocIdsValid_head_props hValXs
      have hNoOwnX :
          spans.any
            (fun sp => sp.isOwnedHeap && Nat.beq sp.allocId x.allocId) =
              false := by
        have hW :
            ∀ ss : List OpenTraitCallSpan,
              (∀ sp, sp ∈ ss → sp.isOwnedHeap = false) →
              ss.any (fun sp =>
                sp.isOwnedHeap && Nat.beq sp.allocId x.allocId) = false := by
          intro ss hAll
          induction ss with
          | nil => rfl
          | cons s sr ihs =>
            dsimp only [List.any]
            rw [hAll s (.head _)]
            exact ihs (fun t ht => hAll t (.tail _ ht))
        exact hW spans hNoOwnedSpans
      have hPrefNext :
          ∀ p, p ∈ pref ++ [x] → p.allocId ∈ x.allocId :: seen := by
        intro p hp
        have hApp : ∀ ys : List Allocation, p ∈ ys ++ [x] → p ∈ ys ∨ p = x := by
          intro ys hIn
          induction ys with
          | nil =>
            cases hIn with
            | head _ => exact .inr rfl
            | tail _ ht => nomatch ht
          | cons _ yr ihy =>
            cases hIn with
            | head _ => exact .inl (.head _)
            | tail _ ht =>
              cases ihy ht with
              | inl hl => exact .inl (.tail _ hl)
              | inr hr => exact .inr hr
        cases hApp pref hp with
        | inl hl => exact .tail _ (hPrefSeen p hl)
        | inr hr => rw [hr]; exact .head _
      unfold findAllocation at hSome
      cases hBeqX : Nat.beq x.allocId aidH with
      | true =>
        rw [hBeqX] at hSome
        injection hSome with hXEq
        subst hXEq
        have hNoneXr : findAllocation aidH xr = none :=
          findAllocation_none_of_forall_ne (fun z hz hEqZ =>
            hNotInSeen xr (x.allocId :: seen) hTailV z hz x.allocId (.head _)
              (hEqZ.trans hIdOrig.symm))
        have hTailNone := hCollectNone (pref ++ [x]) xr (x.allocId :: seen)
          (by rw [List.append_assoc]; exact hSplitCm) hPrefNext hTailV hNoneXr
        have hFindUpdCm' :
            findAllocation x.allocId cm'.allocations = some aUpd := by
          rw [hCm'Eq]
          have hFindSelf :
              findAllocation aUpd.allocId callCm.allocations = some x := by
            change findAllocation x.allocId callCm.allocations = some x
            rw [hIdOrig]
            exact hFindCmH
          exact findAllocation_replaceAllocation_self hFindSelf
        dsimp only [collectProjectedTraitUpdates, collectProjectedOneUpdate,
                    aUpd]
        rw [hNoOwnX, hFindUpdCm', hTailNone]
        dsimp only
        rw [hLiveA, nat_beq_refl x.alignLog2, mutability_beq_refl x.mutability,
            hSpliceLen, nat_beq_refl x.bytes.length, hMutOrig]
        dsimp only [Mutability.beq]
        rw [hFullChkH]
        cases chgH <;> rfl
      | false =>
        rw [hBeqX] at hSome
        have hxNeH : x.allocId ≠ aidH := by
          intro hEq; rw [hEq, nat_beq_refl] at hBeqX; nomatch hBeqX
        have hFindXCm :
            findAllocation x.allocId callCm.allocations = some x := by
          rw [hSplitCm]
          exact findAllocation_self_of_allocIdsValid pref (x :: xr) seen
            hPrefSeen hValXs x (.head _)
        have hFindXCm' :
            findAllocation x.allocId cm'.allocations = some x := by
          rw [hCm'Eq,
              findAllocation_replaceAllocation_ne
                (by
                  change x.allocId ≠ aOrig.allocId
                  rw [hIdOrig]; exact hxNeH)]
          exact hFindXCm
        have hTailSome := ih (pref ++ [x]) (x.allocId :: seen)
          (by rw [List.append_assoc]; exact hSplitCm) hPrefNext hTailV hSome
        dsimp only [collectProjectedTraitUpdates, collectProjectedOneUpdate]
        rw [hNoOwnX, hFindXCm', hTailSome]
        dsimp only
        cases hxLive : x.live with
        | false => rfl
        | true =>
          rw [nat_beq_refl x.alignLog2, mutability_beq_refl x.mutability,
              nat_beq_refl x.bytes.length, checkTraitAllocByteUpdates_self]
          rfl
  have hProjRes := hCollectSome [] callCm.allocations [] rfl
    (fun _ hp => by nomatch hp) hValidCallCm hFindCmH
  cases chgH with
  | false =>
    have hWinSame :
        (aOrig.bytes.drop ptrH.offsetBytes.toNat).take szH = newWindow :=
      hChgFalseEq rfl
    have hUpdEqOrig :
        { aOrig with
          bytes :=
            spliceWindowBytes aOrig.bytes ptrH.offsetBytes.toNat newWindow } =
          aOrig := by
      cases aOrig with
      | mk id0 al0 mut0 bs0 lv0 =>
        dsimp only at hOrigDecomp hWinSame
        dsimp only
        have hBs :
            spliceWindowBytes bs0 ptrH.offsetBytes.toNat newWindow = bs0 := by
          unfold spliceWindowBytes
          rw [hWinLen, ← hWinSame]
          exact hOrigDecomp.symm
        rw [hBs]
    refine ⟨mem1, aOrig, hFindM1, ?_, MemFrameExt.refl (keepExcept aidH) hCan,
            by rw [hUpdEqOrig]; exact hFindM1, hValid⟩
    dsimp only [mergeTraitCallMem]
    rw [hValidCm', hSharedOk, hNewAllocs _ _ cm'.allocations hCm'IdsInCallCm]
    dsimp only
    rw [hProjRes]
    cases mem1
    rfl
  | true =>
    let nextId := nextAllocIdAfterAllocs mem1.nextAllocId [aUpd]
    let mem2 : MemoryState :=
      { nextAllocId := nextId
      , allocations := replaceAllocation aUpd mem1.allocations }
    have hNextLe : mem1.nextAllocId ≤ nextId :=
      nextAllocIdAfterAllocs_ge mem1.nextAllocId [aUpd]
    have hValidM2 : allocIdsValid [] mem2.allocations = true := by
      exact allocIdsValid_replaceAllocation (a' := aUpd)
        (by rw [hSpliceLen]; exact hSzOrig) hAlOrig [] mem1.allocations
        hCan.validAllocs
    have hBelowM2 :
        ∀ b, b ∈ mem2.allocations → b.allocId < mem2.nextAllocId := by
      intro b hb
      cases mem_replaceAllocation_or hb with
      | inl hEqB =>
        rw [hEqB]
        exact Nat.lt_of_lt_of_le (hCan.idsBelowNext aOrig hMemOrig) hNextLe
      | inr hInM1 =>
        exact Nat.lt_of_lt_of_le (hCan.idsBelowNext b hInM1) hNextLe
    have hCan2 : CanonicalMem mem2 :=
      ⟨Nat.le_trans hCan.nextAllocPos hNextLe, hValidM2, hBelowM2⟩
    have hExt12 : MemFrameExt (keepExcept aidH) mem1 mem2 := by
      refine ⟨hCan, hCan2, hNextLe, ?_⟩
      intro aid b hKeep hFindB
      unfold keepExcept at hKeep
      have hNeH : aid ≠ aidH := by
        intro hEq; rw [hEq, nat_beq_refl] at hKeep; nomatch hKeep
      have hNeUpd : aid ≠ aUpd.allocId := by
        change aid ≠ aOrig.allocId
        rw [hIdOrig]
        exact hNeH
      change findAllocation aid (replaceAllocation aUpd mem1.allocations) =
        some b
      rw [findAllocation_replaceAllocation_ne hNeUpd]
      exact hFindB
    have hFindM2H : findAllocation aidH mem2.allocations = some aUpd := by
      change findAllocation aidH (replaceAllocation aUpd mem1.allocations) =
        some aUpd
      have hSelf :
          findAllocation aUpd.allocId mem1.allocations = some aOrig := by
        change findAllocation aOrig.allocId mem1.allocations = some aOrig
        rw [hIdOrig]
        exact hFindM1
      rw [← hIdOrig]
      exact findAllocation_replaceAllocation_self hSelf
    have hMutValidM2 : dMut.validInMem mem2 = true := by
      dsimp only [dMut, OpenCallArgDesc.validInMem,
                  SizedRefValidInMem] at hValidMut
      dsimp only [dMut, OpenCallArgDesc.validInMem, SizedRefValidInMem]
      cases hLay : (!Nat.blt szH isizeMaxBytes || !Nat.ble alH 29) with
      | true => rw [hLay] at hValidMut; nomatch hValidMut
      | false =>
        cases hW : (!IntWidth.beq ptrH.width .isize) with
        | true => rw [hLay, hW] at hValidMut; nomatch hValidMut
        | false =>
          rw [hAidH]
          dsimp only
          rw [hFindM2H]
          dsimp only
          have hIbUpd : isInBounds aUpd ptrH.offsetBytes.toNat szH = true := by
            unfold isInBounds at hIbA
            unfold isInBounds
            rw [hSpliceLen]
            exact hIbA
          have hAlUpd : isAligned aUpd ptrH.offsetBytes.toNat alH = true :=
            hAlA
          rw [show aUpd.live = true from hLiveA,
              show aUpd.mutability = .mut from hMutOrig,
              hIbUpd, hAlUpd]
          rfl
    have hRoValidM2 : descListValidInMem mem2 dsRo = true :=
      descListValidInMem_mono_memFrameExt hExt12
        (fun aid hIn => by
          unfold keepExcept
          rw [nat_beq_false_of_ne (hDisjId aid hIn)]
          rfl)
        hValidRo
    refine ⟨mem2, aOrig, hFindM1, ?_, hExt12, hFindM2H, ?_⟩
    · dsimp only [mergeTraitCallMem]
      rw [hValidCm', hSharedOk, hNewAllocs _ _ cm'.allocations hCm'IdsInCallCm]
      dsimp only
      rw [hProjRes]
      rfl
    · unfold descListValidInMem
      rw [hMutValidM2, hRoValidM2]
      rfl

end Anneal.Generic

end
