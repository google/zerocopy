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
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Init.Data.Array.Basic
public import Init.Data.ByteArray.Bootstrap
public import Init.Data.String.Bootstrap
public import Trusted.Framework
public import Trusted.Framework.Link
public import Anneal.InitLemmas
public import Anneal.Framework.StepWp

public section

/-!
# Assurance and Gap-Conservation Combinators
(`Anneal.Framework.AssuranceConservation`)

Language-agnostic (`0`-TCB, `0` `._unsafe_rec`) conservation combinators over
`Trusted.Framework`, `Trusted.Framework.Link`, `Anneal.InitLemmas`, and
`Anneal.Framework.StepWp` enforcing three invariants across execution-model
wrappers, cross-language simulation adapters, and witness-checked operation
gates:

1. **Non-vacuous local body admission and totality (`ModelTotal`,
   `AdmittedTotalBody`):** Bundles static program admission
   (`M.programAdmitted prog = true`), local body lookup
   (`M.bodyAt prog defId = some body`), per-body admission
   (`M.bodyAdmitted prog body = true`), non-external classification
   (`M.bodyIsExternal body = false`), and `ModelTotal M` so stuck, unadmitted,
   or external callees can never vacuously satisfy contracts or discharge
   external stubs.
2. **Adapter-attributed `OracleGrade` meet, reference-bound boundary models, &
   provenance conservation (`oracleGradeMeet`, `intrinsicModelGaps`,
   `boundaryClaimShapeGaps`, `BoundaryRefOracle`, `withAttributedBoundary`,
   `withAttributedBoundaryLedger`, `withAttributedSimAdapter`):** Requires an
   explicit, root-pinned `BoundaryRefOracle` (`isPinnedRef`, with zero implicit
   `False` defaults, positive guest `model_total : ModelTotal M`, an inhabited
   well-formed `AdmittedTotalBody` witness `admitted_inhabited`, and mandatory
   reference outcome/divergence completeness `ref_complete`) before retaining
   any bridged `OracleGrade`, binds the reference oracle's fault, outcome, and
   divergence relations directly into the wrapped `ExecutionModel`, preserves
   full two-oracle attribution across mixed bridged meets, retains all guest
   `intrinsicModelGaps M` under a distinct composite `profileId`, gates
   `withAttributedBoundaryLedger` on both `BoundaryBridgeValid` and
   `intrinsicModelGaps M ⊆ guestLedger.effectiveGaps`, gates
   `ClaimShape.termination` over `.forwardSim` guests or boundary bridges on
   explicit disclosures, clears `liftEffects.terminates` when remapping aborts
   without `eff.noAbort`, propagates caller `shapesA` across multi-hop linking,
   and indexes both `BoundaryProvenance` and `SimProvenance` by explicit pinning
   predicates so `.ring0Pinned` is unconstructible under
   `noRing0PinnedBoundary` / `noRing0PinnedSim` and every caller-supplied
   boundary or simulation adapter records a `.boundaryAdapter` or `.simAdapter`
   `ExtAssumption` blocking `.coreVerified`.
3. **Call-site-bound `InPlaceCertGate` delta conservation & `GateProvenance`
   pinning (`noRing0PinnedGate`, `GateProvenance`, `InPlaceCertGate`,
   `GateObligation`, `GateObligation.discharge`,
   `callerGate_discharge_preserves_all_plugins`,
   `unpinned_certGate_blocks_coreVerified`,
   `inPlaceCertGate_crossGate_preserves_other_pinned_assumption`,
   `inPlaceCertGate_discharge_conserves_delta`,
   `inPlaceCertGate_pinned_solo_coreVerified_implies_allCallsSound`):** Requires
   an injective call encoder (`encodeCall` + `encodeCall_inj`) on
   `InPlaceCertGate`, binds each `.opGate` `ExtAssumption` injectively to
   `(g.opId, callBatchId, goalDigest, calls)` via collision-free length-framed
   `pairTagStr` / `listTagStr` digests (`InPlaceCertGate.batchAssumption_inj`,
   where `goalDigest` is an obligation/goal tag and `Goal` soundness rests on
   `closed_over_calls : AllCallsSound extSem calls → Goal`), and indexes
   `GateProvenance` by an explicit `isPinnedGate` predicate (`noRing0PinnedGate`
   defaulting to `fun _ => False`). `GateObligation.discharge` erases
   `ob.assumption` **only** under `.ring0Pinned`; under `.callerGate` (including
   under `noRing0PinnedGate` or for any `g' ≠ g` under `(· = g)`), all existing
   `preLedger.effectivePlugins` survive intact alongside the caller-gate
   `.opGate` disclosure, preventing cross-type or permuted-encoder gates from
   erasing another gate's call-bound assumption or reaching `.coreVerified`.

**Pinning requirement (boundary reference oracles, boundary transforms,
`SimConv`, and `InPlaceCertGate`).** Just as `ExecutionModel` is a free
parameter of `Trusted.Framework.EnvelopeTheorem` and `SimConv` is a free
parameter of `Trusted.Framework.CrossLangLinkedTheorem` (where `MirProfileV1`
and `MirProfileV2` currently set `bodyIsExternal := fun _ => false` and Ring 0
exports zero pinned `SimConv`, `BoundaryRefOracle`, `BoundaryTransform`, or
`InPlaceCertGate` instances), `isPinnedRef`, `isPinnedTransform`, `isPinnedSim`,
and `isPinnedGate` appear explicitly in theorem signatures here. Outside a
future Pass-1 verification or Pass-2 correspondence root in `Trusted.*` that
pins those predicates in its root theorem statement, specifications and proofs
must instantiate them with `noPinnedBoundaryRef`, `noRing0PinnedBoundary`,
`noRing0PinnedSim`, and `noRing0PinnedGate` (`fun _ => False`), making bridged
boundary grades without a trusted reference oracle and `.ring0Pinned` adapter or
gate provenance uninhabited.
-/

namespace Anneal.Framework.AssuranceConservation

open Trusted.Framework Anneal.InitLemmas Anneal.Framework.StepWp

/-! ## 0. Foundation-Pure List and UTF-8 String Helpers -/

theorem mem_append_left {α : Type} {x : α} :
    ∀ {l1 l2 : List α}, x ∈ l1 → x ∈ l1 ++ l2
  | [], _, h => by cases h
  | _ :: _, _, h => by
    cases h with
    | head _ => exact List.Mem.head _
    | tail _ hTl => exact List.Mem.tail _ (mem_append_left hTl)

theorem mem_append_right {α : Type} {x : α} :
    ∀ (l1 : List α) {l2 : List α}, x ∈ l2 → x ∈ l1 ++ l2
  | [], _, h => h
  | _ :: tl, _, h => List.Mem.tail _ (mem_append_right tl h)

theorem mem_of_mem_append {α : Type} {x : α} :
    ∀ {l1 l2 : List α}, x ∈ l1 ++ l2 → x ∈ l1 ∨ x ∈ l2
  | [], _, h => Or.inr h
  | _ :: _, _, h => by
    cases h with
    | head _ => exact Or.inl (List.Mem.head _)
    | tail _ hTl =>
      cases mem_of_mem_append hTl with
      | inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | inr h2 => exact Or.inr h2

theorem not_mem_append {α : Type} {x : α} {l1 l2 : List α}
    (h1 : ¬ (x ∈ l1)) (h2 : ¬ (x ∈ l2)) : ¬ (x ∈ l1 ++ l2) := by
  intro hMem
  cases mem_of_mem_append hMem with
  | inl hL => exact h1 hL
  | inr hR => exact h2 hR

private theorem list_concat_eq_append {α : Type} :
    ∀ (xs : List α) (a : α), xs.concat a = xs ++ [a]
  | [], _ => rfl
  | x :: xs, a => congrArg (List.cons x) (list_concat_eq_append xs a)

private theorem toByteArray_loop_toList :
    ∀ (bs : List UInt8) (acc : ByteArray),
      (List.toByteArray.loop bs acc).data.toList = acc.data.toList ++ bs
  | [], acc => by
    change acc.data.toList = acc.data.toList ++ []
    rw [List.append_nil]
  | b :: bs, acc => by
    cases acc with
    | mk arr =>
      cases arr with
      | mk xs =>
        change (List.toByteArray.loop bs ⟨⟨xs.concat b⟩⟩).data.toList =
          xs ++ (b :: bs)
        rw [toByteArray_loop_toList bs ⟨⟨xs.concat b⟩⟩]
        change xs.concat b ++ bs = xs ++ (b :: bs)
        rw [list_concat_eq_append, List.append_assoc]
        rfl

/-- Total, recursion-free UTF-8 `String` concatenation over locked foundation
primitives (`0` `._unsafe_rec`). -/
@[expose] def strCat (a b : String) : String :=
  ⟨a.toByteArray.append b.toByteArray,
    match a.isValidUTF8, b.isValidUTF8 with
    | ByteArray.IsValidUTF8.intro m1 hm1, ByteArray.IsValidUTF8.intro m2 hm2 =>
      ⟨m1 ++ m2,
        Eq.trans (congrArg (fun x => x.append b.toByteArray) hm1)
          (Eq.trans (congrArg (fun y => (List.utf8Encode m1).append y) hm2)
            (Eq.symm
              (Eq.trans
                (congrArg List.toByteArray
                  (@List.flatMap_append _ _ m1 m2 String.utf8EncodeChar))
                (@List.toByteArray_append'
                  (m1.flatMap String.utf8EncodeChar)
                  (m2.flatMap String.utf8EncodeChar)))))⟩⟩

theorem strCat_bytes_eq (a b : String) :
    (strCat a b).toByteArray.data.toList =
      a.toByteArray.data.toList ++ b.toByteArray.data.toList := by
  cases a.isValidUTF8 with
  | intro m1 hm1 =>
    cases b.isValidUTF8 with
    | intro m2 hm2 =>
      have hApp :
          a.toByteArray.append b.toByteArray =
            List.toByteArray ((m1 ++ m2).flatMap String.utf8EncodeChar) :=
        Eq.trans (congrArg (fun x => x.append b.toByteArray) hm1)
          (Eq.trans (congrArg (fun y => (List.utf8Encode m1).append y) hm2)
            (Eq.symm
              (Eq.trans
                (congrArg List.toByteArray
                  (@List.flatMap_append _ _ m1 m2 String.utf8EncodeChar))
                (@List.toByteArray_append'
                  (m1.flatMap String.utf8EncodeChar)
                  (m2.flatMap String.utf8EncodeChar)))))
      change (a.toByteArray.append b.toByteArray).data.toList =
        a.toByteArray.data.toList ++ b.toByteArray.data.toList
      rw [hApp, hm1, hm2]
      change
        (List.toByteArray.loop ((m1 ++ m2).flatMap String.utf8EncodeChar)
          ByteArray.empty).data.toList =
        (List.toByteArray.loop (m1.flatMap String.utf8EncodeChar)
          ByteArray.empty).data.toList ++
        (List.toByteArray.loop (m2.flatMap String.utf8EncodeChar)
          ByteArray.empty).data.toList
      rw [toByteArray_loop_toList, toByteArray_loop_toList,
          toByteArray_loop_toList]
      change
        [] ++ (m1 ++ m2).flatMap String.utf8EncodeChar =
          ([] ++ m1.flatMap String.utf8EncodeChar) ++
            ([] ++ m2.flatMap String.utf8EncodeChar)
      rw [List.nil_append, List.nil_append, List.nil_append,
          List.flatMap_append]

theorem strCat_byteLen_eq (a b : String) :
    (strCat a b).toByteArray.data.toList.length =
      a.toByteArray.data.toList.length + b.toByteArray.data.toList.length := by
  rw [strCat_bytes_eq, List.length_append]

/-- Explicit `String.ofList` separator constants so `String.ofList` and
`Char.ofNat` always precede string literals in exported NDJSON dependency
cones. -/
@[expose] def emptyStr : String :=
  String.ofList (List.map Char.ofNat [])

@[expose] def plusSep : String :=
  String.ofList [Char.ofNat 43]

@[expose] def colonSep : String :=
  String.ofList [Char.ofNat 58]

@[expose] def boundarySep : String :=
  String.ofList
    [Char.ofNat 43, Char.ofNat 98, Char.ofNat 111, Char.ofNat 117,
     Char.ofNat 110, Char.ofNat 100, Char.ofNat 97, Char.ofNat 114,
     Char.ofNat 121, Char.ofNat 58]

@[expose] def charA : Char :=
  Char.ofNat 97

@[expose] def charColon : Char :=
  Char.ofNat 58

theorem strOfChars_bytes_eq (cs : List Char) :
    (String.ofList cs).toByteArray.data.toList =
      cs.flatMap String.utf8EncodeChar := by
  change
    (List.toByteArray.loop (cs.flatMap String.utf8EncodeChar)
      ByteArray.empty).data.toList =
    cs.flatMap String.utf8EncodeChar
  rw [toByteArray_loop_toList]
  exact List.nil_append _

theorem string_eq_of_byteList_eq {a b : String}
    (h : a.toByteArray.data.toList = b.toByteArray.data.toList) :
    a = b :=
  match a, b, h with
  | ⟨⟨⟨_⟩⟩, _⟩, ⟨⟨⟨_⟩⟩, _⟩, hEq => by
    dsimp only at hEq
    subst hEq
    rfl

@[expose] def natUnaryChars (n : Nat) : List Char :=
  @Nat.rec (fun _ => List Char) [] (fun _ cs => charA :: cs) n

@[expose] def natUnaryBytes (n : Nat) : List UInt8 :=
  @Nat.rec (fun _ => List UInt8) [] (fun _ bs => 97 :: bs) n

private theorem utf8Encode_natUnaryChars :
    ∀ (n : Nat),
      (natUnaryChars n).flatMap String.utf8EncodeChar = natUnaryBytes n
  | 0 => rfl
  | n + 1 => congrArg (List.cons 97) (utf8Encode_natUnaryChars n)

private theorem natUnaryBytes_len :
    ∀ (n : Nat), (natUnaryBytes n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (natUnaryBytes_len n)

/-- Foundation-pure (`Nat.land`-free, `Nat.div`-free) injective unary `Nat`
tag. -/
@[expose] def natTagStr (n : Nat) : String :=
  String.ofList (natUnaryChars n)

theorem natTagStr_bytes_eq (n : Nat) :
    (natTagStr n).toByteArray.data.toList = natUnaryBytes n := by
  unfold natTagStr
  rw [strOfChars_bytes_eq, utf8Encode_natUnaryChars]

theorem natTagStr_inj {m n : Nat} (h : natTagStr m = natTagStr n) : m = n := by
  have hLen :=
    congrArg (fun s : String => s.toByteArray.data.toList.length) h
  rw [natTagStr_bytes_eq, natTagStr_bytes_eq, natUnaryBytes_len,
      natUnaryBytes_len] at hLen
  exact hLen

@[expose] def lenFramePrefix (n : Nat) : String :=
  String.ofList (natUnaryChars n ++ [charColon])

theorem lenFramePrefix_bytes_eq (n : Nat) :
    (lenFramePrefix n).toByteArray.data.toList = natUnaryBytes n ++ [58] := by
  unfold lenFramePrefix
  rw [strOfChars_bytes_eq, List.flatMap_append, utf8Encode_natUnaryChars]
  rfl

private theorem natUnaryFrame_inj :
    ∀ (m n : Nat) (xs ys : List UInt8),
      natUnaryBytes m ++ (58 :: xs) = natUnaryBytes n ++ (58 :: ys) →
      m = n ∧ xs = ys
  | 0, 0, _, _, hEq => by
    injection hEq with _ hTl
    exact ⟨rfl, hTl⟩
  | 0, _ + 1, _, _, hEq => by
    injection hEq with hHd _
    cases hHd
  | _ + 1, 0, _, _, hEq => by
    injection hEq with hHd _
    cases hHd
  | m + 1, n + 1, xs, ys, hEq => by
    injection hEq with _ hTl
    have ⟨hMN, hXY⟩ := natUnaryFrame_inj m n xs ys hTl
    exact ⟨congrArg Nat.succ hMN, hXY⟩

private theorem list_append_inj_of_len {α : Type} :
    ∀ {l1 l2 r1 r2 : List α},
      l1.length = l2.length →
      l1 ++ r1 = l2 ++ r2 →
      l1 = l2 ∧ r1 = r2
  | [], [], _, _, _, hEq => ⟨rfl, hEq⟩
  | [], _ :: _, _, _, hLen, _ => by cases hLen
  | _ :: _, [], _, _, hLen, _ => by cases hLen
  | a :: l1, b :: l2, r1, r2, hLen, hEq => by
    injection hEq with hHd hTl
    injection hLen with hLenTl
    have ⟨hL, hR⟩ := list_append_inj_of_len hLenTl hTl
    rw [hHd, hL]
    exact ⟨rfl, hR⟩

/-- Collision-free length-framed pair digest `lenFramePrefix |s1| ++ s1 ++ s2`.
-/
@[expose] def pairTagStr (s1 s2 : String) : String :=
  strCat (lenFramePrefix s1.toByteArray.data.toList.length) (strCat s1 s2)

theorem pairTagStr_bytes_eq (s1 s2 : String) :
    (pairTagStr s1 s2).toByteArray.data.toList =
      natUnaryBytes s1.toByteArray.data.toList.length ++
        (58 :: (s1.toByteArray.data.toList ++ s2.toByteArray.data.toList)) := by
  unfold pairTagStr
  rw [strCat_bytes_eq, lenFramePrefix_bytes_eq, strCat_bytes_eq,
      List.append_assoc]
  rfl

theorem pairTagStr_ne_emptyStr (s1 s2 : String) :
    pairTagStr s1 s2 ≠ emptyStr := by
  intro hEq
  have hBytes :=
    congrArg (fun s : String => s.toByteArray.data.toList) hEq
  rw [pairTagStr_bytes_eq] at hBytes
  have hEmp : emptyStr.toByteArray.data.toList = [] := rfl
  rw [hEmp] at hBytes
  cases hN : s1.toByteArray.data.toList.length with
  | zero =>
    rw [hN] at hBytes
    cases hBytes
  | succ _ =>
    rw [hN] at hBytes
    cases hBytes

theorem pairTagStr_inj {a1 b1 a2 b2 : String}
    (h : pairTagStr a1 b1 = pairTagStr a2 b2) : a1 = a2 ∧ b1 = b2 := by
  have hBytes :=
    congrArg (fun s : String => s.toByteArray.data.toList) h
  rw [pairTagStr_bytes_eq, pairTagStr_bytes_eq] at hBytes
  have ⟨hLen, hRest⟩ := natUnaryFrame_inj _ _ _ _ hBytes
  have ⟨hA, hB⟩ := list_append_inj_of_len hLen hRest
  exact ⟨string_eq_of_byteList_eq hA, string_eq_of_byteList_eq hB⟩

/-- Collision-free `List String` digest (`List.foldr`, `0` `._unsafe_rec`). -/
@[expose] def listTagStr (xs : List String) : String :=
  List.foldr pairTagStr emptyStr xs

theorem listTagStr_inj :
    ∀ {xs ys : List String}, listTagStr xs = listTagStr ys → xs = ys
  | [], [], _ => rfl
  | [], b :: ys, h => False.elim (pairTagStr_ne_emptyStr b (listTagStr ys)
      h.symm)
  | a :: xs, [], h => False.elim (pairTagStr_ne_emptyStr a (listTagStr xs) h)
  | a :: xs, b :: ys, h => by
    have ⟨hHd, hTl⟩ := pairTagStr_inj h
    rw [hHd, listTagStr_inj hTl]

/-- Canonical attributed profile identifier
`baseId ++ "+boundary:" ++ adapterId` for boundary-wrapped execution models. -/
@[expose] def boundaryProfileId (baseId adapterId : String) : String :=
  strCat (strCat baseId boundarySep) adapterId

private theorem boundarySep_byteLen :
    boundarySep.toByteArray.data.toList.length = 10 :=
  rfl

private theorem emptyStr_byteLen :
    "".toByteArray.data.toList.length = 0 :=
  rfl

theorem boundaryProfileId_byteLen (baseId adapterId : String) :
    (boundaryProfileId baseId adapterId).toByteArray.data.toList.length =
      baseId.toByteArray.data.toList.length + 10 +
        adapterId.toByteArray.data.toList.length := by
  unfold boundaryProfileId
  rw [strCat_byteLen_eq, strCat_byteLen_eq, boundarySep_byteLen]

/-- `boundaryProfileId baseId adapterId` is unconditionally non-empty (`≠ ""`)
for all `baseId` and `adapterId`. -/
theorem boundaryProfileId_nonEmpty (baseId adapterId : String) :
    boundaryProfileId baseId adapterId ≠ "" := by
  intro hEq
  have hLen :=
    congrArg (fun s : String => s.toByteArray.data.toList.length) hEq
  rw [boundaryProfileId_byteLen, emptyStr_byteLen] at hLen
  have hPos :
      0 < baseId.toByteArray.data.toList.length + 10 +
            adapterId.toByteArray.data.toList.length :=
    Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 9)
        (Nat.le_add_left 10 baseId.toByteArray.data.toList.length))
      (Nat.le_add_right _ adapterId.toByteArray.data.toList.length)
  rw [hLen] at hPos
  exact Nat.lt_irrefl 0 hPos

/-- `boundaryProfileId baseId adapterId` never collides with the guest model's
`baseId`, even when `adapterId = ""` or `adapterId = baseId`. -/
theorem boundaryProfileId_ne_base (baseId adapterId : String) :
    boundaryProfileId baseId adapterId ≠ baseId := by
  intro hEq
  have hLen :=
    congrArg (fun s : String => s.toByteArray.data.toList.length) hEq
  rw [boundaryProfileId_byteLen] at hLen
  have hLt :
      baseId.toByteArray.data.toList.length <
        baseId.toByteArray.data.toList.length + 10 +
          adapterId.toByteArray.data.toList.length :=
    Nat.lt_of_lt_of_le
      (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 9))
      (Nat.le_add_right _ adapterId.toByteArray.data.toList.length)
  rw [hLen] at hLt
  exact Nat.lt_irrefl _ hLt

/-- `boundaryProfileId baseId adapterId` never collides with `adapterId`. -/
theorem boundaryProfileId_ne_adapter (baseId adapterId : String) :
    boundaryProfileId baseId adapterId ≠ adapterId := by
  intro hEq
  have hLen :=
    congrArg (fun s : String => s.toByteArray.data.toList.length) hEq
  rw [boundaryProfileId_byteLen] at hLen
  have hPosLeft : 0 < baseId.toByteArray.data.toList.length + 10 :=
    Nat.lt_of_lt_of_le (Nat.zero_lt_succ 9)
      (Nat.le_add_left 10 baseId.toByteArray.data.toList.length)
  have hLt :
      adapterId.toByteArray.data.toList.length <
        (baseId.toByteArray.data.toList.length + 10) +
          adapterId.toByteArray.data.toList.length := by
    rw [Nat.add_comm (baseId.toByteArray.data.toList.length + 10)]
    exact Nat.lt_add_of_pos_right hPosLeft
  rw [hLen] at hLt
  exact Nat.lt_irrefl _ hLt

/-- Combine two oracle identifiers, keeping `oid1` when equal and joining with
`"+"` otherwise. -/
@[expose] def oracleCompositeId (oid1 oid2 : String) : String :=
  match oid1 == oid2 with
  | true  => oid1
  | false => strCat (strCat oid1 plusSep) oid2

private theorem plusSep_byteLen :
    plusSep.toByteArray.data.toList.length = 1 :=
  rfl

theorem oracleCompositeId_nonEmpty {oid1 : String} (oid2 : String)
    (h1 : oid1 ≠ "") : oracleCompositeId oid1 oid2 ≠ "" := by
  unfold oracleCompositeId
  cases oid1 == oid2 with
  | true => exact h1
  | false =>
    intro hEq
    have hLen :=
      congrArg (fun s : String => s.toByteArray.data.toList.length) hEq
    rw [strCat_byteLen_eq, strCat_byteLen_eq, plusSep_byteLen,
        emptyStr_byteLen] at hLen
    have hPos :
        0 < oid1.toByteArray.data.toList.length + 1 +
              oid2.toByteArray.data.toList.length :=
      Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0)
          (Nat.le_add_left 1 oid1.toByteArray.data.toList.length))
        (Nat.le_add_right _ oid2.toByteArray.data.toList.length)
    rw [hLen] at hPos
    exact Nat.lt_irrefl 0 hPos

/-! ## 1. `ModelTotal` and `AdmittedTotalBody` (Anti-Vacuity Body Admission) -/

/-- Outcome-completeness obligation for an `ExecutionModel`: every statically
admitted, non-external body invoked on a valid, well-formed entry query must
either produce a `TerminalOutcome` or diverge. -/
@[expose] def ModelTotal {Prog Body Sig Query Ret Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem) : Prop :=
  ∀ (prog : Prog) (defId : Nat) (body : Body) (q : Query),
    M.programAdmitted prog = true →
    M.bodyAt prog defId = some body →
    M.bodyAdmitted prog body = true →
    M.bodyIsExternal body = false →
    M.entryDom body q →
    M.wellFormed (M.execForBody prog defId) q →
    (∃ out, M.produces (M.execForBody prog defId) q out) ∨
      M.diverges (M.execForBody prog defId) q

/-- Non-vacuous local body certificate bundling static program admission, local
`bodyAt` presence, per-body static admission, non-external body status, and
`ModelTotal M`. Requiring `AdmittedTotalBody` prevents standalone `ModelTotal`
hypotheses from holding vacuously on unadmitted programs, unadmitted bodies,
missing `defId` indices, or external callee stubs. -/
structure AdmittedTotalBody {Prog Body Sig Query Ret Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (prog : Prog) (defId : Nat) (body : Body) : Prop where
  program_admitted : M.programAdmitted prog = true
  body_at          : M.bodyAt prog defId = some body
  body_admitted    : M.bodyAdmitted prog body = true
  not_external     : M.bodyIsExternal body = false
  model_total      : ModelTotal M

/-- Every well-formed valid entry on an `AdmittedTotalBody` genuinely produces a
terminal outcome or diverges, with zero residual admission hypotheses. -/
theorem AdmittedTotalBody.executes_or_diverges
    {Prog Body Sig Query Ret Mem : Type}
    {M : ExecutionModel Prog Body Sig Query Ret Mem}
    {prog : Prog} {defId : Nat} {body : Body} {q : Query}
    (hAdm : AdmittedTotalBody M prog defId body)
    (hDom : M.entryDom body q)
    (hWf : M.wellFormed (M.execForBody prog defId) q) :
    (∃ out, M.produces (M.execForBody prog defId) q out) ∨
      M.diverges (M.execForBody prog defId) q :=
  hAdm.model_total prog defId body q hAdm.program_admitted hAdm.body_at
    hAdm.body_admitted hAdm.not_external hDom hWf

/-- Construct `AdmittedTotalBody` from `ModelTotal M`, `EnvelopeCommonValid`,
local body lookup, and `M.bodyIsExternal body = false`. -/
theorem admittedTotalBody_of_envelopeCommonValid
    {Prog Body Sig Query Ret Mem : Type}
    {M : ExecutionModel Prog Body Sig Query Ret Mem}
    {prog : Prog} {claimShapes : List ClaimShape} {gaps : List DisclosedGap}
    {defId : Nat} {body : Body}
    (hTot : ModelTotal M)
    (hCommon : EnvelopeCommonValid M prog claimShapes gaps)
    (hAt : M.bodyAt prog defId = some body)
    (hNotExt : M.bodyIsExternal body = false) :
    AdmittedTotalBody M prog defId body where
  program_admitted := hCommon.2.1
  body_at          := hAt
  body_admitted    := hCommon.2.2.1 defId body hAt
  not_external     := hNotExt
  model_total      := hTot

/-- Every `VerifiedEntry` inside a `ModelTotal` structured `EnvelopeTheorem` is
backed by an `AdmittedTotalBody` witness. -/
theorem admittedTotalBody_of_envelopeTheorem_entry
    {Prog Body Sig Query Ret Mem : Type}
    {M : ExecutionModel Prog Body Sig Query Ret Mem}
    {prog : Prog}
    {entries : List (VerifiedEntry Sig Query Ret Mem)}
    {stubs : List (AssumedStub Sig Query Ret Mem)}
    {refs : List (RefutationEntry Sig Query)}
    {shapes : List ClaimShape} {gaps : List DisclosedGap}
    {e : VerifiedEntry Sig Query Ret Mem}
    (hTot : ModelTotal M)
    (hEnv : EnvelopeTheorem (mkEnvelope M prog entries stubs refs shapes gaps))
    (hMem : e ∈ entries) :
    ∃ (defId : Nat) (body : Body),
      AdmittedTotalBody M prog defId body ∧
      BodySatisfiesEntry M prog defId gaps body e := by
  have ⟨defId, body, hAt, hSat⟩ := hEnv.2.2.2.1 e hMem
  exact ⟨defId, body,
    admittedTotalBody_of_envelopeCommonValid hTot hEnv.1 hAt hSat.1, hSat⟩

/-- Every `BodySatisfiesEntry` over an `AdmittedTotalBody` constructively
realizes its own `FnContract` (`StubRealizable`). -/
theorem admittedTotalBody_realizes_entry
    {Prog Body Sig Query Ret Mem : Type}
    {M : ExecutionModel Prog Body Sig Query Ret Mem}
    {prog : Prog} {defId : Nat} {gaps : List DisclosedGap}
    {body : Body} {e : VerifiedEntry Sig Query Ret Mem}
    (hAdm : AdmittedTotalBody M prog defId body)
    (hSat : BodySatisfiesEntry M prog defId gaps body e) :
    StubRealizable M body e.contract := by
  intro q hDom hBeh
  cases hTerm : e.contract.effects.terminates with
  | false => exact Or.inl rfl
  | true =>
    have hWf := hSat.2.2.2.2.1 q hDom hBeh.1
    have hPost := hSat.2.2.2.2.2.1 q hDom hBeh
    cases hAdm.executes_or_diverges hDom hWf with
    | inr hDiv => exact False.elim (hPost.1 hTerm hDiv)
    | inl hProd =>
      cases hProd with
      | intro out hOut =>
        cases out with
        | returned r m =>
          exact Or.inr (Or.inl ⟨r, m, hPost.2.1 r m hOut⟩)
        | unwound m =>
          have ⟨hMem, hUnw, hPU⟩ := hPost.2.2.1 m hOut
          exact Or.inr (Or.inr (Or.inl ⟨hUnw, m, hMem, hPU⟩))
        | aborted m =>
          have ⟨hMem, hAbt, hPA⟩ := hPost.2.2.2 m hOut
          exact Or.inr (Or.inr (Or.inr ⟨hAbt, m, hMem, hPA⟩))

/-- Impossible total contract (`terminates = true`, `noUnwind = true`,
`noAbort = true`, and `False` postconditions on all arms) used as the canonical
vacuity detector. -/
@[expose] def impossibleTotalContract (Query Ret Mem : Type) :
    FnContract Query Ret Mem where
  safetyPre   := fun _ => True
  behaviorPre := fun _ => True
  postReturn  := fun _ _ _ => False
  postUnwind  := fun _ _ => False
  postAbort   := fun _ _ => False
  effects     := { terminates := true, noUnwind := true, noAbort := true }

/-- Anti-vacuity theorem: no `AdmittedTotalBody` with an inhabited `entryDom`
can satisfy `impossibleTotalContract`. -/
theorem admittedTotalBody_blocks_impossible_entry
    {Prog Body Sig Query Ret Mem : Type}
    {M : ExecutionModel Prog Body Sig Query Ret Mem}
    {prog : Prog} {defId : Nat} {gaps : List DisclosedGap}
    {body : Body} {q0 : Query}
    {e : VerifiedEntry Sig Query Ret Mem}
    (hAdm : AdmittedTotalBody M prog defId body)
    (hDom : M.entryDom body q0)
    (hImp : e.contract = impossibleTotalContract Query Ret Mem) :
    ¬ BodySatisfiesEntry M prog defId gaps body e := by
  intro hSat
  have hReal := admittedTotalBody_realizes_entry hAdm hSat
  have hBeh0 : e.contract.effectiveBehaviorPre (M.bodyIsUnsafe body) q0 := by
    rw [hImp]
    exact ⟨fun _ => True.intro, True.intro⟩
  have hStep := hReal q0 hDom hBeh0
  rw [hImp] at hStep
  cases hStep with
  | inl hT => cases hT
  | inr h1 =>
    cases h1 with
    | inl hRet =>
      cases hRet with
      | intro _ hM =>
        cases hM with
        | intro _ hBoth => exact hBoth.2
    | inr h2 =>
      cases h2 with
      | inl hUnw => cases hUnw.1
      | inr hAbt => cases hAbt.1

/-- Non-admitted programs (`programAdmitted = false`) never satisfy
`AdmittedTotalBody`, even when `ModelTotal M` holds vacuously. -/
theorem not_admittedTotalBody_of_program_unadmitted
    {Prog Body Sig Query Ret Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (prog : Prog) (defId : Nat) (body : Body)
    (hUnadm : M.programAdmitted prog = false) :
    ¬ AdmittedTotalBody M prog defId body := by
  intro hAdm
  have hTrue := hAdm.program_admitted
  rw [hUnadm] at hTrue
  exact Bool.noConfusion hTrue

/-- Absent body slots (`bodyAt = none`) never satisfy `AdmittedTotalBody`. -/
theorem not_admittedTotalBody_of_missing_body
    {Prog Body Sig Query Ret Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (prog : Prog) (defId : Nat) (body : Body)
    (hMissing : M.bodyAt prog defId = none) :
    ¬ AdmittedTotalBody M prog defId body := by
  intro hAdm
  have hSome := hAdm.body_at
  rw [hMissing] at hSome
  cases hSome

/-- Non-admitted bodies (`bodyAdmitted = false`) never satisfy
`AdmittedTotalBody`, even when `programAdmitted = true` and `ModelTotal M` holds
vacuously. -/
theorem not_admittedTotalBody_of_body_unadmitted
    {Prog Body Sig Query Ret Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (prog : Prog) (defId : Nat) (body : Body)
    (hUnadm : M.bodyAdmitted prog body = false) :
    ¬ AdmittedTotalBody M prog defId body := by
  intro hAdm
  have hTrue := hAdm.body_admitted
  rw [hUnadm] at hTrue
  exact Bool.noConfusion hTrue

/-- External callee bodies (`bodyIsExternal = true`) never satisfy
`AdmittedTotalBody`. -/
theorem not_admittedTotalBody_of_external
    {Prog Body Sig Query Ret Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (prog : Prog) (defId : Nat) (body : Body)
    (hExt : M.bodyIsExternal body = true) :
    ¬ AdmittedTotalBody M prog defId body := by
  intro hAdm
  have hFalse := hAdm.not_external
  rw [hExt] at hFalse
  exact Bool.noConfusion hFalse

/-- Any body backing an `AssumedStub` (`BodySatisfiesStub`) is external and
therefore rejected by `AdmittedTotalBody`. -/
theorem not_admittedTotalBody_of_stub
    {Prog Body Sig Query Ret Mem : Type}
    {M : ExecutionModel Prog Body Sig Query Ret Mem}
    {prog : Prog} {defId : Nat} {gaps : List DisclosedGap}
    {body : Body} {s : AssumedStub Sig Query Ret Mem}
    (hStub : BodySatisfiesStub M gaps body s) :
    ¬ AdmittedTotalBody M prog defId body :=
  not_admittedTotalBody_of_external M prog defId body hStub.1

/-! ## 2. `oracleGradeMeet`, Gap Monotonicity, & `withAttributedBoundary` -/

/-- Correspondence assurance rank (`0` = `unbridged`, `1` = `forwardSim`,
`2` = `biFaultEquiv`). -/
@[expose] def oracleAssuranceRank : OracleGrade → Nat
  | .unbridged _    => 0
  | .forwardSim _   => 1
  | .biFaultEquiv _ => 2

/-- Monotone greatest-lower-bound meet on `OracleGrade` parameterized by the
composite profile identifier `composedProfileId` used whenever either operand is
`.unbridged`, and preserving both oracle identifiers via `oracleCompositeId`
whenever both operands are bridged (exhaustive 9-arm match, `0`
`_sparseCasesOn`). -/
@[expose] def oracleGradeMeet (composedProfileId : String)
    (g1 g2 : OracleGrade) : OracleGrade :=
  match g1, g2 with
  | .biFaultEquiv oid1, .biFaultEquiv oid2 =>
    .biFaultEquiv (oracleCompositeId oid1 oid2)
  | .biFaultEquiv oid1, .forwardSim oid2 =>
    .forwardSim (oracleCompositeId oid1 oid2)
  | .forwardSim oid1, .biFaultEquiv oid2 =>
    .forwardSim (oracleCompositeId oid1 oid2)
  | .forwardSim oid1, .forwardSim oid2 =>
    .forwardSim (oracleCompositeId oid1 oid2)
  | .unbridged _, .unbridged _ => .unbridged composedProfileId
  | .unbridged _, .forwardSim _ => .unbridged composedProfileId
  | .unbridged _, .biFaultEquiv _ => .unbridged composedProfileId
  | .forwardSim _, .unbridged _ => .unbridged composedProfileId
  | .biFaultEquiv _, .unbridged _ => .unbridged composedProfileId

/-- Total natural-number minimum without `Decidable` synthesis. -/
@[expose] def natMin (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true  => a
  | false => b

/-- `oracleGradeMeet` computes the exact assurance-rank minimum across all 9
grade combinations. -/
theorem oracleGradeMeet_rank_eq_min (composedProfileId : String)
    (g1 g2 : OracleGrade) :
    oracleAssuranceRank (oracleGradeMeet composedProfileId g1 g2) =
      natMin (oracleAssuranceRank g1) (oracleAssuranceRank g2) := by
  cases g1 <;> cases g2 <;> rfl

/-- `oracleGradeMeet` never inflates assurance rank above either operand. -/
theorem oracleGradeMeet_rank_le (composedProfileId : String)
    (g1 g2 : OracleGrade) :
    oracleAssuranceRank (oracleGradeMeet composedProfileId g1 g2) ≤
      oracleAssuranceRank g1 ∧
    oracleAssuranceRank (oracleGradeMeet composedProfileId g1 g2) ≤
      oracleAssuranceRank g2 := by
  cases g1 with
  | unbridged _ =>
    cases g2 <;> exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | forwardSim _ =>
    cases g2 with
    | unbridged _    => exact ⟨Nat.zero_le 1, Nat.le_refl 0⟩
    | forwardSim _   => exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩
    | biFaultEquiv _ => exact ⟨Nat.le_refl 1, Nat.le_succ 1⟩
  | biFaultEquiv _ =>
    cases g2 with
    | unbridged _    => exact ⟨Nat.zero_le 2, Nat.le_refl 0⟩
    | forwardSim _   => exact ⟨Nat.le_succ 1, Nat.le_refl 1⟩
    | biFaultEquiv _ => exact ⟨Nat.le_refl 2, Nat.le_refl 2⟩

/-- Any `.unbridged` left operand forces `oracleGradeMeet` to
`.unbridged composedProfileId`. -/
theorem oracleGradeMeet_unbridged_left (composedProfileId pid : String)
    (g2 : OracleGrade) :
    oracleGradeMeet composedProfileId (.unbridged pid) g2 =
      .unbridged composedProfileId := by
  cases g2 <;> rfl

/-- Any `.unbridged` right operand forces `oracleGradeMeet` to
`.unbridged composedProfileId`. -/
theorem oracleGradeMeet_unbridged_right (composedProfileId pid : String)
    (g1 : OracleGrade) :
    oracleGradeMeet composedProfileId g1 (.unbridged pid) =
      .unbridged composedProfileId := by
  cases g1 <;> rfl

/-- Return `true` iff `g` carries a Pass-2 correspondence bridge (`forwardSim`
or `biFaultEquiv`). -/
@[expose] def oracleGradeIsBridged : OracleGrade → Bool
  | .unbridged _    => false
  | .forwardSim _   => true
  | .biFaultEquiv _ => true

/-- Exact claim-shape intersection law on bridged grades: whenever both `g1` and
`g2` are bridged, `oracleGradeMeet` licenses `cs` iff both `g1` and `g2` license
`cs`. -/
theorem oracleGradeMeet_bridged_licenses_eq (composedProfileId : String)
    (g1 g2 : OracleGrade) (cs : ClaimShape)
    (hB1 : oracleGradeIsBridged g1 = true)
    (hB2 : oracleGradeIsBridged g2 = true) :
    (oracleGradeMeet composedProfileId g1 g2).licenses cs =
      (g1.licenses cs && g2.licenses cs) := by
  cases g1 with
  | unbridged _ => cases hB1
  | forwardSim _ =>
    cases g2 with
    | unbridged _    => cases hB2
    | forwardSim _   => cases cs <;> rfl
    | biFaultEquiv _ => cases cs <;> rfl
  | biFaultEquiv _ =>
    cases g2 with
    | unbridged _    => cases hB2
    | forwardSim _   => cases cs <;> rfl
    | biFaultEquiv _ => cases cs <;> rfl

/-- Across all grades (bridged or unbridged), every non-`.termination` claim
shape licensed by `oracleGradeMeet` must be licensed by both `g1` and `g2` (and
when `cs = .termination` on an unbridged meet, `EnvelopeGradeDisclosed` forces
`.unbridgedSemantics composedProfileId` into the gap ledger). -/
theorem oracleGradeMeet_nonTermination_licenses_both
    (composedProfileId : String) (g1 g2 : OracleGrade) (cs : ClaimShape)
    (hNeTerm : cs ≠ .termination)
    (hLic : (oracleGradeMeet composedProfileId g1 g2).licenses cs = true) :
    g1.licenses cs = true ∧ g2.licenses cs = true := by
  cases g1 <;> cases g2 <;> cases cs <;>
    first
    | exact ⟨rfl, rfl⟩
    | exact False.elim (hNeTerm rfl)
    | cases hLic

/-- Extract the semantic disclosure required directly by an `OracleGrade`:
`.unbridged pid` requires `[.unbridgedSemantics pid]`, while Pass-2-bridged
grades require `[]`. -/
@[expose] def oracleGradeGaps : OracleGrade → List DisclosedGap
  | .unbridged pid  => [.unbridgedSemantics pid]
  | .forwardSim _   => []
  | .biFaultEquiv _ => []

/-- Intrinsic model-level gap disclosures of `M`, combining `M`'s grade-derived
`.unbridgedSemantics` disclosure (which `EnvelopeCommonValid` enforces via
`EnvelopeGradeDisclosed` rather than `M.modelGaps`) with `M.modelGaps`. -/
@[expose] def intrinsicModelGaps {Prog Body Sig Query Ret Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem) : List DisclosedGap :=
  oracleGradeGaps M.oracleGrade ++ M.modelGaps

/-- Every `EnvelopeCommonValid` witness for `M` already contains every gap in
`intrinsicModelGaps M`. -/
theorem intrinsicModelGaps_sub_of_commonValid
    {Prog Body Sig Query Ret Mem : Type}
    {M : ExecutionModel Prog Body Sig Query Ret Mem}
    {prog : Prog} {shapes : List ClaimShape} {gaps : List DisclosedGap}
    (hCommon : EnvelopeCommonValid M prog shapes gaps) :
    ∀ g, g ∈ intrinsicModelGaps M → g ∈ gaps := by
  intro g hMem
  cases mem_of_mem_append hMem with
  | inr hMod => exact hCommon.2.2.2.2.2.2.2 g hMod
  | inl hGr =>
    have hDisc := hCommon.2.2.2.2.2.1
    cases hG : M.oracleGrade with
    | forwardSim _ =>
      rw [hG] at hGr
      cases hGr
    | biFaultEquiv _ =>
      rw [hG] at hGr
      cases hGr
    | unbridged pid =>
      rw [hG] at hGr hDisc
      cases hGr with
      | head _ => exact hDisc.2
      | tail _ hNil => cases hNil

/-- Monotone gap-list append conservation: appending adapter or callee gaps
never erases any pre-existing `DisclosedGap` entry from either operand. -/
theorem gap_append_monotone (leftGaps rightGaps : List DisclosedGap) :
    (∀ g, g ∈ leftGaps → g ∈ leftGaps ++ rightGaps) ∧
    (∀ g, g ∈ rightGaps → g ∈ leftGaps ++ rightGaps) :=
  ⟨fun _ h => mem_append_left h, fun _ h => mem_append_right leftGaps h⟩

/-- Memory-preserving boundary action for guest unwind or abort transitions. -/
inductive BoundaryAction (Ret' : Type) where
  | passReturn (val : Ret')
  | passUnwind
  | passAbort

/-- Apply `BoundaryAction` at terminal memory state `m`. -/
@[expose] def BoundaryAction.apply {Ret' Mem : Type}
    (act : BoundaryAction Ret') (m : Mem) : TerminalOutcome Ret' Mem :=
  match act with
  | .passReturn v => .returned v m
  | .passUnwind   => .unwound m
  | .passAbort    => .aborted m

@[expose] def BoundaryAction.isUnwind {Ret' : Type} : BoundaryAction Ret' → Bool
  | .passReturn _ => false
  | .passUnwind   => true
  | .passAbort    => false

@[expose] def BoundaryAction.isAbort {Ret' : Type} : BoundaryAction Ret' → Bool
  | .passReturn _ => false
  | .passUnwind   => false
  | .passAbort    => true

/-- Attributed outcome-remapping policy across a cross-language FFI or runtime
trampoline boundary. -/
structure BoundaryTransform (Ret Ret' : Type) where
  adapterId : String
  onReturn  : Ret → Ret'
  onUnwind  : BoundaryAction Ret'
  onAbort   : BoundaryAction Ret'

/-- Remap a guest `TerminalOutcome Ret Mem` across `tr`, preserving `Mem`. -/
@[expose] def BoundaryTransform.remap {Ret Ret' Mem : Type}
    (tr : BoundaryTransform Ret Ret') :
    TerminalOutcome Ret Mem → TerminalOutcome Ret' Mem
  | .returned r m => .returned (tr.onReturn r) m
  | .unwound m    => tr.onUnwind.apply m
  | .aborted m    => tr.onAbort.apply m

/-- Compute the host-visible `EffectMask` guaranteed by `tr` over `eff`.
Because `.aborted` models a pre-handler abort whose unverified panic hook or
abort runtime may diverge outside `M.diverges` (so literal termination under
`--panic abort` requires both `terminates = true` and `noAbort = true`),
transforms that remap `.aborted` (`tr.onAbort.isAbort = false`) preserve
`terminates = true` only when the guest already guarantees `eff.noAbort = true`.
-/
@[expose] def BoundaryTransform.liftEffects {Ret Ret' : Type}
    (tr : BoundaryTransform Ret Ret') (eff : EffectMask) : EffectMask where
  terminates := eff.terminates && (eff.noAbort || tr.onAbort.isAbort)
  noUnwind :=
    (eff.noUnwind || !tr.onUnwind.isUnwind) &&
    (eff.noAbort || !tr.onAbort.isUnwind)
  noAbort :=
    (eff.noAbort || !tr.onAbort.isAbort) &&
    (eff.noUnwind || !tr.onUnwind.isAbort)

/-- Sandbox trap-catching transform: `.aborted m ↦ .returned none m`. -/
@[expose] def trapToOptionTransform (Ret : Type) (adapterId : String) :
    BoundaryTransform Ret (Option Ret) where
  adapterId := adapterId
  onReturn  := some
  onUnwind  := .passUnwind
  onAbort   := .passReturn none

/-- Unwind-catching landing-pad transform: `.unwound m ↦ .returned none m`. -/
@[expose] def unwindToResultTransform (Ret : Type) (adapterId : String) :
    BoundaryTransform Ret (Option Ret) where
  adapterId := adapterId
  onReturn  := some
  onUnwind  := .passReturn none
  onAbort   := .passAbort

/-- Unwind-to-abort transform (`noexcept` / `cgo` export):
`.unwound m ↦ .aborted m`. -/
@[expose] def unwindToAbortTransform (Ret : Type) (adapterId : String) :
    BoundaryTransform Ret Ret where
  adapterId := adapterId
  onReturn  := fun r => r
  onUnwind  := .passAbort
  onAbort   := .passAbort

/-- Reference-side boundary semantics oracle against which any bridged
`BoundaryBridgeKind` (`.forwardSim` or `.biFaultEquiv`) must be certified, with
zero field defaults. Soundness requires `isPinnedRef` in
`withAttributedBoundary` to be pinned inside a trusted specification or Pass-2
correspondence root rather than instantiated with self-referential `tr.remap`
relations (use `noPinnedBoundaryRef` outside such a root). -/
structure BoundaryRefOracle (Prog Query Ret' Mem : Type) where
  oracleId : String
  produces : Prog → Query → TerminalOutcome Ret' Mem → Prop
  diverges : Prog → Query → Prop
  faultsUB : Prog → Query → Prop

/-- Closed default reference-oracle pinning predicate (`fun _ => False`)
reflecting that Ring 0 (`Trusted.*`) currently pins zero `BoundaryRefOracle`
instances. Outside a root theorem that explicitly pins `isPinnedRef`, bridged
boundary modes (`.forwardSim` and `.biFaultEquiv`) are uninhabited. -/
@[expose] def noPinnedBoundaryRef {Prog Query Ret' Mem : Type} :
    BoundaryRefOracle Prog Query Ret' Mem → Prop :=
  fun _ => False

/-- Reference-side forward-simulation obligation licensing a boundary transform
`tr` against `ref : BoundaryRefOracle Prog Query Ret' Mem`: positively requires
`model_total : ModelTotal M` and an inhabited well-formed `AdmittedTotalBody`
witness `admitted_inhabited` (preventing stuck, unadmitted, external-only, or
empty-domain guest models from satisfying bridge obligations vacuously), and on
every `AdmittedTotalBody` of `M`, requires that model well-formedness rules out
`ref.faultsUB`, every well-formed admitted query either produces a reference
terminal outcome or diverges (`ref_complete`, rejecting empty
`produces := False, diverges := False` oracles across all guest models), and
every reference terminal outcome lies in the `tr.remap` image of `M.produces`.
-/
structure BoundaryForwardSimBridge
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (tr : BoundaryTransform Ret Ret')
    (ref : BoundaryRefOracle Prog Query Ret' Mem) : Prop where
  model_total :
    ModelTotal M
  admitted_inhabited :
    ∃ prog defId body q,
      AdmittedTotalBody M prog defId body ∧
      M.entryDom body q ∧
      M.wellFormed (M.execForBody prog defId) q
  fault_reflect :
    ∀ prog defId body q,
      AdmittedTotalBody M prog defId body →
      M.entryDom body q →
      M.wellFormed (M.execForBody prog defId) q →
      ¬ ref.faultsUB (M.execForBody prog defId) q
  ref_complete :
    ∀ prog defId body q,
      AdmittedTotalBody M prog defId body →
      M.entryDom body q →
      M.wellFormed (M.execForBody prog defId) q →
      (∃ out', ref.produces (M.execForBody prog defId) q out') ∨
        ref.diverges (M.execForBody prog defId) q
  outcome_contain :
    ∀ prog defId body q out',
      AdmittedTotalBody M prog defId body →
      M.entryDom body q →
      M.wellFormed (M.execForBody prog defId) q →
      ref.produces (M.execForBody prog defId) q out' →
      ∃ out, M.produces (M.execForBody prog defId) q out ∧ tr.remap out = out'

/-- Reference-side bidirectional fault, outcome, and divergence equivalence
obligation licensing a boundary transform `tr` against
`ref : BoundaryRefOracle Prog Query Ret' Mem`. -/
structure BoundaryBiEquivBridge
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (tr : BoundaryTransform Ret Ret')
    (ref : BoundaryRefOracle Prog Query Ret' Mem) : Prop where
  forward_bridge :
    BoundaryForwardSimBridge M tr ref
  fault_iff :
    ∀ prog defId body q,
      AdmittedTotalBody M prog defId body →
      M.entryDom body q →
      (M.faultsUB (M.execForBody prog defId) q ↔
        ref.faultsUB (M.execForBody prog defId) q)
  outcome_complete :
    ∀ prog defId body out q,
      AdmittedTotalBody M prog defId body →
      M.entryDom body q →
      M.wellFormed (M.execForBody prog defId) q →
      M.produces (M.execForBody prog defId) q out →
      ref.produces (M.execForBody prog defId) q (tr.remap out)
  diverges_iff :
    ∀ prog defId body q,
      AdmittedTotalBody M prog defId body →
      M.entryDom body q →
      M.wellFormed (M.execForBody prog defId) q →
      (M.diverges (M.execForBody prog defId) q ↔
        ref.diverges (M.execForBody prog defId) q)

/-- Construct `BoundaryBiEquivBridge` directly from an inhabited well-formed
`AdmittedTotalBody` witness plus fault, outcome, and divergence equivalence,
deriving `model_total` and `ref_complete` constructively from
`AdmittedTotalBody.executes_or_diverges`. -/
theorem BoundaryBiEquivBridge.ofEquiv
    {Prog Body Sig Query Ret Ret' Mem : Type}
    {M : ExecutionModel Prog Body Sig Query Ret Mem}
    {tr : BoundaryTransform Ret Ret'}
    {ref : BoundaryRefOracle Prog Query Ret' Mem}
    (hInhab :
      ∃ prog defId body q,
        AdmittedTotalBody M prog defId body ∧
        M.entryDom body q ∧
        M.wellFormed (M.execForBody prog defId) q)
    (hFaultReflect :
      ∀ prog defId body q,
        AdmittedTotalBody M prog defId body →
        M.entryDom body q →
        M.wellFormed (M.execForBody prog defId) q →
        ¬ ref.faultsUB (M.execForBody prog defId) q)
    (hContain :
      ∀ prog defId body q out',
        AdmittedTotalBody M prog defId body →
        M.entryDom body q →
        M.wellFormed (M.execForBody prog defId) q →
        ref.produces (M.execForBody prog defId) q out' →
        ∃ out, M.produces (M.execForBody prog defId) q out ∧
          tr.remap out = out')
    (hFaultIff :
      ∀ prog defId body q,
        AdmittedTotalBody M prog defId body →
        M.entryDom body q →
        (M.faultsUB (M.execForBody prog defId) q ↔
          ref.faultsUB (M.execForBody prog defId) q))
    (hOutComplete :
      ∀ prog defId body out q,
        AdmittedTotalBody M prog defId body →
        M.entryDom body q →
        M.wellFormed (M.execForBody prog defId) q →
        M.produces (M.execForBody prog defId) q out →
        ref.produces (M.execForBody prog defId) q (tr.remap out))
    (hDivIff :
      ∀ prog defId body q,
        AdmittedTotalBody M prog defId body →
        M.entryDom body q →
        M.wellFormed (M.execForBody prog defId) q →
        (M.diverges (M.execForBody prog defId) q ↔
          ref.diverges (M.execForBody prog defId) q)) :
    BoundaryBiEquivBridge M tr ref where
  forward_bridge :=
    { model_total :=
        match hInhab with
        | ⟨_, _, _, _, hAdm0, _, _⟩ => hAdm0.model_total
      admitted_inhabited := hInhab
      fault_reflect := hFaultReflect
      ref_complete := fun prog defId body q hAdm hDom hWf =>
        match hAdm.executes_or_diverges hDom hWf with
        | .inl ⟨out, hProd⟩ =>
          Or.inl ⟨tr.remap out, hOutComplete prog defId body out q hAdm hDom hWf
            hProd⟩
        | .inr hDiv =>
          Or.inr ((hDivIff prog defId body q hAdm hDom hWf).1 hDiv)
      outcome_contain := hContain }
  fault_iff := hFaultIff
  outcome_complete := hOutComplete
  diverges_iff := hDivIff

/-- Reference-oracle certification mode for a `BoundaryTransform`, carrying the
explicit `BoundaryRefOracle` inside `.forwardSim` and `.biFaultEquiv` so
reference semantics are never implicit or defaulted. Kept as a literal-free
`Type 0` inductive so external NDJSON v3.1.0 proof kernels check inductive
declarations without `strVal` kernel expansion. -/
inductive BoundaryBridgeKind (Prog Query Ret' Mem : Type) where
  | unbridged
  | forwardSim   (ref : BoundaryRefOracle Prog Query Ret' Mem)
  | biFaultEquiv (ref : BoundaryRefOracle Prog Query Ret' Mem)

/-- Adapter-side `OracleGrade` corresponding to `BoundaryBridgeKind`. -/
@[expose] def BoundaryBridgeKind.adapterGrade
    {Prog Query Ret' Mem : Type} (adapterId : String) :
    BoundaryBridgeKind Prog Query Ret' Mem → OracleGrade
  | .unbridged        => .unbridged adapterId
  | .forwardSim ref   => .forwardSim ref.oracleId
  | .biFaultEquiv ref => .biFaultEquiv ref.oracleId

/-- Adapter-specific gap disclosures emitted when `BoundaryBridgeKind` is
`.unbridged`. -/
@[expose] def BoundaryBridgeKind.adapterGaps
    {Prog Query Ret' Mem : Type} (adapterId : String) :
    BoundaryBridgeKind Prog Query Ret' Mem → List DisclosedGap
  | .unbridged =>
    [.unbridgedSemantics adapterId, .unverifiedDownstream adapterId]
  | .forwardSim _   => []
  | .biFaultEquiv _ => []

/-- Mandatory simulation-proof and reference-pinning obligation gating
`withAttributedBoundary` (zero implicit parameters, zero `False` defaults):
`.unbridged` requires `True`, `.forwardSim ref` requires `isPinnedRef ref`,
`ref.oracleId ≠ ""`, and `BoundaryForwardSimBridge M tr ref`, and
`.biFaultEquiv ref` requires `isPinnedRef ref`, `ref.oracleId ≠ ""`, and
`BoundaryBiEquivBridge M tr ref`. -/
@[expose] def BoundaryBridgeValid
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (isPinnedRef : BoundaryRefOracle Prog Query Ret' Mem → Prop)
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (tr : BoundaryTransform Ret Ret')
    (kind : BoundaryBridgeKind Prog Query Ret' Mem) : Prop :=
  match kind with
  | .unbridged => True
  | .forwardSim ref =>
    isPinnedRef ref ∧ ref.oracleId ≠ "" ∧
      BoundaryForwardSimBridge M tr ref
  | .biFaultEquiv ref =>
    isPinnedRef ref ∧ ref.oracleId ≠ "" ∧
      BoundaryBiEquivBridge M tr ref

/-- Universal empty-oracle rejection across **all** guest models `M` (including
non-total or unadmitted models): `BoundaryForwardSimBridge` is unconditionally
uninhabited against `{ produces := False, diverges := False, faultsUB := _ }`.
-/
theorem boundaryForwardSimBridge_rejects_empty_ref
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (tr : BoundaryTransform Ret Ret')
    (oid : String) (fub : Prog → Query → Prop) :
    ¬ BoundaryForwardSimBridge M tr
        { oracleId := oid
          produces := fun _ _ _ => False
          diverges := fun _ _ => False
          faultsUB := fub } := by
  intro hFwd
  cases hFwd.admitted_inhabited with
  | intro prog h1 =>
    cases h1 with
    | intro defId h2 =>
      cases h2 with
      | intro body h3 =>
        cases h3 with
        | intro q h4 =>
          cases hFwd.ref_complete prog defId body q h4.1 h4.2.1 h4.2.2 with
          | inl hProd =>
            cases hProd with
            | intro _ hFalse => exact hFalse
          | inr hDiv => exact hDiv

/-- Any bridged `BoundaryBridgeValid` witness positively establishes
`ModelTotal M` and an inhabited well-formed `AdmittedTotalBody`, so non-total or
uninhabited-admission guest models are forced to `kind = .unbridged` across all
`isPinnedRef`, `tr`, and `ref`. -/
theorem boundaryBridgeValid_bridged_requires_modelTotal
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (isPinnedRef : BoundaryRefOracle Prog Query Ret' Mem → Prop)
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (tr : BoundaryTransform Ret Ret')
    (kind : BoundaryBridgeKind Prog Query Ret' Mem)
    (hValid : BoundaryBridgeValid isPinnedRef M tr kind)
    (hNeUnb : kind ≠ .unbridged) :
    ModelTotal M ∧
    (∃ prog defId body q,
      AdmittedTotalBody M prog defId body ∧
      M.entryDom body q ∧
      M.wellFormed (M.execForBody prog defId) q) := by
  cases kind with
  | unbridged => exact False.elim (hNeUnb rfl)
  | forwardSim _ =>
    exact ⟨hValid.2.2.model_total, hValid.2.2.admitted_inhabited⟩
  | biFaultEquiv _ =>
    exact ⟨hValid.2.2.forward_bridge.model_total,
      hValid.2.2.forward_bridge.admitted_inhabited⟩

/-- Termination-claim gap disclosures contributed by a `.forwardSim` guest
grade (`M.oracleGrade = .forwardSim oid1`) when wrapped across a boundary whose
composed grade licenses `ClaimShape.termination`. -/
@[expose] def forwardSimGuestTerminationGaps (guestProfileId : String) :
    OracleGrade → List DisclosedGap
  | .unbridged _    => []
  | .forwardSim oid =>
    [.unbridgedSemantics guestProfileId, .configuredReferenceScope oid]
  | .biFaultEquiv _ => []

/-- Termination-claim gap disclosures contributed by a `.forwardSim` boundary
bridge (`kind = .forwardSim ref`), which proves forward outcome containment
without `diverges_iff`. -/
@[expose] def forwardSimKindTerminationGaps
    {Prog Query Ret' Mem : Type} (adapterId : String) :
    BoundaryBridgeKind Prog Query Ret' Mem → List DisclosedGap
  | .unbridged        => []
  | .forwardSim ref   =>
    [.unbridgedSemantics adapterId, .configuredReferenceScope ref.oracleId]
  | .biFaultEquiv _   => []

/-- Claim-shape gap ledger for `withAttributedBoundary`: preserves `baseGaps cs`
on non-termination claim shapes, and on `ClaimShape.termination` prepends
`[.unbridgedSemantics guestProfileId, .configuredReferenceScope oid1]` when
`guestGrade = .forwardSim oid1` and
`[.unbridgedSemantics adapterId, .configuredReferenceScope ref.oracleId]` when
`kind = .forwardSim ref` onto `baseGaps .termination` (exhaustive 5-arm match,
`0` `_sparseCasesOn`). -/
@[expose] def boundaryClaimShapeGaps
    {Prog Query Ret' Mem : Type}
    (guestProfileId : String) (guestGrade : OracleGrade)
    (adapterId : String) (kind : BoundaryBridgeKind Prog Query Ret' Mem)
    (baseGaps : ClaimShape → List DisclosedGap)
    (cs : ClaimShape) : List DisclosedGap :=
  match cs with
  | .existsWitness => baseGaps .existsWitness
  | .forallSafety  => baseGaps .forallSafety
  | .generalHyper  => baseGaps .generalHyper
  | .subsetHyper   => baseGaps .subsetHyper
  | .termination   =>
    forwardSimGuestTerminationGaps guestProfileId guestGrade ++
      (forwardSimKindTerminationGaps adapterId kind ++
        baseGaps .termination)

/-- Reference-bound well-formedness predicate for `withAttributedBoundary`:
bridged modes additionally require `¬ ref.faultsUB ep q`. -/
@[expose] def boundaryWellFormed
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (kind : BoundaryBridgeKind Prog Query Ret' Mem)
    (ep : Prog) (q : Query) : Prop :=
  match kind with
  | .unbridged        => M.wellFormed ep q
  | .forwardSim ref   => M.wellFormed ep q ∧ ¬ ref.faultsUB ep q
  | .biFaultEquiv ref => M.wellFormed ep q ∧ ¬ ref.faultsUB ep q

/-- Reference-bound outcome relation for `withAttributedBoundary`: bridged modes
record both `tr.remap`-lifted guest outcomes and `ref.produces ep q out'`
directly in the wrapped model. -/
@[expose] def boundaryProduces
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (tr : BoundaryTransform Ret Ret')
    (kind : BoundaryBridgeKind Prog Query Ret' Mem)
    (ep : Prog) (q : Query) (out' : TerminalOutcome Ret' Mem) : Prop :=
  match kind with
  | .unbridged =>
    ∃ out, M.produces ep q out ∧ tr.remap out = out'
  | .forwardSim ref =>
    (∃ out, M.produces ep q out ∧ tr.remap out = out') ∨
      ref.produces ep q out'
  | .biFaultEquiv ref =>
    (∃ out, M.produces ep q out ∧ tr.remap out = out') ∨
      ref.produces ep q out'

/-- Reference-bound divergence relation for `withAttributedBoundary`: includes
remapped guest aborts whenever `tr.onAbort.isAbort = false`, and on
`.biFaultEquiv ref` also binds `ref.diverges ep q` directly in the wrapped
model. -/
@[expose] def boundaryDiverges
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (tr : BoundaryTransform Ret Ret')
    (kind : BoundaryBridgeKind Prog Query Ret' Mem)
    (ep : Prog) (q : Query) : Prop :=
  let baseDiv :=
    M.diverges ep q ∨
      (tr.onAbort.isAbort = false ∧ ∃ m, M.produces ep q (.aborted m))
  match kind with
  | .unbridged        => baseDiv
  | .forwardSim _     => baseDiv
  | .biFaultEquiv ref => baseDiv ∨ ref.diverges ep q

/-- Reference-bound UB-fault relation for `withAttributedBoundary`: bridged
modes bind `ref.faultsUB ep q` alongside `M.faultsUB ep q`. -/
@[expose] def boundaryFaultsUB
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (kind : BoundaryBridgeKind Prog Query Ret' Mem)
    (ep : Prog) (q : Query) : Prop :=
  match kind with
  | .unbridged        => M.faultsUB ep q
  | .forwardSim ref   => M.faultsUB ep q ∨ ref.faultsUB ep q
  | .biFaultEquiv ref => M.faultsUB ep q ∨ ref.faultsUB ep q

/-- Wrap `M` with attributed outcome-boundary transform `tr`, explicit
reference-pinning predicate `isPinnedRef`, certification mode `kind`, and
mandatory proof witness `hValid : BoundaryBridgeValid isPinnedRef M tr kind`:
1. Assigns distinct composite
   `profileId := boundaryProfileId M.profileId tr.adapterId`
   (`≠ ""`, `≠ M.profileId`, `≠ tr.adapterId`);
2. Computes `oracleGrade := oracleGradeMeet profileId M.oracleGrade ...`
   (requiring an `isPinnedRef`-approved `BoundaryRefOracle` with `ref_complete`
   and simulation certificate `hValid` before retaining any bridged grade, and
   forbidding grade inflation above `M.oracleGrade`);
3. Binds `ref`'s fault, outcome, and divergence relations directly into the
   wrapped `ExecutionModel` via `boundaryWellFormed`, `boundaryProduces`,
   `boundaryDiverges`, and `boundaryFaultsUB`;
4. Prepends `oracleGradeGaps oracleGrade ++ kind.adapterGaps tr.adapterId` onto
   `intrinsicModelGaps M` so neither the boundary's unbridged assumptions nor
   any guest `M.modelGaps` or unbridged-guest `.unbridgedSemantics` disclosure
   can ever be erased; and
5. Gates `ClaimShape.termination` via `boundaryClaimShapeGaps` so `.forwardSim`
   guests or `.forwardSim` boundary bridges disclose their unreflected
   termination assumptions when composed with an `.unbridged` partner. -/
@[expose] def withAttributedBoundary
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (isPinnedRef : BoundaryRefOracle Prog Query Ret' Mem → Prop)
    (tr : BoundaryTransform Ret Ret')
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (kind : BoundaryBridgeKind Prog Query Ret' Mem)
    (_hValid : BoundaryBridgeValid isPinnedRef M tr kind) :
    ExecutionModel Prog Body Sig Query Ret' Mem :=
  let pid := boundaryProfileId M.profileId tr.adapterId
  let adGrade := kind.adapterGrade tr.adapterId
  let outGrade := oracleGradeMeet pid M.oracleGrade adGrade
  { profileId        := pid
    oracleGrade      := outGrade
    programAdmitted  := M.programAdmitted
    bodyAdmitted     := M.bodyAdmitted
    isPartialScope   := M.isPartialScope
    bodyAt           := M.bodyAt
    uniqueIdentities := M.uniqueIdentities
    bodyIdentity     := M.bodyIdentity
    bodyIsUnsafe     := M.bodyIsUnsafe
    bodyIsExternal   := M.bodyIsExternal
    bodyMatchesSig   := M.bodyMatchesSig
    modelGaps        :=
      oracleGradeGaps outGrade ++ kind.adapterGaps tr.adapterId ++
        intrinsicModelGaps M
    requiredGaps     := M.requiredGaps
    claimShapeGaps   :=
      boundaryClaimShapeGaps M.profileId M.oracleGrade tr.adapterId kind
        M.claimShapeGaps
    entryDom         := M.entryDom
    returnValid      := fun body r' m =>
      (∃ r, tr.onReturn r = r' ∧ M.returnValid body r m) ∨
      ((tr.onUnwind = .passReturn r' ∨ tr.onAbort = .passReturn r') ∧
        M.memValid m)
    memValid         := M.memValid
    execForBody      := M.execForBody
    wellFormed       := boundaryWellFormed M kind
    produces         := boundaryProduces M tr kind
    diverges         := boundaryDiverges M tr kind
    faultsUB         := boundaryFaultsUB M kind }

/-- Standard unbridged outcome-boundary wrapper
(`isPinnedRef := noPinnedBoundaryRef`, `kind := .unbridged`). -/
@[expose] def withUnbridgedBoundary
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (tr : BoundaryTransform Ret Ret')
    (M : ExecutionModel Prog Body Sig Query Ret Mem) :
    ExecutionModel Prog Body Sig Query Ret' Mem :=
  withAttributedBoundary noPinnedBoundaryRef tr M .unbridged True.intro

/-- Outside a root-pinned reference predicate (`noPinnedBoundaryRef`), every
valid `BoundaryBridgeKind` is `.unbridged`, so no transform can retain a bridged
`OracleGrade` or omit `.unbridgedSemantics` / `.unverifiedDownstream`. -/
theorem unpinned_boundary_forces_unbridged
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (tr : BoundaryTransform Ret Ret')
    (kind : BoundaryBridgeKind Prog Query Ret' Mem)
    (hValid : BoundaryBridgeValid noPinnedBoundaryRef M tr kind) :
    kind = .unbridged ∧
    (withAttributedBoundary noPinnedBoundaryRef tr M kind hValid).oracleGrade =
      .unbridged (boundaryProfileId M.profileId tr.adapterId) := by
  cases kind with
  | forwardSim _ => exact False.elim hValid.1
  | biFaultEquiv _ => exact False.elim hValid.1
  | unbridged =>
    exact ⟨rfl,
      oracleGradeMeet_unbridged_right
        (boundaryProfileId M.profileId tr.adapterId) tr.adapterId M.oracleGrade⟩

/-- `withAttributedBoundary` produces a non-empty `profileId` strictly distinct
from both `M.profileId` and `tr.adapterId`. -/
theorem withAttributedBoundary_profileId_distinct
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (isPinnedRef : BoundaryRefOracle Prog Query Ret' Mem → Prop)
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (tr : BoundaryTransform Ret Ret')
    (kind : BoundaryBridgeKind Prog Query Ret' Mem)
    (hValid : BoundaryBridgeValid isPinnedRef M tr kind) :
    (withAttributedBoundary isPinnedRef tr M kind hValid).profileId ≠ "" ∧
    (withAttributedBoundary isPinnedRef tr M kind hValid).profileId ≠
      M.profileId ∧
    (withAttributedBoundary isPinnedRef tr M kind hValid).profileId ≠
      tr.adapterId :=
  ⟨boundaryProfileId_nonEmpty M.profileId tr.adapterId,
   boundaryProfileId_ne_base M.profileId tr.adapterId,
   boundaryProfileId_ne_adapter M.profileId tr.adapterId⟩

/-- `withAttributedBoundary` never inflates `oracleAssuranceRank` above either
`M.oracleGrade` or `kind.adapterGrade tr.adapterId`. -/
theorem withAttributedBoundary_grade_monotone
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (isPinnedRef : BoundaryRefOracle Prog Query Ret' Mem → Prop)
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (tr : BoundaryTransform Ret Ret')
    (kind : BoundaryBridgeKind Prog Query Ret' Mem)
    (hValid : BoundaryBridgeValid isPinnedRef M tr kind) :
    oracleAssuranceRank
      (withAttributedBoundary isPinnedRef tr M kind hValid).oracleGrade ≤
      oracleAssuranceRank M.oracleGrade ∧
    oracleAssuranceRank
      (withAttributedBoundary isPinnedRef tr M kind hValid).oracleGrade ≤
      oracleAssuranceRank (kind.adapterGrade tr.adapterId) :=
  oracleGradeMeet_rank_le
    (boundaryProfileId M.profileId tr.adapterId)
    M.oracleGrade (kind.adapterGrade tr.adapterId)

/-- Gap conservation across `withAttributedBoundary`: every entry in
`intrinsicModelGaps M` (including `oracleGradeGaps M.oracleGrade` for unbridged
guests AND all `M.modelGaps`) and every entry in
`kind.adapterGaps tr.adapterId` is preserved in `modelGaps`. -/
theorem withAttributedBoundary_conserves_gaps
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (isPinnedRef : BoundaryRefOracle Prog Query Ret' Mem → Prop)
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (tr : BoundaryTransform Ret Ret')
    (kind : BoundaryBridgeKind Prog Query Ret' Mem)
    (hValid : BoundaryBridgeValid isPinnedRef M tr kind) :
    (∀ g, g ∈ intrinsicModelGaps M →
      g ∈ (withAttributedBoundary isPinnedRef tr M kind hValid).modelGaps) ∧
    (∀ g, g ∈ kind.adapterGaps tr.adapterId →
      g ∈ (withAttributedBoundary isPinnedRef tr M kind hValid).modelGaps) := by
  refine ⟨?_, ?_⟩
  · intro g hIn
    exact mem_append_right
      (oracleGradeGaps
        (oracleGradeMeet (boundaryProfileId M.profileId tr.adapterId)
          M.oracleGrade (kind.adapterGrade tr.adapterId)) ++
        kind.adapterGaps tr.adapterId) hIn
  · intro g hIn
    exact mem_append_left
      (mem_append_right
        (oracleGradeGaps
          (oracleGradeMeet (boundaryProfileId M.profileId tr.adapterId)
            M.oracleGrade (kind.adapterGrade tr.adapterId))) hIn)

/-- Without a simulation proof (`withUnbridgedBoundary`), wrapping `M`
downgrades `oracleGrade` to
`.unbridged (boundaryProfileId M.profileId tr.adapterId)` (even if `M` was
`.biFaultEquiv`) and forces `.unbridgedSemantics tr.adapterId`,
`.unverifiedDownstream tr.adapterId`, and all `intrinsicModelGaps M` into every
valid envelope's `gaps`. -/
theorem withUnbridgedBoundary_enforces_downgrade_and_gaps
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (tr : BoundaryTransform Ret Ret')
    (gaps : List DisclosedGap)
    (hSub : ∀ g, g ∈ (withUnbridgedBoundary tr M).modelGaps → g ∈ gaps) :
    let pid := boundaryProfileId M.profileId tr.adapterId
    (withUnbridgedBoundary tr M).oracleGrade = .unbridged pid ∧
    .unbridgedSemantics pid ∈ gaps ∧
    .unbridgedSemantics tr.adapterId ∈ gaps ∧
    .unverifiedDownstream tr.adapterId ∈ gaps ∧
    (∀ g, g ∈ intrinsicModelGaps M → g ∈ gaps) := by
  have hGrade :
      (withUnbridgedBoundary tr M).oracleGrade =
        .unbridged (boundaryProfileId M.profileId tr.adapterId) :=
    oracleGradeMeet_unbridged_right
      (boundaryProfileId M.profileId tr.adapterId) tr.adapterId M.oracleGrade
  have hPidGap :
      .unbridgedSemantics (boundaryProfileId M.profileId tr.adapterId) ∈
        (withUnbridgedBoundary tr M).modelGaps := by
    change
      .unbridgedSemantics (boundaryProfileId M.profileId tr.adapterId) ∈
        oracleGradeGaps
          (oracleGradeMeet (boundaryProfileId M.profileId tr.adapterId)
            M.oracleGrade (.unbridged tr.adapterId)) ++
          [.unbridgedSemantics tr.adapterId,
           .unverifiedDownstream tr.adapterId] ++
          intrinsicModelGaps M
    rw [oracleGradeMeet_unbridged_right]
    exact List.Mem.head _
  have ⟨hGuestSub, hAdSub⟩ :=
    withAttributedBoundary_conserves_gaps
      noPinnedBoundaryRef M tr .unbridged True.intro
  exact ⟨hGrade,
    hSub _ hPidGap,
    hSub _ (hAdSub _ (List.Mem.head _)),
    hSub _ (hAdSub _ (List.Mem.tail _ (List.Mem.head _))),
    fun g hg => hSub g (hGuestSub g hg)⟩

/-- `EnvelopeGradeDisclosed` holds automatically on `withAttributedBoundary`
whenever `M`'s bridged oracle ID is non-empty (from `EnvelopeCommonValid` on
`M`) and the wrapped model's `modelGaps` are included in `gaps`. -/
theorem withAttributedBoundary_gradeDisclosed
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (isPinnedRef : BoundaryRefOracle Prog Query Ret' Mem → Prop)
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (tr : BoundaryTransform Ret Ret')
    (kind : BoundaryBridgeKind Prog Query Ret' Mem)
    (hValid : BoundaryBridgeValid isPinnedRef M tr kind)
    (guestGaps gaps : List DisclosedGap)
    (hGuestDisc : EnvelopeGradeDisclosed M.profileId M.oracleGrade guestGaps)
    (hSub :
      ∀ g, g ∈ (withAttributedBoundary isPinnedRef tr M kind hValid).modelGaps →
        g ∈ gaps) :
    EnvelopeGradeDisclosed
      (withAttributedBoundary isPinnedRef tr M kind hValid).profileId
      (withAttributedBoundary isPinnedRef tr M kind hValid).oracleGrade
      gaps := by
  cases kind with
  | unbridged =>
    change EnvelopeGradeDisclosed
      (boundaryProfileId M.profileId tr.adapterId)
      (oracleGradeMeet (boundaryProfileId M.profileId tr.adapterId)
        M.oracleGrade (.unbridged tr.adapterId))
      gaps
    rw [oracleGradeMeet_unbridged_right]
    refine ⟨rfl, hSub _ ?_⟩
    change
      .unbridgedSemantics (boundaryProfileId M.profileId tr.adapterId) ∈
        oracleGradeGaps
          (oracleGradeMeet (boundaryProfileId M.profileId tr.adapterId)
            M.oracleGrade (.unbridged tr.adapterId)) ++
          [.unbridgedSemantics tr.adapterId,
           .unverifiedDownstream tr.adapterId] ++
          intrinsicModelGaps M
    rw [oracleGradeMeet_unbridged_right]
    exact List.Mem.head _
  | forwardSim ref =>
    cases hMG : M.oracleGrade with
    | unbridged gpid =>
      change EnvelopeGradeDisclosed
        (boundaryProfileId M.profileId tr.adapterId)
        (oracleGradeMeet (boundaryProfileId M.profileId tr.adapterId)
          M.oracleGrade (.forwardSim ref.oracleId))
        gaps
      rw [hMG]
      refine ⟨rfl, hSub _ ?_⟩
      change
        .unbridgedSemantics (boundaryProfileId M.profileId tr.adapterId) ∈
          oracleGradeGaps
            (oracleGradeMeet (boundaryProfileId M.profileId tr.adapterId)
              M.oracleGrade (.forwardSim ref.oracleId)) ++
            [] ++ intrinsicModelGaps M
      rw [hMG]
      exact List.Mem.head _
    | forwardSim oid1 =>
      rw [hMG] at hGuestDisc
      change EnvelopeGradeDisclosed
        (boundaryProfileId M.profileId tr.adapterId)
        (oracleGradeMeet (boundaryProfileId M.profileId tr.adapterId)
          M.oracleGrade (.forwardSim ref.oracleId))
        gaps
      rw [hMG]
      exact oracleCompositeId_nonEmpty ref.oracleId hGuestDisc
    | biFaultEquiv oid1 =>
      rw [hMG] at hGuestDisc
      change EnvelopeGradeDisclosed
        (boundaryProfileId M.profileId tr.adapterId)
        (oracleGradeMeet (boundaryProfileId M.profileId tr.adapterId)
          M.oracleGrade (.forwardSim ref.oracleId))
        gaps
      rw [hMG]
      exact oracleCompositeId_nonEmpty ref.oracleId hGuestDisc
  | biFaultEquiv ref =>
    cases hMG : M.oracleGrade with
    | unbridged gpid =>
      change EnvelopeGradeDisclosed
        (boundaryProfileId M.profileId tr.adapterId)
        (oracleGradeMeet (boundaryProfileId M.profileId tr.adapterId)
          M.oracleGrade (.biFaultEquiv ref.oracleId))
        gaps
      rw [hMG]
      refine ⟨rfl, hSub _ ?_⟩
      change
        .unbridgedSemantics (boundaryProfileId M.profileId tr.adapterId) ∈
          oracleGradeGaps
            (oracleGradeMeet (boundaryProfileId M.profileId tr.adapterId)
              M.oracleGrade (.biFaultEquiv ref.oracleId)) ++
            [] ++ intrinsicModelGaps M
      rw [hMG]
      exact List.Mem.head _
    | forwardSim oid1 =>
      rw [hMG] at hGuestDisc
      change EnvelopeGradeDisclosed
        (boundaryProfileId M.profileId tr.adapterId)
        (oracleGradeMeet (boundaryProfileId M.profileId tr.adapterId)
          M.oracleGrade (.biFaultEquiv ref.oracleId))
        gaps
      rw [hMG]
      exact oracleCompositeId_nonEmpty ref.oracleId hGuestDisc
    | biFaultEquiv oid1 =>
      rw [hMG] at hGuestDisc
      change EnvelopeGradeDisclosed
        (boundaryProfileId M.profileId tr.adapterId)
        (oracleGradeMeet (boundaryProfileId M.profileId tr.adapterId)
          M.oracleGrade (.biFaultEquiv ref.oracleId))
        gaps
      rw [hMG]
      exact oracleCompositeId_nonEmpty ref.oracleId hGuestDisc

/-- Claim-shape gap conservation across `withAttributedBoundary`: every entry in
`M.claimShapeGaps cs` is preserved in the wrapped model's `claimShapeGaps cs`,
and `ClaimShape.termination` additionally requires
`[.unbridgedSemantics M.profileId, .configuredReferenceScope oid1]` when
`M.oracleGrade = .forwardSim oid1` and
`[.unbridgedSemantics tr.adapterId, .configuredReferenceScope ref.oracleId]`
when `kind = .forwardSim ref`. -/
theorem withAttributedBoundary_claimShapeGaps_conserved
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (isPinnedRef : BoundaryRefOracle Prog Query Ret' Mem → Prop)
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (tr : BoundaryTransform Ret Ret')
    (kind : BoundaryBridgeKind Prog Query Ret' Mem)
    (hValid : BoundaryBridgeValid isPinnedRef M tr kind) :
    (∀ cs g, g ∈ M.claimShapeGaps cs →
      g ∈ (withAttributedBoundary isPinnedRef tr M kind hValid).claimShapeGaps
        cs) ∧
    (∀ (oid1 : String) (gaps : List DisclosedGap),
      M.oracleGrade = .forwardSim oid1 →
      (∀ g,
        g ∈ (withAttributedBoundary isPinnedRef tr M kind hValid).claimShapeGaps
          .termination → g ∈ gaps) →
      DisclosedGap.unbridgedSemantics M.profileId ∈ gaps ∧
      DisclosedGap.configuredReferenceScope oid1 ∈ gaps) ∧
    (∀ (ref : BoundaryRefOracle Prog Query Ret' Mem) (gaps : List DisclosedGap),
      kind = .forwardSim ref →
      (∀ g,
        g ∈ (withAttributedBoundary isPinnedRef tr M kind hValid).claimShapeGaps
          .termination → g ∈ gaps) →
      DisclosedGap.unbridgedSemantics tr.adapterId ∈ gaps ∧
      DisclosedGap.configuredReferenceScope ref.oracleId ∈ gaps) := by
  refine ⟨?_, ?_, ?_⟩
  · intro cs g hIn
    cases cs with
    | existsWitness => exact hIn
    | forallSafety  => exact hIn
    | generalHyper  => exact hIn
    | subsetHyper   => exact hIn
    | termination   =>
      exact mem_append_right _ (mem_append_right _ hIn)
  · intro oid1 gaps hMG hSub
    refine ⟨hSub _ ?_, hSub _ ?_⟩
    · dsimp only [withAttributedBoundary, boundaryClaimShapeGaps]
      rw [hMG]
      exact List.Mem.head _
    · dsimp only [withAttributedBoundary, boundaryClaimShapeGaps]
      rw [hMG]
      exact List.Mem.tail _ (List.Mem.head _)
  · intro ref gaps hKind hSub
    refine ⟨hSub _ ?_, hSub _ ?_⟩
    · dsimp only [withAttributedBoundary, boundaryClaimShapeGaps]
      rw [hKind]
      exact mem_append_right _ (List.Mem.head _)
    · dsimp only [withAttributedBoundary, boundaryClaimShapeGaps]
      rw [hKind]
      exact mem_append_right _ (List.Mem.tail _ (List.Mem.head _))

/-- `ModelTotal` lifts automatically across `withAttributedBoundary`. -/
theorem modelTotal_withAttributedBoundary
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (isPinnedRef : BoundaryRefOracle Prog Query Ret' Mem → Prop)
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (tr : BoundaryTransform Ret Ret')
    (kind : BoundaryBridgeKind Prog Query Ret' Mem)
    (hValid : BoundaryBridgeValid isPinnedRef M tr kind)
    (hTot : ModelTotal M) :
    ModelTotal (withAttributedBoundary isPinnedRef tr M kind hValid) := by
  intro prog defId body q hP hAt hB hExt hDom hWf
  cases kind with
  | unbridged =>
    cases hTot prog defId body q hP hAt hB hExt hDom hWf with
    | inl hProd =>
      cases hProd with
      | intro out hOut => exact Or.inl ⟨tr.remap out, ⟨out, hOut, rfl⟩⟩
    | inr hDiv => exact Or.inr (Or.inl hDiv)
  | forwardSim _ =>
    cases hTot prog defId body q hP hAt hB hExt hDom hWf.1 with
    | inl hProd =>
      cases hProd with
      | intro out hOut =>
        exact Or.inl ⟨tr.remap out, Or.inl ⟨out, hOut, rfl⟩⟩
    | inr hDiv => exact Or.inr (Or.inl hDiv)
  | biFaultEquiv _ =>
    cases hTot prog defId body q hP hAt hB hExt hDom hWf.1 with
    | inl hProd =>
      cases hProd with
      | intro out hOut =>
        exact Or.inl ⟨tr.remap out, Or.inl ⟨out, hOut, rfl⟩⟩
    | inr hDiv => exact Or.inr (Or.inl (Or.inl hDiv))

/-- `AdmittedTotalBody` lifts automatically across `withAttributedBoundary`. -/
theorem AdmittedTotalBody.withAttributedBoundary
    {Prog Body Sig Query Ret Ret' Mem : Type}
    {M : ExecutionModel Prog Body Sig Query Ret Mem}
    {prog : Prog} {defId : Nat} {body : Body}
    (isPinnedRef : BoundaryRefOracle Prog Query Ret' Mem → Prop)
    (tr : BoundaryTransform Ret Ret')
    (kind : BoundaryBridgeKind Prog Query Ret' Mem)
    (hValid : BoundaryBridgeValid isPinnedRef M tr kind)
    (hAdm : AdmittedTotalBody M prog defId body) :
    AdmittedTotalBody
      (Anneal.Framework.AssuranceConservation.withAttributedBoundary
        isPinnedRef tr M kind hValid)
      prog defId body where
  program_admitted := hAdm.program_admitted
  body_at          := hAdm.body_at
  body_admitted    := hAdm.body_admitted
  not_external     := hAdm.not_external
  model_total      :=
    modelTotal_withAttributedBoundary isPinnedRef M tr kind hValid
      hAdm.model_total

/-- No `BoundaryTransform` can manufacture a literal-termination mask
(`terminates = true` and `noAbort = true`) from a guest mask with
`eff.noAbort = false`: whenever `tr.liftEffects eff` claims both
`terminates = true` and `noAbort = true`, `eff` already had
`eff.terminates = true` and `eff.noAbort = true`. -/
theorem liftEffects_literal_termination_requires_guest
    {Ret Ret' : Type} (tr : BoundaryTransform Ret Ret') (eff : EffectMask)
    (hTerm : (tr.liftEffects eff).terminates = true)
    (hNoAbt : (tr.liftEffects eff).noAbort = true) :
    eff.terminates = true ∧ eff.noAbort = true := by
  refine ⟨bool_and_left hTerm, ?_⟩
  have hT2 := bool_and_right hTerm
  have hA1 := bool_and_left hNoAbt
  cases hEA : eff.noAbort with
  | true => rfl
  | false =>
    rw [hEA] at hT2 hA1
    cases hAct : tr.onAbort.isAbort with
    | false =>
      rw [hAct] at hT2
      cases hT2
    | true =>
      rw [hAct] at hA1
      cases hA1

private theorem liftEffects_noUnwind_on_remap
    {Prog Body Sig Query Ret Ret' Mem : Type}
    {M : ExecutionModel Prog Body Sig Query Ret Mem}
    {tr : BoundaryTransform Ret Ret'}
    {eff : EffectMask} {ep : Prog} {q : Query}
    (hUnw : eff.noUnwind = true → ∀ m, ¬ M.produces ep q (.unwound m))
    (hAbt : eff.noAbort = true → ∀ m, ¬ M.produces ep q (.aborted m))
    (hLU : (tr.liftEffects eff).noUnwind = true)
    (m : Mem)
    (hMapped : ∃ out, M.produces ep q out ∧ tr.remap out = .unwound m) :
    False := by
  cases hMapped with
  | intro out hBoth =>
    have hProd := hBoth.1
    have hMap := hBoth.2
    have hU1 := bool_and_left hLU
    have hU2 := bool_and_right hLU
    cases out with
    | returned _ _ => cases hMap
    | unwound m0 =>
      cases hEU : eff.noUnwind with
      | true => exact hUnw hEU m0 hProd
      | false =>
        rw [hEU] at hU1
        cases hAct : tr.onUnwind with
        | passReturn _ =>
          dsimp only [BoundaryTransform.remap] at hMap
          rw [hAct] at hMap
          cases hMap
        | passAbort =>
          dsimp only [BoundaryTransform.remap] at hMap
          rw [hAct] at hMap
          cases hMap
        | passUnwind =>
          dsimp only [BoundaryAction.isUnwind] at hU1
          rw [hAct] at hU1
          cases hU1
    | aborted m0 =>
      cases hEA : eff.noAbort with
      | true => exact hAbt hEA m0 hProd
      | false =>
        rw [hEA] at hU2
        cases hAct : tr.onAbort with
        | passReturn _ =>
          dsimp only [BoundaryTransform.remap] at hMap
          rw [hAct] at hMap
          cases hMap
        | passAbort =>
          dsimp only [BoundaryTransform.remap] at hMap
          rw [hAct] at hMap
          cases hMap
        | passUnwind =>
          dsimp only [BoundaryAction.isUnwind] at hU2
          rw [hAct] at hU2
          cases hU2

private theorem liftEffects_noAbort_on_remap
    {Prog Body Sig Query Ret Ret' Mem : Type}
    {M : ExecutionModel Prog Body Sig Query Ret Mem}
    {tr : BoundaryTransform Ret Ret'}
    {eff : EffectMask} {ep : Prog} {q : Query}
    (hUnw : eff.noUnwind = true → ∀ m, ¬ M.produces ep q (.unwound m))
    (hAbt : eff.noAbort = true → ∀ m, ¬ M.produces ep q (.aborted m))
    (hLA : (tr.liftEffects eff).noAbort = true)
    (m : Mem)
    (hMapped : ∃ out, M.produces ep q out ∧ tr.remap out = .aborted m) :
    False := by
  cases hMapped with
  | intro out hBoth =>
    have hProd := hBoth.1
    have hMap := hBoth.2
    have hA1 := bool_and_left hLA
    have hA2 := bool_and_right hLA
    cases out with
    | returned _ _ => cases hMap
    | aborted m0 =>
      cases hEA : eff.noAbort with
      | true => exact hAbt hEA m0 hProd
      | false =>
        rw [hEA] at hA1
        cases hAct : tr.onAbort with
        | passReturn _ =>
          dsimp only [BoundaryTransform.remap] at hMap
          rw [hAct] at hMap
          cases hMap
        | passUnwind =>
          dsimp only [BoundaryTransform.remap] at hMap
          rw [hAct] at hMap
          cases hMap
        | passAbort =>
          dsimp only [BoundaryAction.isAbort] at hA1
          rw [hAct] at hA1
          cases hA1
    | unwound m0 =>
      cases hEU : eff.noUnwind with
      | true => exact hUnw hEU m0 hProd
      | false =>
        rw [hEU] at hA2
        cases hAct : tr.onUnwind with
        | passReturn _ =>
          dsimp only [BoundaryTransform.remap] at hMap
          rw [hAct] at hMap
          cases hMap
        | passUnwind =>
          dsimp only [BoundaryTransform.remap] at hMap
          rw [hAct] at hMap
          cases hMap
        | passAbort =>
          dsimp only [BoundaryAction.isAbort] at hA2
          rw [hAct] at hA2
          cases hA2

/-- Soundness of `BoundaryTransform.liftEffects` on `withAttributedBoundary`
over both guest remapped executions and any bound `BoundaryRefOracle`. -/
theorem withAttributedBoundary_liftEffects_sound
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (isPinnedRef : BoundaryRefOracle Prog Query Ret' Mem → Prop)
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (tr : BoundaryTransform Ret Ret')
    (kind : BoundaryBridgeKind Prog Query Ret' Mem)
    (hValid : BoundaryBridgeValid isPinnedRef M tr kind)
    {prog : Prog} {defId : Nat} {body : Body} (q : Query)
    (hAdm : AdmittedTotalBody M prog defId body)
    (hDom : M.entryDom body q)
    (hWf : M.wellFormed (M.execForBody prog defId) q)
    (eff : EffectMask)
    (hTerm : eff.terminates = true → ¬ M.diverges (M.execForBody prog defId) q)
    (hUnw : eff.noUnwind = true →
      ∀ m, ¬ M.produces (M.execForBody prog defId) q (.unwound m))
    (hAbt : eff.noAbort = true →
      ∀ m, ¬ M.produces (M.execForBody prog defId) q (.aborted m)) :
    let ep := M.execForBody prog defId
    let W := withAttributedBoundary isPinnedRef tr M kind hValid
    ((tr.liftEffects eff).terminates = true → ¬ W.diverges ep q) ∧
    ((tr.liftEffects eff).noUnwind = true →
      ∀ m, ¬ W.produces ep q (.unwound m)) ∧
    ((tr.liftEffects eff).noAbort = true →
      ∀ m, ¬ W.produces ep q (.aborted m)) ∧
    ((tr.liftEffects eff).terminates = true →
      (tr.liftEffects eff).noAbort = true →
      eff.terminates = true ∧ eff.noAbort = true) :=
  by
  intro ep W
  have hBaseDiv :
      (tr.liftEffects eff).terminates = true →
      ¬ (M.diverges ep q ∨
          (tr.onAbort.isAbort = false ∧ ∃ m, M.produces ep q (.aborted m))) :=
    by
    intro hLT hDivB
    cases hDivB with
    | inl hDivM => exact hTerm (bool_and_left hLT) hDivM
    | inr hRemapAbt =>
      have hOr := bool_and_right hLT
      cases hEA : eff.noAbort with
      | true =>
        cases hRemapAbt.2 with
        | intro m0 hProdAbt => exact hAbt hEA m0 hProdAbt
      | false =>
        rw [hEA, hRemapAbt.1] at hOr
        cases hOr
  refine ⟨?_, ?_, ?_,
    liftEffects_literal_termination_requires_guest tr eff⟩
  · intro hLT hDivW
    cases kind with
    | unbridged => exact hBaseDiv hLT hDivW
    | forwardSim _ => exact hBaseDiv hLT hDivW
    | biFaultEquiv ref =>
      cases hDivW with
      | inl hBase => exact hBaseDiv hLT hBase
      | inr hRefDiv =>
        exact hTerm (bool_and_left hLT)
          ((hValid.2.2.diverges_iff prog defId body q hAdm hDom hWf).2 hRefDiv)
  · intro hLU m hProdW
    cases kind with
    | unbridged =>
      exact liftEffects_noUnwind_on_remap hUnw hAbt hLU m hProdW
    | forwardSim ref =>
      cases hProdW with
      | inl hMap =>
        exact liftEffects_noUnwind_on_remap hUnw hAbt hLU m hMap
      | inr hRef =>
        exact liftEffects_noUnwind_on_remap hUnw hAbt hLU m
          (hValid.2.2.outcome_contain prog defId body q (.unwound m) hAdm hDom
            hWf hRef)
    | biFaultEquiv ref =>
      cases hProdW with
      | inl hMap =>
        exact liftEffects_noUnwind_on_remap hUnw hAbt hLU m hMap
      | inr hRef =>
        exact liftEffects_noUnwind_on_remap hUnw hAbt hLU m
          (hValid.2.2.forward_bridge.outcome_contain prog defId body q
            (.unwound m) hAdm hDom hWf hRef)
  · intro hLA m hProdW
    cases kind with
    | unbridged =>
      exact liftEffects_noAbort_on_remap hUnw hAbt hLA m hProdW
    | forwardSim ref =>
      cases hProdW with
      | inl hMap =>
        exact liftEffects_noAbort_on_remap hUnw hAbt hLA m hMap
      | inr hRef =>
        exact liftEffects_noAbort_on_remap hUnw hAbt hLA m
          (hValid.2.2.outcome_contain prog defId body q (.aborted m) hAdm hDom
            hWf hRef)
    | biFaultEquiv ref =>
      cases hProdW with
      | inl hMap =>
        exact liftEffects_noAbort_on_remap hUnw hAbt hLA m hMap
      | inr hRef =>
        exact liftEffects_noAbort_on_remap hUnw hAbt hLA m
          (hValid.2.2.forward_bridge.outcome_contain prog defId body q
            (.aborted m) hAdm hDom hWf hRef)

/-- Direct semantic projection theorem for `.forwardSim ref` boundaries: because
`withAttributedBoundary` binds `ref` directly into `wellFormed` and `produces`,
any `BodySatisfiesEntry` over `withAttributedBoundary` immediately establishes
UB-freedom (`¬ ref.faultsUB`) and return, unwind, and abort postconditions on
`ref.produces`. -/
theorem withAttributedBoundary_forwardSim_transfers_to_ref
    {Prog Body Sig Query Ret Ret' Mem : Type}
    {isPinnedRef : BoundaryRefOracle Prog Query Ret' Mem → Prop}
    {M : ExecutionModel Prog Body Sig Query Ret Mem}
    {tr : BoundaryTransform Ret Ret'}
    {ref : BoundaryRefOracle Prog Query Ret' Mem}
    {hValid : BoundaryBridgeValid isPinnedRef M tr (.forwardSim ref)}
    {prog : Prog} {defId : Nat} {gaps : List DisclosedGap}
    {body : Body} {e : VerifiedEntry Sig Query Ret' Mem} {q : Query}
    (hSat :
      BodySatisfiesEntry
        (withAttributedBoundary isPinnedRef tr M (.forwardSim ref) hValid)
        prog defId gaps body e)
    (hDom : M.entryDom body q)
    (hBeh : e.contract.effectiveBehaviorPre (M.bodyIsUnsafe body) q) :
    ¬ ref.faultsUB (M.execForBody prog defId) q ∧
    (∀ r' m, ref.produces (M.execForBody prog defId) q (.returned r' m) →
      e.contract.postReturn q r' m) ∧
    (∀ m, ref.produces (M.execForBody prog defId) q (.unwound m) →
      e.contract.effects.noUnwind = false ∧ e.contract.postUnwind q m) ∧
    (∀ m, ref.produces (M.execForBody prog defId) q (.aborted m) →
      e.contract.effects.noAbort = false ∧ e.contract.postAbort q m) := by
  have hWfW := hSat.2.2.2.2.1 q hDom hBeh.1
  have hPost := hSat.2.2.2.2.2.1 q hDom hBeh
  exact ⟨hWfW.2,
    fun r' m hRef => (hPost.2.1 r' m (Or.inr hRef)).2,
    fun m hRef => (hPost.2.2.1 m (Or.inr hRef)).2,
    fun m hRef => (hPost.2.2.2 m (Or.inr hRef)).2⟩

/-- Bidirectional semantic projection theorem: because `withAttributedBoundary`
binds `ref.diverges` directly into `diverges` on `.biFaultEquiv ref`,
`e.contract.effects.terminates = true` directly establishes `¬ ref.diverges`. -/
theorem withAttributedBoundary_biFaultEquiv_transfers_termination
    {Prog Body Sig Query Ret Ret' Mem : Type}
    {isPinnedRef : BoundaryRefOracle Prog Query Ret' Mem → Prop}
    {M : ExecutionModel Prog Body Sig Query Ret Mem}
    {tr : BoundaryTransform Ret Ret'}
    {ref : BoundaryRefOracle Prog Query Ret' Mem}
    {hValid : BoundaryBridgeValid isPinnedRef M tr (.biFaultEquiv ref)}
    {prog : Prog} {defId : Nat} {gaps : List DisclosedGap}
    {body : Body} {e : VerifiedEntry Sig Query Ret' Mem} {q : Query}
    (hSat :
      BodySatisfiesEntry
        (withAttributedBoundary isPinnedRef tr M (.biFaultEquiv ref) hValid)
        prog defId gaps body e)
    (hDom : M.entryDom body q)
    (hBeh : e.contract.effectiveBehaviorPre (M.bodyIsUnsafe body) q)
    (hTerm : e.contract.effects.terminates = true) :
    ¬ ref.diverges (M.execForBody prog defId) q := by
  have hNoDivW := (hSat.2.2.2.2.2.1 q hDom hBeh).1 hTerm
  exact fun hRefDiv => hNoDivW (Or.inr hRefDiv)

/-! ## 3. `ExtAssumption`, `AssuranceLedger`, & `withAttributedSimAdapter` -/

/-- Category tag for out-of-tree or caller-supplied extension assumptions
recorded in `AssuranceLedger.effectivePlugins`. -/
inductive ExtAssumptionKind where
  | simAdapter
  | boundaryAdapter
  | opGate
  | executionModel
  | captureAdapter

/-- Exhaustive 25-arm structural equality on `ExtAssumptionKind` (`0`
`Decidable` synthesis, `0` `_sparseCasesOn`). -/
@[expose] def ExtAssumptionKind.beq : ExtAssumptionKind → ExtAssumptionKind →
    Bool
  | .simAdapter, .simAdapter           => true
  | .boundaryAdapter, .boundaryAdapter => true
  | .opGate, .opGate                   => true
  | .executionModel, .executionModel   => true
  | .captureAdapter, .captureAdapter   => true
  | .simAdapter, .boundaryAdapter      => false
  | .simAdapter, .opGate               => false
  | .simAdapter, .executionModel       => false
  | .simAdapter, .captureAdapter       => false
  | .boundaryAdapter, .simAdapter      => false
  | .boundaryAdapter, .opGate          => false
  | .boundaryAdapter, .executionModel  => false
  | .boundaryAdapter, .captureAdapter  => false
  | .opGate, .simAdapter               => false
  | .opGate, .boundaryAdapter          => false
  | .opGate, .executionModel           => false
  | .opGate, .captureAdapter           => false
  | .executionModel, .simAdapter       => false
  | .executionModel, .boundaryAdapter  => false
  | .executionModel, .opGate           => false
  | .executionModel, .captureAdapter   => false
  | .captureAdapter, .simAdapter       => false
  | .captureAdapter, .boundaryAdapter  => false
  | .captureAdapter, .opGate           => false
  | .captureAdapter, .executionModel   => false

theorem extAssumptionKind_beq_refl (k : ExtAssumptionKind) :
    ExtAssumptionKind.beq k k = true := by
  cases k <;> rfl

theorem extAssumptionKind_eq_of_beq {a b : ExtAssumptionKind}
    (h : ExtAssumptionKind.beq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- Explicit extension-assumption ledger entry attributing an out-of-tree
adapter, operation gate, or semantic cartridge by
`(kind, adapterId, coneSha256)`. -/
structure ExtAssumption where
  kind       : ExtAssumptionKind
  adapterId  : String
  coneSha256 : String

@[expose] def ExtAssumption.beq (a b : ExtAssumption) : Bool :=
  ExtAssumptionKind.beq a.kind b.kind &&
    (a.adapterId == b.adapterId) &&
    (a.coneSha256 == b.coneSha256)

theorem extAssumption_beq_refl (a : ExtAssumption) :
    ExtAssumption.beq a a = true := by
  unfold ExtAssumption.beq
  rw [extAssumptionKind_beq_refl a.kind,
      beq_self_eq_true a.adapterId,
      beq_self_eq_true a.coneSha256]
  rfl

theorem extAssumption_eq_of_beq {a b : ExtAssumption}
    (h : ExtAssumption.beq a b = true) : a = b := by
  have hSha : a.coneSha256 = b.coneSha256 := eq_of_beq (bool_and_right h)
  have hLeft := bool_and_left h
  have hId : a.adapterId = b.adapterId := eq_of_beq (bool_and_right hLeft)
  have hKind : a.kind = b.kind :=
    extAssumptionKind_eq_of_beq (bool_and_left hLeft)
  cases a
  cases b
  dsimp only at hKind hId hSha
  rw [hKind, hId, hSha]

/-- Exhaustive 9-arm classifier distinguishing Ring-0 scope/profile disclosures
(`false`) from undischarged boundary assumptions (`.assumedExternalCallee`,
`.waivedInhabitation`) that block `.coreVerified` (`true`). -/
@[expose] def isBoundaryGap : DisclosedGap → Bool
  | .unbridgedSemantics _          => false
  | .callerRawPtrAliasing _        => false
  | .callerMemoryThreadIsolation _ => false
  | .configuredReferenceScope _    => false
  | .assumedExternalCallee _       => true
  | .waivedInhabitation _          => true
  | .selectedUnitScope             => false
  | .rawLegacySpec                 => false
  | .unverifiedDownstream _        => false

/-- Return `true` iff `gaps` contains at least one `isBoundaryGap` entry
(`List.foldr`, `0` `._unsafe_rec`). -/
@[expose] def hasBoundaryGap (gaps : List DisclosedGap) : Bool :=
  List.foldr (fun g acc => isBoundaryGap g || acc) false gaps

theorem hasBoundaryGap_of_mem :
    ∀ {gaps : List DisclosedGap} {g : DisclosedGap},
      g ∈ gaps → isBoundaryGap g = true → hasBoundaryGap gaps = true
  | [], _, hMem, _ => by cases hMem
  | hd :: tl, _, hMem, hB => by
    change (isBoundaryGap hd || hasBoundaryGap tl) = true
    cases hMem with
    | head _ =>
      rw [hB]
      rfl
    | tail _ hTl =>
      rw [hasBoundaryGap_of_mem hTl hB]
      cases isBoundaryGap hd <;> rfl

theorem hasBoundaryGap_append (g1 g2 : List DisclosedGap) :
    hasBoundaryGap (g1 ++ g2) = (hasBoundaryGap g1 || hasBoundaryGap g2) := by
  induction g1 with
  | nil =>
    dsimp only [hasBoundaryGap, List.nil_append, List.foldr]
    cases hasBoundaryGap g2 <;> rfl
  | cons hd tl ih =>
    change (isBoundaryGap hd || hasBoundaryGap (tl ++ g2)) =
      ((isBoundaryGap hd || hasBoundaryGap tl) || hasBoundaryGap g2)
    rw [ih]
    cases isBoundaryGap hd <;> cases hasBoundaryGap tl <;>
      cases hasBoundaryGap g2 <;> rfl

/-- Three-tier assurance classification separating operational taint
(`tainted`), pure core verification (`coreVerified`), and clean verification
backed by disclosed extension assumptions (`verifiedWithExtensions`). -/
inductive AssuranceVerdict where
  | coreVerified
  | verifiedWithExtensions
  | tainted

/-- Combined assurance ledger pairing operational taint, Ring-0 `DisclosedGap`
entries, and `ExtAssumption` plugin disclosures. -/
structure AssuranceLedger where
  taintedRun       : Bool := false
  effectiveGaps    : List DisclosedGap
  effectivePlugins : List ExtAssumption

/-- Classify an `AssuranceLedger` into an `AssuranceVerdict`. -/
@[expose] def classifyAssurance (L : AssuranceLedger) : AssuranceVerdict :=
  match L.taintedRun with
  | true => .tainted
  | false =>
    match hasBoundaryGap L.effectiveGaps || !L.effectivePlugins.isEmpty with
    | false => .coreVerified
    | true  => .verifiedWithExtensions

/-- Exact characterization of `.coreVerified`: holds iff `taintedRun = false`,
`hasBoundaryGap effectiveGaps = false`, and `effectivePlugins = []`. -/
theorem classifyAssurance_eq_coreVerified_iff (L : AssuranceLedger) :
    classifyAssurance L = .coreVerified ↔
      L.taintedRun = false ∧
      hasBoundaryGap L.effectiveGaps = false ∧
      L.effectivePlugins = [] := by
  cases hT : L.taintedRun with
  | true =>
    unfold classifyAssurance
    rw [hT]
    exact ⟨fun h => (by cases h), fun h => by cases h.1⟩
  | false =>
    unfold classifyAssurance
    rw [hT]
    cases hB : hasBoundaryGap L.effectiveGaps with
    | true =>
      exact ⟨fun h => (by cases h), fun h => by cases h.2.1⟩
    | false =>
      cases hP : L.effectivePlugins with
      | nil => exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩
      | cons _ _ =>
        exact ⟨fun h => (by cases h), fun h => by cases h.2.2⟩

/-- Any residual `ExtAssumption` in `effectivePlugins` prevents `.coreVerified`.
-/
theorem extAssumption_prevents_coreVerified (L : AssuranceLedger)
    {p : ExtAssumption} (hMem : p ∈ L.effectivePlugins) :
    classifyAssurance L ≠ .coreVerified := by
  intro hCore
  have hEmpty := (classifyAssurance_eq_coreVerified_iff L).1 hCore
  rw [hEmpty.2.2] at hMem
  cases hMem

/-- Any undischarged boundary gap (`.assumedExternalCallee` or
`.waivedInhabitation`) in `effectiveGaps` prevents `.coreVerified`. -/
theorem boundaryGap_prevents_coreVerified (L : AssuranceLedger)
    {g : DisclosedGap} (hMem : g ∈ L.effectiveGaps)
    (hBound : isBoundaryGap g = true) :
    classifyAssurance L ≠ .coreVerified := by
  intro hCore
  have hNoB := ((classifyAssurance_eq_coreVerified_iff L).1 hCore).2.1
  rw [hasBoundaryGap_of_mem hMem hBound] at hNoB
  cases hNoB

/-- Closed default Ring-0 `BoundaryTransform` pinning predicate
(`fun _ => False`), reflecting that Ring 0 (`Trusted.*`) currently pins zero
`BoundaryTransform` instances. Outside a root theorem that explicitly pins
`isPinnedTransform`, `BoundaryProvenance.ring0Pinned` is uninhabited and every
caller-supplied boundary adapter must declare `.callerAdapter`, emitting a
`.boundaryAdapter` `ExtAssumption` in `effectivePlugins`. -/
@[expose] def noRing0PinnedBoundary {Ret Ret' : Type} :
    BoundaryTransform Ret Ret' → Prop :=
  fun _ => False

/-- Provenance of a `BoundaryTransform`, indexed by an explicit root pinning
predicate `isPinnedTransform` so `.ring0Pinned` carries a kernel proof witness
`hPinned : isPinnedTransform tr` and is unconstructible under
`noRing0PinnedBoundary`. Caller-supplied boundary adapters emit a
`.boundaryAdapter` `ExtAssumption` in `effectivePlugins` that blocks
`.coreVerified`. -/
inductive BoundaryProvenance {Ret Ret' : Type}
    (isPinnedTransform : BoundaryTransform Ret Ret' → Prop)
    (tr : BoundaryTransform Ret Ret') where
  | ring0Pinned (hPinned : isPinnedTransform tr)
  | callerAdapter (adapterId : String) (coneSha256 : String)

/-- Extension-plugin residue contributed by `BoundaryProvenance`. -/
@[expose] def boundaryProvenancePlugins {Ret Ret' : Type}
    {isPinnedTransform : BoundaryTransform Ret Ret' → Prop}
    {tr : BoundaryTransform Ret Ret'} :
    BoundaryProvenance isPinnedTransform tr → List ExtAssumption
  | .ring0Pinned _ => []
  | .callerAdapter adapterId coneSha256 =>
    [{ kind := .boundaryAdapter,
       adapterId := adapterId,
       coneSha256 := coneSha256 }]

/-- Pinning, non-emptiness, and `adapterId`-binding invariant for
`BoundaryProvenance`. -/
@[expose] def BoundaryProvenanceValid {Ret Ret' : Type}
    {isPinnedTransform : BoundaryTransform Ret Ret' → Prop}
    {tr : BoundaryTransform Ret Ret'} :
    BoundaryProvenance isPinnedTransform tr → Prop
  | .ring0Pinned _ => isPinnedTransform tr
  | .callerAdapter adapterId coneSha256 =>
    adapterId = tr.adapterId ∧ coneSha256 ≠ ""

/-- Lift `guestLedger` across boundary wrapper `(M, tr, kind)` under explicit
reference-oracle validation `BoundaryBridgeValid isPinnedRef M tr kind`,
boundary adapter provenance `prov` (`BoundaryProvenanceValid prov`), and guest
gap inclusion `∀ g ∈ intrinsicModelGaps M, g ∈ guestLedger.effectiveGaps`,
appending the boundary's grade and adapter `DisclosedGap` entries (while
`ClaimShape.termination` disclosures are carried on
`(withAttributedBoundary ...).claimShapeGaps .termination`) and
`boundaryProvenancePlugins prov`. -/
@[expose] def withAttributedBoundaryLedger
    {Prog Body Sig Query Ret Ret' Mem : Type}
    {isPinnedTransform : BoundaryTransform Ret Ret' → Prop}
    (isPinnedRef : BoundaryRefOracle Prog Query Ret' Mem → Prop)
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (tr : BoundaryTransform Ret Ret')
    (kind : BoundaryBridgeKind Prog Query Ret' Mem)
    (_hValid : BoundaryBridgeValid isPinnedRef M tr kind)
    (prov : BoundaryProvenance isPinnedTransform tr)
    (_hProv : BoundaryProvenanceValid prov)
    (guestLedger : AssuranceLedger)
    (_hGuestGaps :
      ∀ g, g ∈ intrinsicModelGaps M → g ∈ guestLedger.effectiveGaps) :
    AssuranceLedger :=
  let pid := boundaryProfileId M.profileId tr.adapterId
  let outGrade :=
    oracleGradeMeet pid M.oracleGrade (kind.adapterGrade tr.adapterId)
  { taintedRun := guestLedger.taintedRun
    effectiveGaps :=
      oracleGradeGaps outGrade ++ kind.adapterGaps tr.adapterId ++
        guestLedger.effectiveGaps
    effectivePlugins :=
      guestLedger.effectivePlugins ++ boundaryProvenancePlugins prov }

/-- Under `noRing0PinnedBoundary`, `.ring0Pinned` is uninhabited and **every**
valid `BoundaryProvenance` emits a `.boundaryAdapter` `ExtAssumption` into
`effectivePlugins` and blocks `.coreVerified`. -/
theorem unpinned_boundaryAdapter_blocks_coreVerified
    {Prog Body Sig Query Ret Ret' Mem : Type}
    (isPinnedRef : BoundaryRefOracle Prog Query Ret' Mem → Prop)
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (tr : BoundaryTransform Ret Ret')
    (kind : BoundaryBridgeKind Prog Query Ret' Mem)
    (hValid : BoundaryBridgeValid isPinnedRef M tr kind)
    (prov : BoundaryProvenance noRing0PinnedBoundary tr)
    (hProv : BoundaryProvenanceValid prov)
    (guestLedger : AssuranceLedger)
    (hGuestGaps :
      ∀ g, g ∈ intrinsicModelGaps M → g ∈ guestLedger.effectiveGaps) :
    let out :=
      withAttributedBoundaryLedger isPinnedRef M tr kind hValid prov hProv
        guestLedger hGuestGaps
    (∃ coneSha256,
      coneSha256 ≠ "" ∧
      { kind := .boundaryAdapter,
        adapterId := tr.adapterId,
        coneSha256 := coneSha256 } ∈ out.effectivePlugins) ∧
    classifyAssurance out ≠ .coreVerified := by
  intro out
  cases prov with
  | ring0Pinned hPin => exact False.elim hPin
  | callerAdapter adapterId coneSha256 =>
    have hId : adapterId = tr.adapterId := hProv.1
    have hSha : coneSha256 ≠ "" := hProv.2
    have hMem :
        { kind := .boundaryAdapter,
          adapterId := tr.adapterId,
          coneSha256 := coneSha256 } ∈ out.effectivePlugins := by
      dsimp only [out, withAttributedBoundaryLedger, boundaryProvenancePlugins]
      rw [← hId]
      exact mem_append_right _ (List.Mem.head _)
    exact ⟨⟨coneSha256, hSha, hMem⟩,
      extAssumption_prevents_coreVerified out hMem⟩

/-- Closed default Ring-0 `SimConv` pinning predicate (`fun _ => False`),
reflecting that `Trusted.Framework.Link` currently pins zero `SimConv` instances
in Ring 0 (`MirProfileV1` and `MirProfileV2` set
`bodyIsExternal := fun _ => false`). Any future Pass-1 linking root in
`Trusted.*` must explicitly pin its vetted `SimConv` predicate in the root
theorem statement; outside such a root, `SimProvenance.ring0Pinned` is
uninhabited and every caller-supplied `SimConv` must use `.callerAdapter`,
recording a `.simAdapter` `ExtAssumption` that blocks `.coreVerified`. -/
@[expose] def noRing0PinnedSim
    {SigA QA RA MA SigB QB RB MB Frame : Type} :
    SimConv SigA QA RA MA SigB QB RB MB Frame → Prop :=
  fun _ => False

/-- Provenance of a cross-language `SimConv`, indexed by an explicit root
pinning predicate `isPinnedSim` so `.ring0Pinned` requires a kernel proof
witness `hPinned : isPinnedSim sim` (making `.ring0Pinned` unconstructible under
`noRing0PinnedSim`) while caller-supplied simulation adapters replace
`.assumedExternalCallee` with an explicit `.simAdapter` entry in
`effectivePlugins`. -/
inductive SimProvenance
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    (isPinnedSim : SimConv SigA QA RA MA SigB QB RB MB Frame → Prop)
    (sim : SimConv SigA QA RA MA SigB QB RB MB Frame) where
  | ring0Pinned (hPinned : isPinnedSim sim)
  | callerAdapter (adapterId : String) (coneSha256 : String)

/-- Extension-plugin residue contributed by `SimProvenance`. -/
@[expose] def simProvenancePlugins
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    {isPinnedSim : SimConv SigA QA RA MA SigB QB RB MB Frame → Prop}
    {sim : SimConv SigA QA RA MA SigB QB RB MB Frame} :
    SimProvenance isPinnedSim sim → List ExtAssumption
  | .ring0Pinned _ => []
  | .callerAdapter adapterId coneSha256 =>
    [{ kind := .simAdapter, adapterId := adapterId, coneSha256 := coneSha256 }]

/-- Pinning, non-emptiness, and `convId`-binding invariant for `SimProvenance`.
-/
@[expose] def SimProvenanceValid
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    {isPinnedSim : SimConv SigA QA RA MA SigB QB RB MB Frame → Prop}
    {sim : SimConv SigA QA RA MA SigB QB RB MB Frame} :
    SimProvenance isPinnedSim sim → Prop
  | .ring0Pinned _ => isPinnedSim sim
  | .callerAdapter adapterId coneSha256 =>
    adapterId = sim.convId ∧ coneSha256 ≠ ""

/-- Transform caller and callee `AssuranceLedger`s across a discharged external
stub `sym` under simulation convention `sim` with validated provenance `prov`.
-/
@[expose] noncomputable def withAttributedSimAdapter
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    {isPinnedSim : SimConv SigA QA RA MA SigB QB RB MB Frame → Prop}
    (sym : String)
    (sim : SimConv SigA QA RA MA SigB QB RB MB Frame)
    (prov : SimProvenance isPinnedSim sim)
    (_hProv : SimProvenanceValid prov)
    (callerLedger calleeLedger : AssuranceLedger) : AssuranceLedger where
  taintedRun := callerLedger.taintedRun || calleeLedger.taintedRun
  effectiveGaps :=
    eraseDischargedStubGap sym callerLedger.effectiveGaps ++
      calleeLedger.effectiveGaps ++ sim.disclosedGaps
  effectivePlugins :=
    callerLedger.effectivePlugins ++ calleeLedger.effectivePlugins ++
      simProvenancePlugins prov

/-- Full conservation-enforcing cross-language link obligation parameterized by
explicit root `SimConv`-pinning predicate `isPinnedSim`, uniting:
1. `Trusted.Framework.CrossLangLinkedTheorem` (enforcing both envelopes,
   `refsA = []`, `existsWitness ∉ shapesA`, non-colliding `sim.convId`,
   `sim.grade` and `MB.oracleGrade` claim-shape licensing, `MB.claimShapeGaps`
   disclosure, no model-forced `stub.identity` gap, constructive stub
   non-vacuity, no callee self-assumption, and demonic safety-only + behavioral
   `StubDischargedByVerifiedCallee`);
2. `ModelTotal MB` (so the witnessed callee body satisfies `AdmittedTotalBody`
   and cannot vacuously discharge stubs via missing transitions); and
3. Validated `prov : SimProvenance isPinnedSim sim`
   (`hProv : SimProvenanceValid prov`) + `withAttributedSimAdapter` ledger
   accounting. Outside a `Trusted.*` linking root, instantiate
   `isPinnedSim := noRing0PinnedSim`. -/
@[expose] def AttributedSimLinkTheorem
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    (isPinnedSim : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame → Prop)
    (MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem)
    (progA : ProgA)
    (entriesA : List (VerifiedEntry SigA QA RA MA_Mem))
    (stubsA : List (AssumedStub SigA QA RA MA_Mem))
    (refsA : List (RefutationEntry SigA QA))
    (shapesA : List ClaimShape)
    (callerLedger : AssuranceLedger)
    (MB : ExecutionModel ProgB BodyB SigB QB RB MB_Mem)
    (progB : ProgB)
    (entriesB : List (VerifiedEntry SigB QB RB MB_Mem))
    (stubsB : List (AssumedStub SigB QB RB MB_Mem))
    (refsB : List (RefutationEntry SigB QB))
    (shapesB : List ClaimShape)
    (calleeLedger : AssuranceLedger)
    (sim : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame)
    (prov : SimProvenance isPinnedSim sim)
    (stub : AssumedStub SigA QA RA MA_Mem)
    (calleeEntry : VerifiedEntry SigB QB RB MB_Mem)
    (outLedger : AssuranceLedger) : Prop :=
  ModelTotal MB ∧
  ∃ (hProv : SimProvenanceValid prov),
    CrossLangLinkedTheorem
      MA progA entriesA stubsA refsA shapesA callerLedger.effectiveGaps
      MB progB entriesB stubsB refsB shapesB calleeLedger.effectiveGaps
      sim stub calleeEntry outLedger.effectiveGaps ∧
    outLedger =
      withAttributedSimAdapter stub.identity sim prov hProv callerLedger
        calleeLedger

private theorem eraseDischargedStubGap_not_mem_local (sym : String) :
    ∀ (gaps : List DisclosedGap),
      ¬ (DisclosedGap.assumedExternalCallee sym ∈
          eraseDischargedStubGap sym gaps)
  | [] => fun h => by cases h
  | g :: rest => by
    intro hMem
    cases g with
    | assumedExternalCallee id =>
      dsimp only [eraseDischargedStubGap] at hMem
      cases hEq : (id == sym) with
      | true =>
        rw [hEq] at hMem
        exact eraseDischargedStubGap_not_mem_local sym rest hMem
      | false =>
        rw [hEq] at hMem
        cases hMem with
        | head _ =>
          rw [beq_self_eq_true sym] at hEq
          cases hEq
        | tail _ hTl =>
          exact eraseDischargedStubGap_not_mem_local sym rest hTl
    | unbridgedSemantics _
    | callerRawPtrAliasing _
    | callerMemoryThreadIsolation _
    | configuredReferenceScope _
    | waivedInhabitation _
    | selectedUnitScope
    | rawLegacySpec
    | unverifiedDownstream _ =>
      dsimp only [eraseDischargedStubGap] at hMem
      cases hMem with
      | tail _ hTl =>
        exact eraseDischargedStubGap_not_mem_local sym rest hTl

private theorem eraseDischargedStubGap_preserves_other_local (sym : String)
    (g : DisclosedGap) (hNe : g ≠ .assumedExternalCallee sym) :
    ∀ (gaps : List DisclosedGap),
      g ∈ gaps → g ∈ eraseDischargedStubGap sym gaps
  | [], hMem => by cases hMem
  | x :: rest, hMem => by
    cases hMem with
    | head _ =>
      cases g with
      | assumedExternalCallee id =>
        dsimp only [eraseDischargedStubGap]
        cases hEq : (id == sym) with
        | true =>
          have hId : id = sym := eq_of_beq hEq
          subst hId
          exact False.elim (hNe rfl)
        | false => exact List.Mem.head _
      | unbridgedSemantics _
      | callerRawPtrAliasing _
      | callerMemoryThreadIsolation _
      | configuredReferenceScope _
      | waivedInhabitation _
      | selectedUnitScope
      | rawLegacySpec
      | unverifiedDownstream _ =>
        dsimp only [eraseDischargedStubGap]
        exact List.Mem.head _
    | tail _ hTl =>
      have hRec := eraseDischargedStubGap_preserves_other_local sym g hNe rest
        hTl
      cases x with
      | assumedExternalCallee id =>
        dsimp only [eraseDischargedStubGap]
        cases id == sym with
        | true  => exact hRec
        | false => exact List.Mem.tail _ hRec
      | unbridgedSemantics _
      | callerRawPtrAliasing _
      | callerMemoryThreadIsolation _
      | configuredReferenceScope _
      | waivedInhabitation _
      | selectedUnitScope
      | rawLegacySpec
      | unverifiedDownstream _ =>
        dsimp only [eraseDischargedStubGap]
        exact List.Mem.tail _ hRec

private theorem not_assumedCallee_in_simDisclosedGaps
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    (sim : SimConv SigA QA RA MA SigB QB RB MB Frame) (sym : String) :
    ¬ (DisclosedGap.assumedExternalCallee sym ∈ sim.disclosedGaps) := by
  unfold SimConv.disclosedGaps
  cases sim.grade with
  | unbridged _ =>
    intro hMem
    cases hMem with
    | tail _ hNil => cases hNil
  | forwardSim _ =>
    intro hMem
    cases hMem
  | biFaultEquiv _ =>
    intro hMem
    cases hMem

/-- Monotone gap and plugin conservation across `AttributedSimLinkTheorem`:
`.assumedExternalCallee stub.identity` is removed from
`outLedger.effectiveGaps`, while every non-discharged caller gap, every callee
gap, every `sim.disclosedGaps` entry, and every caller and callee
`ExtAssumption` is preserved. -/
theorem attributedSimLink_conserves_ledger
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {isPinnedSim : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame → Prop}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {entriesA : List (VerifiedEntry SigA QA RA MA_Mem)}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)} {shapesA : List ClaimShape}
    {callerLedger : AssuranceLedger}
    {MB : ExecutionModel ProgB BodyB SigB QB RB MB_Mem} {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB RB MB_Mem)}
    {refsB : List (RefutationEntry SigB QB)} {shapesB : List ClaimShape}
    {calleeLedger : AssuranceLedger}
    {sim : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {prov : SimProvenance isPinnedSim sim}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {outLedger : AssuranceLedger}
    (hLink : AttributedSimLinkTheorem isPinnedSim
      MA progA entriesA stubsA refsA shapesA callerLedger
      MB progB entriesB stubsB refsB shapesB calleeLedger
      sim prov stub calleeEntry outLedger) :
    ¬ (DisclosedGap.assumedExternalCallee stub.identity ∈
        outLedger.effectiveGaps) ∧
    (∀ g, g ∈ callerLedger.effectiveGaps →
      g ≠ .assumedExternalCallee stub.identity →
      g ∈ outLedger.effectiveGaps) ∧
    (∀ g, g ∈ calleeLedger.effectiveGaps → g ∈ outLedger.effectiveGaps) ∧
    (∀ g, g ∈ sim.disclosedGaps → g ∈ outLedger.effectiveGaps) ∧
    (∀ p, p ∈ callerLedger.effectivePlugins → p ∈ outLedger.effectivePlugins) ∧
    (∀ p, p ∈ calleeLedger.effectivePlugins →
      p ∈ outLedger.effectivePlugins) := by
  have ⟨_, hCross, hOutEq⟩ := hLink.2
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNoGapB, hWit, _⟩ := hCross
  have ⟨_, _, _, _, _, _, _, _, _, hDisch⟩ := hWit
  have hIdEq : stub.identity = calleeEntry.identity := hDisch.1
  rw [hOutEq]
  dsimp only [withAttributedSimAdapter]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply not_mem_append
    · apply not_mem_append
      · exact eraseDischargedStubGap_not_mem_local stub.identity
          callerLedger.effectiveGaps
      · rw [hIdEq]
        exact hNoGapB
    · exact not_assumedCallee_in_simDisclosedGaps sim stub.identity
  · intro g hIn hNe
    exact mem_append_left (mem_append_left
      (eraseDischargedStubGap_preserves_other_local stub.identity g hNe
        callerLedger.effectiveGaps hIn))
  · intro g hIn
    exact mem_append_left (mem_append_right _ hIn)
  · intro g hIn
    exact mem_append_right _ hIn
  · intro p hIn
    exact mem_append_left (mem_append_left hIn)
  · intro p hIn
    exact mem_append_left (mem_append_right _ hIn)

/-- Every `withAttributedSimAdapter` under `.callerAdapter adapterId coneSha256`
records `{ kind := .simAdapter, adapterId, coneSha256 }` in
`out.effectivePlugins` and NEVER classifies as `.coreVerified`, even when `sim`
is a degenerate caller-chosen relation. -/
theorem withAttributedSimAdapter_callerAdapter_blocks_coreVerified
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    {isPinnedSim : SimConv SigA QA RA MA SigB QB RB MB Frame → Prop}
    (sym : String)
    (sim : SimConv SigA QA RA MA SigB QB RB MB Frame)
    (adapterId coneSha256 : String)
    (hProv :
      SimProvenanceValid (isPinnedSim := isPinnedSim) (sim := sim)
        (.callerAdapter adapterId coneSha256))
    (callerLedger calleeLedger : AssuranceLedger) :
    let out :=
      withAttributedSimAdapter sym sim (.callerAdapter adapterId coneSha256)
        hProv callerLedger calleeLedger
    { kind := .simAdapter,
      adapterId := adapterId,
      coneSha256 := coneSha256 } ∈ out.effectivePlugins ∧
    classifyAssurance out ≠ .coreVerified := by
  intro out
  have hMem :
      { kind := .simAdapter,
        adapterId := adapterId,
        coneSha256 := coneSha256 } ∈ out.effectivePlugins :=
    mem_append_right _ (List.Mem.head _)
  exact ⟨hMem, extAssumption_prevents_coreVerified out hMem⟩

/-- Universal unpinned conservation theorem: under `noRing0PinnedSim`,
**every** valid `prov : SimProvenance noRing0PinnedSim sim` (without assuming
the caller volunteered `.callerAdapter`) records a non-empty `.simAdapter`
`ExtAssumption` for `sim.convId` and NEVER classifies as `.coreVerified`. -/
theorem unpinned_simLink_blocks_coreVerified
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {entriesA : List (VerifiedEntry SigA QA RA MA_Mem)}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)} {shapesA : List ClaimShape}
    {callerLedger : AssuranceLedger}
    {MB : ExecutionModel ProgB BodyB SigB QB RB MB_Mem} {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB RB MB_Mem)}
    {refsB : List (RefutationEntry SigB QB)} {shapesB : List ClaimShape}
    {calleeLedger : AssuranceLedger}
    {sim : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {prov : SimProvenance noRing0PinnedSim sim}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {outLedger : AssuranceLedger}
    (hLink : AttributedSimLinkTheorem noRing0PinnedSim
      MA progA entriesA stubsA refsA shapesA callerLedger
      MB progB entriesB stubsB refsB shapesB calleeLedger
      sim prov stub calleeEntry outLedger) :
    (∃ coneSha256,
      coneSha256 ≠ "" ∧
      { kind := .simAdapter,
        adapterId := sim.convId,
        coneSha256 := coneSha256 } ∈ outLedger.effectivePlugins) ∧
    classifyAssurance outLedger ≠ .coreVerified := by
  have ⟨hProv, _, hOutEq⟩ := hLink.2
  cases prov with
  | ring0Pinned hPin => exact False.elim hPin
  | callerAdapter adapterId coneSha256 =>
    have hId : adapterId = sim.convId := hProv.1
    have hSha : coneSha256 ≠ "" := hProv.2
    have hMem :
        { kind := .simAdapter,
          adapterId := sim.convId,
          coneSha256 := coneSha256 } ∈ outLedger.effectivePlugins := by
      rw [hOutEq]
      dsimp only [withAttributedSimAdapter, simProvenancePlugins]
      rw [← hId]
      exact mem_append_right _ (List.Mem.head _)
    exact ⟨⟨coneSha256, hSha, hMem⟩,
      extAssumption_prevents_coreVerified outLedger hMem⟩

/-- Conversely, when a root theorem explicitly pins `isPinnedSim` and provides
`hPinned : isPinnedSim sim`, `withAttributedSimAdapter` under
`.ring0Pinned hPinned` adds zero `ExtAssumption` entries and classifies as
`.coreVerified` iff both input ledgers are untainted with
`effectivePlugins = []` and the merged `effectiveGaps` has no remaining boundary
gap. -/
theorem withAttributedSimAdapter_ring0Pinned_coreVerified_iff
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    {isPinnedSim : SimConv SigA QA RA MA SigB QB RB MB Frame → Prop}
    (sym : String)
    (sim : SimConv SigA QA RA MA SigB QB RB MB Frame)
    (hPinned : isPinnedSim sim)
    (callerLedger calleeLedger : AssuranceLedger) :
    let out :=
      withAttributedSimAdapter sym sim (.ring0Pinned hPinned) hPinned
        callerLedger calleeLedger
    classifyAssurance out = .coreVerified ↔
      callerLedger.taintedRun = false ∧
      calleeLedger.taintedRun = false ∧
      hasBoundaryGap out.effectiveGaps = false ∧
      callerLedger.effectivePlugins = [] ∧
      calleeLedger.effectivePlugins = [] := by
  intro out
  refine Iff.trans (classifyAssurance_eq_coreVerified_iff out) ?_
  dsimp only [out, withAttributedSimAdapter, simProvenancePlugins]
  rw [List.append_nil]
  refine ⟨?_, ?_⟩
  · intro ⟨hT, hB, hP⟩
    have hT1 : callerLedger.taintedRun = false := by
      cases hC : callerLedger.taintedRun with
      | false => rfl
      | true => rw [hC] at hT; cases hT
    have hT2 : calleeLedger.taintedRun = false := by
      rw [hT1] at hT
      exact hT
    have hP1 : callerLedger.effectivePlugins = [] := by
      cases hLP : callerLedger.effectivePlugins with
      | nil => rfl
      | cons _ _ => rw [hLP] at hP; cases hP
    have hP2 : calleeLedger.effectivePlugins = [] := by
      rw [hP1] at hP
      exact hP
    exact ⟨hT1, hT2, hB, hP1, hP2⟩
  · intro ⟨hT1, hT2, hB, hP1, hP2⟩
    rw [hT1, hT2, hP1, hP2]
    exact ⟨rfl, hB, rfl⟩

/-- Every `AttributedSimLinkTheorem` witnesses an `AdmittedTotalBody` for the
callee and backs the caller stub with genuine non-stuck callee executions. -/
theorem attributedSimLink_witnesses_admittedTotal_callee
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    {isPinnedSim : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame → Prop}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {entriesA : List (VerifiedEntry SigA QA RA MA_Mem)}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)} {shapesA : List ClaimShape}
    {callerLedger : AssuranceLedger}
    {MB : ExecutionModel ProgB BodyB SigB QB RB MB_Mem} {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB RB MB_Mem)}
    {refsB : List (RefutationEntry SigB QB)} {shapesB : List ClaimShape}
    {calleeLedger : AssuranceLedger}
    {sim : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame}
    {prov : SimProvenance isPinnedSim sim}
    {stub : AssumedStub SigA QA RA MA_Mem}
    {calleeEntry : VerifiedEntry SigB QB RB MB_Mem}
    {outLedger : AssuranceLedger}
    (hLink : AttributedSimLinkTheorem isPinnedSim
      MA progA entriesA stubsA refsA shapesA callerLedger
      MB progB entriesB stubsB refsB shapesB calleeLedger
      sim prov stub calleeEntry outLedger) :
    ∃ (stubDefId : Nat) (stubBody : BodyA)
      (calleeDefId : Nat) (calleeBody : BodyB),
      MA.bodyAt progA stubDefId = some stubBody ∧
      BodySatisfiesStub MA callerLedger.effectiveGaps stubBody stub ∧
      AdmittedTotalBody MB progB calleeDefId calleeBody ∧
      BodySatisfiesEntry MB progB calleeDefId calleeLedger.effectiveGaps
        calleeBody calleeEntry ∧
      StubRealizable MB calleeBody calleeEntry.contract := by
  have hTotB := hLink.1
  have ⟨_, hCross, _⟩ := hLink.2
  have hEnvB := hCross.2.1
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hWit, _⟩ := hCross
  have ⟨stubDefId, stubBody, calleeDefId, calleeBody,
        hAtA, hAtB, hStubA, _, hSatB, _⟩ := hWit
  have hAdmB : AdmittedTotalBody MB progB calleeDefId calleeBody :=
    admittedTotalBody_of_envelopeCommonValid hTotB hEnvB.1 hAtB hSatB.1
  exact ⟨stubDefId, stubBody, calleeDefId, calleeBody, hAtA, hStubA, hAdmB,
    hSatB, admittedTotalBody_realizes_entry hAdmB hSatB⟩

/-- Anti-vacuity theorem: `AttributedSimLinkTheorem` rejects any callee entry
carrying `impossibleTotalContract` whenever the caller stub's `entryDom` and
`effectiveSafetyPre` admit at least one input `qa0`. -/
theorem attributedSimLink_blocks_impossible_callee
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem Frame : Type}
    (isPinnedSim : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame → Prop)
    (MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem) (progA : ProgA)
    (entriesA : List (VerifiedEntry SigA QA RA MA_Mem))
    (stubsA : List (AssumedStub SigA QA RA MA_Mem))
    (refsA : List (RefutationEntry SigA QA)) (shapesA : List ClaimShape)
    (callerLedger : AssuranceLedger)
    (MB : ExecutionModel ProgB BodyB SigB QB RB MB_Mem) (progB : ProgB)
    (entriesB : List (VerifiedEntry SigB QB RB MB_Mem))
    (stubsB : List (AssumedStub SigB QB RB MB_Mem))
    (refsB : List (RefutationEntry SigB QB)) (shapesB : List ClaimShape)
    (calleeLedger : AssuranceLedger)
    (sim : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem Frame)
    (prov : SimProvenance isPinnedSim sim)
    (stub : AssumedStub SigA QA RA MA_Mem)
    (calleeEntry : VerifiedEntry SigB QB RB MB_Mem)
    (outLedger : AssuranceLedger)
    (hImp : calleeEntry.contract = impossibleTotalContract QB RB MB_Mem)
    (hInhA : ∀ stubDefId stubBody,
      MA.bodyAt progA stubDefId = some stubBody →
      MA.bodyIdentity stubBody = stub.identity →
      ∃ qa0, MA.entryDom stubBody qa0 ∧
        stub.contract.effectiveSafetyPre (MA.bodyIsUnsafe stubBody) qa0) :
    ¬ AttributedSimLinkTheorem isPinnedSim
        MA progA entriesA stubsA refsA shapesA callerLedger
        MB progB entriesB stubsB refsB shapesB calleeLedger
        sim prov stub calleeEntry outLedger := by
  intro hLink
  have hTotB := hLink.1
  have ⟨_, hCross, _⟩ := hLink.2
  have hEnvB := hCross.2.1
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hWit, _⟩ := hCross
  have ⟨stubDefId, stubBody, calleeDefId, calleeBody,
        hAtA, hAtB, hStubA, _, hSatB, hDisch⟩ := hWit
  have hAdmB :=
    admittedTotalBody_of_envelopeCommonValid hTotB hEnvB.1 hAtB hSatB.1
  have ⟨qa0, hDomA, hSafeA⟩ := hInhA stubDefId stubBody hAtA hStubA.2.1
  have ⟨⟨frame, qb0, hRelQ⟩, hStep⟩ := hDisch.2.2.2 qa0 hDomA hSafeA
  have hDomB := (hStep frame qb0 hRelQ).1
  exact admittedTotalBody_blocks_impossible_entry hAdmB hDomB hImp hSatB

/-- Compositional 2-hop (`3`-node) cross-language link obligation
(`MA -> MB -> MC`) parameterized by explicit root pinning predicates
`isPinnedAB` and `isPinnedBC`:
1. Discharges Hop 2 (`MB -> MC`) via `AttributedSimLinkTheorem isPinnedBC` from
   `ledgerB` and `ledgerC` into `ledgerBC` (witnessing `AdmittedTotalBody` on
   `MC`);
2. Discharges Hop 1 (`MA -> MB`) via `AttributedSimLinkTheorem isPinnedAB`
   against `MB`'s un-linked `ledgerB` (witnessing `AdmittedTotalBody` on `MB`);
3. Propagates caller claim shapes into Hop 2
   (`∀ cs, cs ∈ shapesA → cs ∈ shapesB`) so `simBC.grade` and `MC.oracleGrade`
   license every shape in `shapesA` and `MC.claimShapeGaps` are disclosed
   (forbidding `.subsetHyper` laundering across an `.unbridged` Hop-2
   convention or leaf model);
4. Enforces acyclic stub distinctness (`stubAB.identity ≠ stubBC.identity`) and
   verifies `ledgerBC` does not re-introduce
   `.assumedExternalCallee stubAB.identity`; and
5. Computes `outLedger` via `withAttributedSimAdapter stubAB.identity simAB`
   over `provAB`, `ledgerA`, and `ledgerBC`. -/
@[expose] def AttributedTwoHopLinkTheorem
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem FrameAB : Type}
    {ProgC BodyC SigC QC RC MC_Mem FrameBC : Type}
    (isPinnedAB : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem FrameAB → Prop)
    (isPinnedBC : SimConv SigB QB RB MB_Mem SigC QC RC MC_Mem FrameBC → Prop)
    (MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem) (progA : ProgA)
    (entriesA : List (VerifiedEntry SigA QA RA MA_Mem))
    (stubsA : List (AssumedStub SigA QA RA MA_Mem))
    (refsA : List (RefutationEntry SigA QA)) (shapesA : List ClaimShape)
    (ledgerA : AssuranceLedger)
    (MB : ExecutionModel ProgB BodyB SigB QB RB MB_Mem) (progB : ProgB)
    (entriesB : List (VerifiedEntry SigB QB RB MB_Mem))
    (stubsB : List (AssumedStub SigB QB RB MB_Mem))
    (refsB : List (RefutationEntry SigB QB)) (shapesB : List ClaimShape)
    (ledgerB : AssuranceLedger)
    (MC : ExecutionModel ProgC BodyC SigC QC RC MC_Mem) (progC : ProgC)
    (entriesC : List (VerifiedEntry SigC QC RC MC_Mem))
    (stubsC : List (AssumedStub SigC QC RC MC_Mem))
    (refsC : List (RefutationEntry SigC QC)) (shapesC : List ClaimShape)
    (ledgerC : AssuranceLedger)
    (simAB : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem FrameAB)
    (provAB : SimProvenance isPinnedAB simAB)
    (stubAB : AssumedStub SigA QA RA MA_Mem)
    (entryB : VerifiedEntry SigB QB RB MB_Mem)
    (simBC : SimConv SigB QB RB MB_Mem SigC QC RC MC_Mem FrameBC)
    (provBC : SimProvenance isPinnedBC simBC)
    (stubBC : AssumedStub SigB QB RB MB_Mem)
    (entryC : VerifiedEntry SigC QC RC MC_Mem)
    (ledgerABRaw ledgerBC outLedger : AssuranceLedger) : Prop :=
  AttributedSimLinkTheorem isPinnedAB
    MA progA entriesA stubsA refsA shapesA ledgerA
    MB progB entriesB stubsB refsB shapesB ledgerB
    simAB provAB stubAB entryB ledgerABRaw ∧
  AttributedSimLinkTheorem isPinnedBC
    MB progB entriesB stubsB refsB shapesB ledgerB
    MC progC entriesC stubsC refsC shapesC ledgerC
    simBC provBC stubBC entryC ledgerBC ∧
  (∀ cs, cs ∈ shapesA → cs ∈ shapesB) ∧
  stubAB.identity ≠ stubBC.identity ∧
  ¬ (DisclosedGap.assumedExternalCallee stubAB.identity ∈
      ledgerBC.effectiveGaps) ∧
  ∃ (hProvAB : SimProvenanceValid provAB),
    outLedger =
      withAttributedSimAdapter stubAB.identity simAB provAB hProvAB ledgerA
        ledgerBC

private theorem eraseDischargedStubGap_sub (sym : String) (g : DisclosedGap) :
    ∀ (xs : List DisclosedGap),
      g ∈ eraseDischargedStubGap sym xs → g ∈ xs
  | [], h => by cases h
  | x :: tl, h => by
    cases x with
    | assumedExternalCallee id =>
      dsimp only [eraseDischargedStubGap] at h
      cases hEq : (id == sym) with
      | true =>
        rw [hEq] at h
        exact List.Mem.tail _ (eraseDischargedStubGap_sub sym g tl h)
      | false =>
        rw [hEq] at h
        cases h with
        | head _ => exact List.Mem.head _
        | tail _ hT =>
          exact List.Mem.tail _ (eraseDischargedStubGap_sub sym g tl hT)
    | unbridgedSemantics _
    | callerRawPtrAliasing _
    | callerMemoryThreadIsolation _
    | configuredReferenceScope _
    | waivedInhabitation _
    | selectedUnitScope
    | rawLegacySpec
    | unverifiedDownstream _ =>
      dsimp only [eraseDischargedStubGap] at h
      cases h with
      | head _ => exact List.Mem.head _
      | tail _ hT =>
        exact List.Mem.tail _ (eraseDischargedStubGap_sub sym g tl hT)

/-- End-to-end 2-hop conservation theorem across `MA -> MB -> MC`:
1. Both `MB` and `MC` carry verified `AdmittedTotalBody` witnesses;
2. Both `.assumedExternalCallee stubAB.identity` and
   `.assumedExternalCallee stubBC.identity` are absent from
   `outLedger.effectiveGaps` (when `stubBC` is not also an undischarged caller
   gap in `ledgerA`);
3. Every non-discharged gap from `ledgerA`, `ledgerB`, `ledgerC`, `simAB`, and
   `simBC` is conserved in `outLedger.effectiveGaps`; and
4. Every `ExtAssumption` from `ledgerA`, `ledgerB`, `ledgerC`, `provAB`, and
   `provBC` is conserved in `outLedger.effectivePlugins` (so a `.callerAdapter`
   on either hop blocks `.coreVerified`). -/
theorem attributedTwoHopLink_conserves_ledger
    {ProgA BodyA SigA QA RA MA_Mem : Type}
    {ProgB BodyB SigB QB RB MB_Mem FrameAB : Type}
    {ProgC BodyC SigC QC RC MC_Mem FrameBC : Type}
    {isPinnedAB : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem FrameAB → Prop}
    {isPinnedBC : SimConv SigB QB RB MB_Mem SigC QC RC MC_Mem FrameBC → Prop}
    {MA : ExecutionModel ProgA BodyA SigA QA RA MA_Mem} {progA : ProgA}
    {entriesA : List (VerifiedEntry SigA QA RA MA_Mem)}
    {stubsA : List (AssumedStub SigA QA RA MA_Mem)}
    {refsA : List (RefutationEntry SigA QA)} {shapesA : List ClaimShape}
    {ledgerA : AssuranceLedger}
    {MB : ExecutionModel ProgB BodyB SigB QB RB MB_Mem} {progB : ProgB}
    {entriesB : List (VerifiedEntry SigB QB RB MB_Mem)}
    {stubsB : List (AssumedStub SigB QB RB MB_Mem)}
    {refsB : List (RefutationEntry SigB QB)} {shapesB : List ClaimShape}
    {ledgerB : AssuranceLedger}
    {MC : ExecutionModel ProgC BodyC SigC QC RC MC_Mem} {progC : ProgC}
    {entriesC : List (VerifiedEntry SigC QC RC MC_Mem)}
    {stubsC : List (AssumedStub SigC QC RC MC_Mem)}
    {refsC : List (RefutationEntry SigC QC)} {shapesC : List ClaimShape}
    {ledgerC : AssuranceLedger}
    {simAB : SimConv SigA QA RA MA_Mem SigB QB RB MB_Mem FrameAB}
    {provAB : SimProvenance isPinnedAB simAB}
    {stubAB : AssumedStub SigA QA RA MA_Mem}
    {entryB : VerifiedEntry SigB QB RB MB_Mem}
    {simBC : SimConv SigB QB RB MB_Mem SigC QC RC MC_Mem FrameBC}
    {provBC : SimProvenance isPinnedBC simBC}
    {stubBC : AssumedStub SigB QB RB MB_Mem}
    {entryC : VerifiedEntry SigC QC RC MC_Mem}
    {ledgerABRaw ledgerBC outLedger : AssuranceLedger}
    (hTwo : AttributedTwoHopLinkTheorem isPinnedAB isPinnedBC
      MA progA entriesA stubsA refsA shapesA ledgerA
      MB progB entriesB stubsB refsB shapesB ledgerB
      MC progC entriesC stubsC refsC shapesC ledgerC
      simAB provAB stubAB entryB
      simBC provBC stubBC entryC
      ledgerABRaw ledgerBC outLedger)
    (hNoStubBCInA :
      ¬ (DisclosedGap.assumedExternalCallee stubBC.identity ∈
          ledgerA.effectiveGaps)) :
    (∃ defB bodyB, AdmittedTotalBody MB progB defB bodyB) ∧
    (∃ defC bodyC, AdmittedTotalBody MC progC defC bodyC) ∧
    ¬ (DisclosedGap.assumedExternalCallee stubAB.identity ∈
        outLedger.effectiveGaps) ∧
    ¬ (DisclosedGap.assumedExternalCallee stubBC.identity ∈
        outLedger.effectiveGaps) ∧
    (∀ g, g ∈ ledgerA.effectiveGaps →
      g ≠ .assumedExternalCallee stubAB.identity →
      g ∈ outLedger.effectiveGaps) ∧
    (∀ g, g ∈ ledgerB.effectiveGaps →
      g ≠ .assumedExternalCallee stubBC.identity →
      g ∈ outLedger.effectiveGaps) ∧
    (∀ g, g ∈ ledgerC.effectiveGaps → g ∈ outLedger.effectiveGaps) ∧
    (∀ p, p ∈ simProvenancePlugins provAB → p ∈ outLedger.effectivePlugins) ∧
    (∀ p, p ∈ simProvenancePlugins provBC → p ∈ outLedger.effectivePlugins) ∧
    (∀ cs, cs ∈ shapesA →
      simAB.grade.licenses cs = true ∧
      MB.oracleGrade.licenses cs = true ∧
      simBC.grade.licenses cs = true ∧
      MC.oracleGrade.licenses cs = true ∧
      (∀ g, g ∈ MC.claimShapeGaps cs → g ∈ outLedger.effectiveGaps)) :=
  by
  have ⟨hAB, hBC, hShapesSub, _, hNoABInBC, ⟨_, hOutEq⟩⟩ := hTwo
  have ⟨_, _, defB, bodyB, _, _, hAdmB, _, _⟩ :=
    attributedSimLink_witnesses_admittedTotal_callee hAB
  have ⟨_, _, defC, bodyC, _, _, hAdmC, _, _⟩ :=
    attributedSimLink_witnesses_admittedTotal_callee hBC
  have hConBC := attributedSimLink_conserves_ledger hBC
  have ⟨_, hCrossAB, _⟩ := hAB.2
  have ⟨_, hCrossBC, hBCEq⟩ := hBC.2
  have ⟨_, _, _, _, _, _, _, _, hSimABLic, hModBLic, _, _, _, _, _, _, _, _⟩ :=
    hCrossAB
  have ⟨_, _, _, _, _, _, _, _, hSimBCLic, hModCLic, _, _, _, _, _, _, _, _⟩ :=
    hCrossBC
  rw [hOutEq]
  dsimp only [withAttributedSimAdapter]
  refine ⟨⟨defB, bodyB, hAdmB⟩, ⟨defC, bodyC, hAdmC⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply not_mem_append
    · apply not_mem_append
      · exact eraseDischargedStubGap_not_mem_local stubAB.identity
          ledgerA.effectiveGaps
      · exact hNoABInBC
    · exact not_assumedCallee_in_simDisclosedGaps simAB stubAB.identity
  · apply not_mem_append
    · apply not_mem_append
      · intro hInErased
        exact hNoStubBCInA
          (eraseDischargedStubGap_sub stubAB.identity _ ledgerA.effectiveGaps
            hInErased)
      · exact hConBC.1
    · exact not_assumedCallee_in_simDisclosedGaps simAB stubBC.identity
  · intro g hIn hNe
    exact mem_append_left (mem_append_left
      (eraseDischargedStubGap_preserves_other_local stubAB.identity g hNe
        ledgerA.effectiveGaps hIn))
  · intro g hIn hNe
    exact mem_append_left (mem_append_right _ (hConBC.2.1 g hIn hNe))
  · intro g hIn
    exact mem_append_left (mem_append_right _ (hConBC.2.2.1 g hIn))
  · intro p hIn
    exact mem_append_right _ hIn
  · intro p hIn
    rw [hBCEq]
    exact mem_append_left (mem_append_right _ (mem_append_right _ hIn))
  · intro cs hCsA
    have hCsB : cs ∈ shapesB := hShapesSub cs hCsA
    have ⟨hMC, hCGaps⟩ := hModCLic cs hCsB
    exact ⟨hSimABLic cs hCsA, (hModBLic cs hCsA).1, hSimBCLic cs hCsB, hMC,
      fun g hg =>
        mem_append_left (mem_append_right _ (hConBC.2.2.1 g (hCGaps g hg)))⟩

/-! ## 4. Call-Site-Bound `InPlaceCertGate` Delta Conservation -/

/-- Bounded Boolean witness gate pinned to operation `(opId, coneSha256)`,
equipped with an injective `(In × Out)` call-site encoder (`encodeCall` +
`encodeCall_inj`), and proving exact agreement `y = extSem x` whenever the
bounded checker accepts `(x, y, w)` on an input satisfying `Pre x`. -/
structure InPlaceCertGate (In Out Wit : Type) (Pre : In → Prop)
    (extSem : In → Out) where
  opId           : String
  coneSha256     : String
  encodeCall     : In × Out → String
  encodeCall_inj : ∀ c1 c2, encodeCall c1 = encodeCall c2 → c1 = c2
  maxWitness     : In → Nat
  wSize          : Wit → Nat
  check          : In → Out → Wit → Bool
  sound          : ∀ x y w, Pre x → wSize w ≤ maxWitness x →
    check x y w = true → y = extSem x

/-- Map `enc` over `xs` via `List.foldr` (`0` `._unsafe_rec`). -/
@[expose] def mapEncodeCalls {α : Type} (enc : α → String)
    (xs : List α) : List String :=
  List.foldr (fun x acc => enc x :: acc) [] xs

private theorem mapEncodeCalls_inj {α : Type} {enc : α → String}
    (hInj : ∀ a b, enc a = enc b → a = b) :
    ∀ {xs ys : List α},
      mapEncodeCalls enc xs = mapEncodeCalls enc ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: xs, b :: ys, h => by
    injection h with hHd hTl
    rw [hInj a b hHd, mapEncodeCalls_inj hInj hTl]

/-- Collision-free serialized digest of a recorded call-site list `calls`. -/
@[expose] def InPlaceCertGate.encodeCalls {In Out Wit : Type}
    {Pre : In → Prop} {extSem : In → Out}
    (g : InPlaceCertGate In Out Wit Pre extSem)
    (calls : List (In × Out)) : String :=
  listTagStr (mapEncodeCalls g.encodeCall calls)

theorem InPlaceCertGate.encodeCalls_inj {In Out Wit : Type}
    {Pre : In → Prop} {extSem : In → Out}
    (g : InPlaceCertGate In Out Wit Pre extSem)
    {calls1 calls2 : List (In × Out)}
    (h : g.encodeCalls calls1 = g.encodeCalls calls2) :
    calls1 = calls2 :=
  mapEncodeCalls_inj g.encodeCall_inj (listTagStr_inj h)

/-- Canonical collision-free adapter identifier framing
`(opId, callBatchId, goalDigest, callsDigest)` so an `.opGate` assumption on a
pinned gate `g` is injectively bound to its operation, batch label, obligation
goal tag `goalDigest`, and exact recorded call list. -/
@[expose] def gateBatchAdapterId
    (opId callBatchId goalDigest callsDigest : String) : String :=
  pairTagStr opId
    (pairTagStr callBatchId (pairTagStr goalDigest callsDigest))

theorem gateBatchAdapterId_inj
    {op1 b1 gd1 cd1 op2 b2 gd2 cd2 : String}
    (h :
      gateBatchAdapterId op1 b1 gd1 cd1 =
        gateBatchAdapterId op2 b2 gd2 cd2) :
    op1 = op2 ∧ b1 = b2 ∧ gd1 = gd2 ∧ cd1 = cd2 := by
  have ⟨hOp, h1⟩ := pairTagStr_inj h
  have ⟨hB, h2⟩ := pairTagStr_inj h1
  have ⟨hGd, hCd⟩ := pairTagStr_inj h2
  exact ⟨hOp, hB, hGd, hCd⟩

/-- Call-list-bound `ExtAssumptionKind.opGate` ledger entry for `g`,
`callBatchId`, obligation goal tag `goalDigest`, and concrete recorded
invocations `calls`. -/
@[expose] def InPlaceCertGate.batchAssumption {In Out Wit : Type}
    {Pre : In → Prop} {extSem : In → Out}
    (g : InPlaceCertGate In Out Wit Pre extSem)
    (callBatchId goalDigest : String)
    (calls : List (In × Out)) : ExtAssumption where
  kind       := .opGate
  adapterId  :=
    gateBatchAdapterId g.opId callBatchId goalDigest (g.encodeCalls calls)
  coneSha256 := g.coneSha256

/-- Anti-spoofing injectivity theorem: two `.opGate` ledger entries on `g`
match if and only if their `callBatchId`, `goalDigest`, and exact `calls` list
are all identical. -/
theorem InPlaceCertGate.batchAssumption_inj {In Out Wit : Type}
    {Pre : In → Prop} {extSem : In → Out}
    (g : InPlaceCertGate In Out Wit Pre extSem)
    {b1 b2 gd1 gd2 : String}
    {calls1 calls2 : List (In × Out)}
    (hEq :
      g.batchAssumption b1 gd1 calls1 =
        g.batchAssumption b2 gd2 calls2) :
    b1 = b2 ∧ gd1 = gd2 ∧ calls1 = calls2 := by
  have hAd := congrArg ExtAssumption.adapterId hEq
  have ⟨_, hB, hGd, hCd⟩ := gateBatchAdapterId_inj hAd
  exact ⟨hB, hGd, g.encodeCalls_inj hCd⟩

/-- Complete bounded acceptance predicate (`wSize w ≤ maxWitness x && check`)
for a single `(x, y, w)` tuple on `InPlaceCertGate`. -/
@[expose] def inPlaceGateBoundedCheck {In Out Wit : Type} {Pre : In → Prop}
    {extSem : In → Out} (g : InPlaceCertGate In Out Wit Pre extSem)
    (cand : In × Out × Wit) : Bool :=
  Nat.ble (g.wSize cand.2.2) (g.maxWitness cand.1) &&
    g.check cand.1 cand.2.1 cand.2.2

/-- Domain-admissibility obligation requiring `Pre x` at every recorded call
site `(x, y) ∈ calls` (`@List.rec`, `0` `._unsafe_rec`). -/
@[expose] def AllCallsPre {In Out : Type} (Pre : In → Prop)
    (calls : List (In × Out)) : Prop :=
  @List.rec (In × Out) (fun _ => Prop)
    True
    (fun call _ ih => Pre call.1 ∧ ih)
    calls

/-- Semantic agreement `y = extSem x` at every recorded call site
`(x, y) ∈ calls` (`@List.rec`, `0` `._unsafe_rec`). -/
@[expose] def AllCallsSound {In Out : Type} (extSem : In → Out)
    (calls : List (In × Out)) : Prop :=
  @List.rec (In × Out) (fun _ => Prop)
    True
    (fun call _ ih => call.2 = extSem call.1 ∧ ih)
    calls

/-- Exact 1-to-1 positional batch checker verifying one bounded witness per
recorded call site in `calls` (`List.foldr`, `0` `._unsafe_rec`, `0`
`_sparseCasesOn`). Returns `false` if `wits.length ≠ calls.length` or if any
recorded call fails `inPlaceGateBoundedCheck`. -/
@[expose] def inPlaceGateCheckCalls {In Out Wit : Type} {Pre : In → Prop}
    {extSem : In → Out} (g : InPlaceCertGate In Out Wit Pre extSem)
    (calls : List (In × Out)) (wits : List Wit) : Bool :=
  List.foldr
    (fun call step ws =>
      match ws with
      | []          => false
      | w :: restWs =>
        inPlaceGateBoundedCheck g (call.1, call.2, w) && step restWs)
    (fun ws =>
      match ws with
      | []     => true
      | _ :: _ => false)
    calls wits

/-- Soundness of `inPlaceGateCheckCalls`: accepting `wits` against `calls`
under `AllCallsPre Pre calls` establishes `y = extSem x` at every recorded
invocation in `calls`. -/
theorem inPlaceGateCheckCalls_sound {In Out Wit : Type} {Pre : In → Prop}
    {extSem : In → Out} (g : InPlaceCertGate In Out Wit Pre extSem) :
    ∀ (calls : List (In × Out)) (wits : List Wit),
      AllCallsPre Pre calls →
      inPlaceGateCheckCalls g calls wits = true →
      AllCallsSound extSem calls
  | [], _, _, _ => True.intro
  | call :: restCalls, ws, hPre, hChk => by
    cases ws with
    | nil => cases hChk
    | cons w restWits =>
      have hHead := bool_and_left hChk
      have hTail := bool_and_right hChk
      exact ⟨g.sound call.1 call.2 w hPre.1
          (Nat.le_of_ble_eq_true (bool_and_left hHead))
          (bool_and_right hHead),
        inPlaceGateCheckCalls_sound g restCalls restWits hPre.2 hTail⟩

/-- Continuation step for `eraseOneExtAssumption`. -/
@[expose] def eraseOneStep (target : ExtAssumption) (hd : ExtAssumption)
    (step : Bool → List ExtAssumption) (erased : Bool) : List ExtAssumption :=
  match erased with
  | true  => hd :: step true
  | false =>
    match ExtAssumption.beq hd target with
    | true  => step true
    | false => hd :: step false

/-- Erase **at most the first** occurrence of `target` from `plugins`
(`List.foldr`, `0` `._unsafe_rec`), preserving any duplicate `.opGate`
assumptions contributed by other obligations or linked modules. -/
@[expose] def eraseOneExtAssumption (target : ExtAssumption)
    (plugins : List ExtAssumption) : List ExtAssumption :=
  List.foldr (eraseOneStep target) (fun _ => []) plugins false

private theorem eraseOneFold_true (target : ExtAssumption) :
    ∀ (plugins : List ExtAssumption),
      List.foldr (eraseOneStep target) (fun _ => []) plugins true = plugins
  | [] => rfl
  | hd :: tl =>
    congrArg (List.cons hd) (eraseOneFold_true target tl)

theorem eraseOneExtAssumption_cons (target hd : ExtAssumption)
    (tl : List ExtAssumption) :
    eraseOneExtAssumption target (hd :: tl) =
      match ExtAssumption.beq hd target with
      | true  => tl
      | false => hd :: eraseOneExtAssumption target tl := by
  change eraseOneStep target hd
      (List.foldr (eraseOneStep target) (fun _ => []) tl) false = _
  dsimp only [eraseOneStep]
  cases ExtAssumption.beq hd target with
  | true  => exact eraseOneFold_true target tl
  | false => rfl

theorem eraseOneExtAssumption_preserves_other (target p : ExtAssumption)
    (hNe : p ≠ target) :
    ∀ (plugins : List ExtAssumption),
      p ∈ plugins → p ∈ eraseOneExtAssumption target plugins
  | [], hMem => by cases hMem
  | hd :: tl, hMem => by
    rw [eraseOneExtAssumption_cons]
    cases hMem with
    | head _ =>
      cases hEq : ExtAssumption.beq p target with
      | false => exact List.Mem.head _
      | true => exact False.elim (hNe (extAssumption_eq_of_beq hEq))
    | tail _ hTl =>
      cases ExtAssumption.beq hd target with
      | true  => exact hTl
      | false =>
        exact List.Mem.tail _
          (eraseOneExtAssumption_preserves_other target p hNe tl hTl)

theorem eraseOneExtAssumption_id_of_not_mem (target : ExtAssumption) :
    ∀ (plugins : List ExtAssumption),
      ¬ (target ∈ plugins) →
      eraseOneExtAssumption target plugins = plugins
  | [], _ => rfl
  | hd :: tl, hNotMem => by
    rw [eraseOneExtAssumption_cons]
    cases hEq : ExtAssumption.beq hd target with
    | true =>
      have hSame : hd = target := extAssumption_eq_of_beq hEq
      rw [hSame] at hNotMem
      exact False.elim (hNotMem (List.Mem.head _))
    | false =>
      exact congrArg (List.cons hd)
        (eraseOneExtAssumption_id_of_not_mem target tl
          (fun hTl => hNotMem (List.Mem.tail _ hTl)))

theorem eraseOneExtAssumption_cons_same (target : ExtAssumption)
    (restPlugins : List ExtAssumption) :
    eraseOneExtAssumption target (target :: restPlugins) = restPlugins := by
  rw [eraseOneExtAssumption_cons, extAssumption_beq_refl target]

theorem eraseOneExtAssumption_split (target : ExtAssumption) :
    ∀ (prefixPlugins suffixPlugins : List ExtAssumption),
      ¬ (target ∈ prefixPlugins) →
      eraseOneExtAssumption target (prefixPlugins ++ target :: suffixPlugins) =
        prefixPlugins ++ suffixPlugins
  | [], suffixPlugins, _ =>
    eraseOneExtAssumption_cons_same target suffixPlugins
  | hd :: tl, suffixPlugins, hNoPre => by
    dsimp only [List.cons_append]
    rw [eraseOneExtAssumption_cons]
    cases hEq : ExtAssumption.beq hd target with
    | true =>
      have hSame : hd = target := extAssumption_eq_of_beq hEq
      rw [hSame] at hNoPre
      exact False.elim (hNoPre (List.Mem.head _))
    | false =>
      exact congrArg (List.cons hd)
        (eraseOneExtAssumption_split target tl suffixPlugins
          (fun hTl => hNoPre (List.Mem.tail _ hTl)))

/-- Proof-coupled assurance judgment pairing a proven proposition `Goal` with
its post-discharge `AssuranceLedger`. -/
structure AssuredObligation (Goal : Prop) (ledger : AssuranceLedger) :
    Prop where
  goal_proved : Goal
  untainted   : ledger.taintedRun = false

/-- Closed default Ring-0 `InPlaceCertGate` pinning predicate
(`fun _ => False`), reflecting that Ring 0 (`Trusted.*`) currently pins zero
`InPlaceCertGate` instances. Outside a root specification or theorem that
explicitly pins `isPinnedGate`, `GateProvenance.ring0Pinned` is uninhabited and
every caller-supplied or forged gate must declare `.callerGate`, retaining an
`.opGate` `ExtAssumption` in `effectivePlugins` that blocks `.coreVerified`. -/
@[expose] def noRing0PinnedGate {In Out Wit : Type} {Pre : In → Prop}
    {extSem : In → Out} :
    InPlaceCertGate In Out Wit Pre extSem → Prop :=
  fun _ => False

/-- Provenance of an `InPlaceCertGate`, indexed by an explicit root pinning
predicate `isPinnedGate` so `.ring0Pinned` carries a kernel proof witness
`hPinned : isPinnedGate g` (unconstructible under `noRing0PinnedGate`), while
caller-supplied gates leave all existing `preLedger.effectivePlugins` intact and
append an explicit gate-checker `.opGate` assumption blocking `.coreVerified`.
-/
inductive GateProvenance {In Out Wit : Type} {Pre : In → Prop}
    {extSem : In → Out}
    (isPinnedGate : InPlaceCertGate In Out Wit Pre extSem → Prop)
    (g : InPlaceCertGate In Out Wit Pre extSem) where
  | ring0Pinned (hPinned : isPinnedGate g)
  | callerGate (gateId : String) (coneSha256 : String)

/-- Extension-plugin residue contributed by `GateProvenance`. -/
@[expose] def gateProvenancePlugins {In Out Wit : Type} {Pre : In → Prop}
    {extSem : In → Out}
    {isPinnedGate : InPlaceCertGate In Out Wit Pre extSem → Prop}
    {g : InPlaceCertGate In Out Wit Pre extSem} :
    GateProvenance isPinnedGate g → List ExtAssumption
  | .ring0Pinned _ => []
  | .callerGate gateId coneSha256 =>
    [{ kind := .opGate, adapterId := gateId, coneSha256 := coneSha256 }]

/-- Post-discharge `effectivePlugins` computation gated on `GateProvenance`:
erases at most one occurrence of `asm` **only** when `prov` carries a
`.ring0Pinned` witness, and otherwise preserves `plugins` intact while appending
the caller-gate `.opGate` disclosure. -/
@[expose] def gateDischargePlugins {In Out Wit : Type} {Pre : In → Prop}
    {extSem : In → Out}
    {isPinnedGate : InPlaceCertGate In Out Wit Pre extSem → Prop}
    {g : InPlaceCertGate In Out Wit Pre extSem}
    (prov : GateProvenance isPinnedGate g)
    (asm : ExtAssumption)
    (plugins : List ExtAssumption) : List ExtAssumption :=
  match prov with
  | .ring0Pinned _ => eraseOneExtAssumption asm plugins
  | .callerGate gateId coneSha256 =>
    plugins ++
      [{ kind := .opGate, adapterId := gateId, coneSha256 := coneSha256 }]

/-- Expected post-discharge plugin list for delta/split conservation theorems:
`reducedPlugins` under `.ring0Pinned`, or `rawPlugins` plus the caller-gate
`.opGate` disclosure under `.callerGate`. -/
@[expose] def gateExpectedPostPlugins {In Out Wit : Type} {Pre : In → Prop}
    {extSem : In → Out}
    {isPinnedGate : InPlaceCertGate In Out Wit Pre extSem → Prop}
    {g : InPlaceCertGate In Out Wit Pre extSem}
    (prov : GateProvenance isPinnedGate g)
    (rawPlugins reducedPlugins : List ExtAssumption) : List ExtAssumption :=
  match prov with
  | .ring0Pinned _ => reducedPlugins
  | .callerGate gateId coneSha256 =>
    rawPlugins ++
      [{ kind := .opGate, adapterId := gateId, coneSha256 := coneSha256 }]

/-- Pinning, non-emptiness, and `opId`-binding invariant for `GateProvenance`.
-/
@[expose] def GateProvenanceValid {In Out Wit : Type} {Pre : In → Prop}
    {extSem : In → Out}
    {isPinnedGate : InPlaceCertGate In Out Wit Pre extSem → Prop}
    {g : InPlaceCertGate In Out Wit Pre extSem} :
    GateProvenance isPinnedGate g → Prop
  | .ring0Pinned _ => isPinnedGate g
  | .callerGate gateId coneSha256 =>
    gateId = g.opId ∧ coneSha256 ≠ emptyStr

/-- Call-site-bound operation-gate obligation for `Goal : Prop` under explicit
gate-pinning predicate `isPinnedGate`:
1. Carries validated gate provenance `prov : GateProvenance isPinnedGate g`
   (`prov_valid : GateProvenanceValid prov`), preventing unpinned, cross-type,
   or permuted-encoder gates from erasing another gate's `.opGate` assumption or
   reaching `.coreVerified`;
2. Records the obligation's non-empty concrete call-site list
   `calls : List (In × Out)` (`calls_nonEmpty : calls ≠ []`), non-empty
   `callBatchId`, and non-empty obligation goal tag `goalDigest`;
3. Requires membership of `g.batchAssumption callBatchId goalDigest calls` in
   `preLedger.effectivePlugins`, injectively tying the `.opGate` ledger entry on
   `g` to `(callBatchId, goalDigest, calls)`;
4. Requires domain admissibility `AllCallsPre Pre calls` at every recorded
   invocation; and
5. Requires `closed_over_calls : AllCallsSound extSem calls → Goal`, proving in
   core Lean that `Goal` relies on `extSem` **strictly** at the recorded call
   sites `calls` (so any hybrid obligation with unrecorded or symbolic calls to
   `extSem` cannot inhabit `closed_over_calls` without either adding those calls
   to `calls` or retaining a separate undischarged assumption in
   `effectivePlugins`). -/
structure GateObligation {In Out Wit : Type} {Pre : In → Prop}
    {extSem : In → Out}
    (isPinnedGate : InPlaceCertGate In Out Wit Pre extSem → Prop)
    (g : InPlaceCertGate In Out Wit Pre extSem)
    (Goal : Prop) where
  prov              : GateProvenance isPinnedGate g
  prov_valid        : GateProvenanceValid prov
  callBatchId       : String
  goalDigest        : String
  calls             : List (In × Out)
  preLedger         : AssuranceLedger
  batch_nonEmpty    : callBatchId ≠ emptyStr
  goal_nonEmpty     : goalDigest ≠ emptyStr
  calls_nonEmpty    : calls ≠ []
  has_assumption    :
    g.batchAssumption callBatchId goalDigest calls ∈ preLedger.effectivePlugins
  calls_admissible  : AllCallsPre Pre calls
  closed_over_calls : AllCallsSound extSem calls → Goal

/-- The scoped `ExtAssumption` owned by `ob`. -/
@[expose] def GateObligation.assumption {In Out Wit : Type} {Pre : In → Prop}
    {extSem : In → Out}
    {isPinnedGate : InPlaceCertGate In Out Wit Pre extSem → Prop}
    {g : InPlaceCertGate In Out Wit Pre extSem}
    {Goal : Prop} (ob : GateObligation isPinnedGate g Goal) : ExtAssumption :=
  g.batchAssumption ob.callBatchId ob.goalDigest ob.calls

/-- Discharge `ob.assumption` strictly when
`inPlaceGateCheckCalls g ob.calls wits` accepts one bounded witness per recorded
invocation in `ob.calls`:
- Mismatched witness counts (`wits.length ≠ ob.calls.length`), wrong outputs, or
  oversized witnesses on ANY call in `ob.calls` leave `ob.preLedger` completely
  unchanged (fail-closed);
- Under `.ring0Pinned`, accepted witness batches erase **only the first**
  occurrence of `ob.assumption` via `eraseOneExtAssumption`; and
- Under `.callerGate`, accepted witness batches preserve **all** existing
  `ob.preLedger.effectivePlugins` intact and append the caller-gate `.opGate`
  disclosure, so no unpinned, cross-type, or permuted-encoder gate can erase
  another gate's call-bound assumption. -/
@[expose] def GateObligation.discharge {In Out Wit : Type} {Pre : In → Prop}
    {extSem : In → Out}
    {isPinnedGate : InPlaceCertGate In Out Wit Pre extSem → Prop}
    {g : InPlaceCertGate In Out Wit Pre extSem}
    {Goal : Prop} (ob : GateObligation isPinnedGate g Goal) (wits : List Wit) :
    AssuranceLedger :=
  match inPlaceGateCheckCalls g ob.calls wits with
  | false => ob.preLedger
  | true  =>
    { ob.preLedger with
      effectivePlugins :=
        gateDischargePlugins ob.prov ob.assumption
          ob.preLedger.effectivePlugins }

/-- Under `.callerGate` provenance, `GateObligation.discharge` preserves
**every** pre-existing `ExtAssumption` in `ob'.preLedger.effectivePlugins`
(never erasing any call-bound `.opGate` entry) and never classifies as
`.coreVerified`. -/
theorem callerGate_discharge_preserves_all_plugins
    {In' Out' Wit' : Type} {Pre' : In' → Prop} {extSem' : In' → Out'}
    {isPinnedGate : InPlaceCertGate In' Out' Wit' Pre' extSem' → Prop}
    {g' : InPlaceCertGate In' Out' Wit' Pre' extSem'} {Goal' : Prop}
    (ob' : GateObligation isPinnedGate g' Goal')
    (wits : List Wit')
    {gateId coneSha256 : String}
    (hCaller : ob'.prov = .callerGate gateId coneSha256) :
    (∀ p, p ∈ ob'.preLedger.effectivePlugins →
      p ∈ (ob'.discharge wits).effectivePlugins) ∧
    classifyAssurance (ob'.discharge wits) ≠ .coreVerified := by
  unfold GateObligation.discharge
  cases inPlaceGateCheckCalls g' ob'.calls wits with
  | false =>
    exact ⟨fun _ h => h,
      extAssumption_prevents_coreVerified ob'.preLedger ob'.has_assumption⟩
  | true =>
    dsimp only
    rw [hCaller]
    dsimp only [gateDischargePlugins]
    exact ⟨fun _ h => mem_append_left h,
      extAssumption_prevents_coreVerified _
        (mem_append_right _ (List.Mem.head _))⟩

/-- Outside a root-pinned gate predicate (`noRing0PinnedGate`), **no**
`GateObligation` across **any** `(In', Out', Wit')` or gate `g'` (including a
forged `Unit × Unit` gate copying another gate's `opId`, `coneSha256`, and
encoded call string) can erase any entry from `preLedger.effectivePlugins` or
reach `.coreVerified`. -/
theorem unpinned_certGate_blocks_coreVerified
    {In' Out' Wit' : Type} {Pre' : In' → Prop} {extSem' : In' → Out'}
    {g' : InPlaceCertGate In' Out' Wit' Pre' extSem'} {Goal' : Prop}
    (ob' : GateObligation noRing0PinnedGate g' Goal')
    (wits : List Wit') :
    (∀ p, p ∈ ob'.preLedger.effectivePlugins →
      p ∈ (ob'.discharge wits).effectivePlugins) ∧
    classifyAssurance (ob'.discharge wits) ≠ .coreVerified := by
  cases hP : ob'.prov with
  | ring0Pinned hPin => exact False.elim hPin
  | callerGate _ _ =>
    exact callerGate_discharge_preserves_all_plugins ob' wits hP

/-- Cross-gate non-erasure theorem under root pinning `isPinnedGate := (· = g)`:
any candidate gate `g' ≠ g` (including a same-type gate with a permuted
`encodeCall` whose `batchAssumption` string collides with `g`'s) cannot inhabit
`.ring0Pinned`, preserves **every** `p ∈ ob'.preLedger.effectivePlugins` intact,
and can never classify as `.coreVerified`. -/
theorem inPlaceCertGate_crossGate_preserves_other_pinned_assumption
    {In Out Wit : Type} {Pre : In → Prop} {extSem : In → Out}
    (g : InPlaceCertGate In Out Wit Pre extSem)
    {g' : InPlaceCertGate In Out Wit Pre extSem} {Goal' : Prop}
    (hNeGate : g' ≠ g)
    (ob' : GateObligation (fun cand => cand = g) g' Goal')
    (wits : List Wit) :
    (∀ p, p ∈ ob'.preLedger.effectivePlugins →
      p ∈ (ob'.discharge wits).effectivePlugins) ∧
    classifyAssurance (ob'.discharge wits) ≠ .coreVerified := by
  cases hP : ob'.prov with
  | ring0Pinned hPin => exact False.elim (hNeGate hPin)
  | callerGate _ _ =>
    exact callerGate_discharge_preserves_all_plugins ob' wits hP

/-- Delta-parameterized `GateObligation` conservation theorem over arbitrary
pre-existing `restPlugins : List ExtAssumption`:
When `ob.preLedger.effectivePlugins = ob.assumption :: restPlugins` and
`BoolCertCut (inPlaceGateCheckCalls g ob.calls) wits` seals one bounded witness
for every recorded call in `ob.calls`:
1. `AllCallsSound extSem ob.calls` and `Goal` are constructively proved;
2. `(ob.discharge wits).effectivePlugins` equals
   `gateExpectedPostPlugins ob.prov ob.preLedger.effectivePlugins restPlugins`
   (removing only the single certified batch assumption under `.ring0Pinned`, or
   preserving `ob.preLedger.effectivePlugins` and appending the caller-gate
   `.opGate` entry under `.callerGate`);
3. `(ob.discharge wits).effectiveGaps = ob.preLedger.effectiveGaps`; and
4. When `ob.preLedger.taintedRun = false`, `AssuredObligation Goal post` holds
   and `classifyAssurance post = .coreVerified` **if and only if**
   `restPlugins = []`, `gateProvenancePlugins ob.prov = []`, and no boundary gap
   remains in `effectiveGaps`. -/
theorem inPlaceCertGate_discharge_conserves_delta {In Out Wit : Type}
    {Pre : In → Prop} {extSem : In → Out}
    {isPinnedGate : InPlaceCertGate In Out Wit Pre extSem → Prop}
    {g : InPlaceCertGate In Out Wit Pre extSem} {Goal : Prop}
    (ob : GateObligation isPinnedGate g Goal)
    (restPlugins : List ExtAssumption)
    (wits : List Wit)
    (hPlugins : ob.preLedger.effectivePlugins = ob.assumption :: restPlugins)
    (hCut : BoolCertCut (inPlaceGateCheckCalls g ob.calls) wits) :
    let post := ob.discharge wits
    (AllCallsSound extSem ob.calls ∧ Goal) ∧
    post.effectivePlugins =
      gateExpectedPostPlugins ob.prov ob.preLedger.effectivePlugins
        restPlugins ∧
    post.effectiveGaps = ob.preLedger.effectiveGaps ∧
    (ob.preLedger.taintedRun = false →
      AssuredObligation Goal post ∧
      (classifyAssurance post = .coreVerified ↔
        restPlugins = [] ∧
        gateProvenancePlugins ob.prov = [] ∧
        hasBoundaryGap ob.preLedger.effectiveGaps = false)) := by
  intro post
  have hUnseal : inPlaceGateCheckCalls g ob.calls wits = true :=
    BoolCertCut.unseal hCut
  have hSoundCalls : AllCallsSound extSem ob.calls :=
    inPlaceGateCheckCalls_sound g ob.calls wits ob.calls_admissible hUnseal
  have hGoal : Goal := ob.closed_over_calls hSoundCalls
  have hPostEq :
      post =
        { ob.preLedger with
          effectivePlugins :=
            gateDischargePlugins ob.prov ob.assumption
              ob.preLedger.effectivePlugins } := by
    dsimp only [post, GateObligation.discharge]
    rw [hUnseal]
  have hEffPlugins :
      post.effectivePlugins =
        gateExpectedPostPlugins ob.prov ob.preLedger.effectivePlugins
          restPlugins := by
    rw [hPostEq]
    dsimp only
    cases ob.prov with
    | ring0Pinned _ =>
      dsimp only [gateDischargePlugins, gateExpectedPostPlugins]
      rw [hPlugins, eraseOneExtAssumption_cons_same ob.assumption restPlugins]
    | callerGate _ _ => rfl
  have hEffGaps : post.effectiveGaps = ob.preLedger.effectiveGaps := by
    rw [hPostEq]
  have hEffTaint : post.taintedRun = ob.preLedger.taintedRun := by
    rw [hPostEq]
  refine ⟨⟨hSoundCalls, hGoal⟩, hEffPlugins, hEffGaps, ?_⟩
  intro hUntainted
  have hPostUntainted : post.taintedRun = false := by
    rw [hEffTaint]
    exact hUntainted
  refine ⟨⟨hGoal, hPostUntainted⟩, ?_⟩
  refine Iff.trans (classifyAssurance_eq_coreVerified_iff post) ?_
  rw [hPostUntainted, hEffGaps, hEffPlugins]
  cases ob.prov with
  | ring0Pinned _ =>
    dsimp only [gateExpectedPostPlugins, gateProvenancePlugins]
    exact ⟨fun ⟨_, hNoB, hR⟩ => ⟨hR, rfl, hNoB⟩,
      fun ⟨hR, _, hNoB⟩ => ⟨rfl, hNoB, hR⟩⟩
  | callerGate _ _ =>
    dsimp only [gateExpectedPostPlugins, gateProvenancePlugins]
    refine ⟨?_, fun ⟨_, hP, _⟩ => by cases hP⟩
    intro ⟨_, _, hAppNil⟩
    rw [hPlugins] at hAppNil
    cases hAppNil

/-- Order-independent delta conservation over arbitrary
`prefixPlugins ++ ob.assumption :: suffixPlugins`
(`ob.assumption ∉ prefixPlugins`): under `.ring0Pinned`, discharging `ob`
removes only that single occurrence of `ob.assumption` (yielding
`prefixPlugins ++ suffixPlugins`), while under `.callerGate` all pre-ledger
plugins are preserved alongside the caller-gate `.opGate` disclosure. -/
theorem inPlaceCertGate_discharge_conserves_split {In Out Wit : Type}
    {Pre : In → Prop} {extSem : In → Out}
    {isPinnedGate : InPlaceCertGate In Out Wit Pre extSem → Prop}
    {g : InPlaceCertGate In Out Wit Pre extSem} {Goal : Prop}
    (ob : GateObligation isPinnedGate g Goal)
    (prefixPlugins suffixPlugins : List ExtAssumption)
    (wits : List Wit)
    (hPlugins :
      ob.preLedger.effectivePlugins =
        prefixPlugins ++ ob.assumption :: suffixPlugins)
    (hNoPre : ¬ (ob.assumption ∈ prefixPlugins))
    (hCut : BoolCertCut (inPlaceGateCheckCalls g ob.calls) wits) :
    let post := ob.discharge wits
    (AllCallsSound extSem ob.calls ∧ Goal) ∧
    post.effectivePlugins =
      gateExpectedPostPlugins ob.prov ob.preLedger.effectivePlugins
        (prefixPlugins ++ suffixPlugins) ∧
    post.effectiveGaps = ob.preLedger.effectiveGaps ∧
    (ob.preLedger.taintedRun = false →
      AssuredObligation Goal post ∧
      (classifyAssurance post = .coreVerified ↔
        prefixPlugins = [] ∧
        suffixPlugins = [] ∧
        gateProvenancePlugins ob.prov = [] ∧
        hasBoundaryGap ob.preLedger.effectiveGaps = false)) := by
  intro post
  have hUnseal : inPlaceGateCheckCalls g ob.calls wits = true :=
    BoolCertCut.unseal hCut
  have hSoundCalls : AllCallsSound extSem ob.calls :=
    inPlaceGateCheckCalls_sound g ob.calls wits ob.calls_admissible hUnseal
  have hGoal : Goal := ob.closed_over_calls hSoundCalls
  have hPostEq :
      post =
        { ob.preLedger with
          effectivePlugins :=
            gateDischargePlugins ob.prov ob.assumption
              ob.preLedger.effectivePlugins } := by
    dsimp only [post, GateObligation.discharge]
    rw [hUnseal]
  have hEffPlugins :
      post.effectivePlugins =
        gateExpectedPostPlugins ob.prov ob.preLedger.effectivePlugins
          (prefixPlugins ++ suffixPlugins) := by
    rw [hPostEq]
    dsimp only
    cases ob.prov with
    | ring0Pinned _ =>
      dsimp only [gateDischargePlugins, gateExpectedPostPlugins]
      rw [hPlugins,
          eraseOneExtAssumption_split ob.assumption prefixPlugins suffixPlugins
            hNoPre]
    | callerGate _ _ => rfl
  have hEffGaps : post.effectiveGaps = ob.preLedger.effectiveGaps := by
    rw [hPostEq]
  have hEffTaint : post.taintedRun = ob.preLedger.taintedRun := by
    rw [hPostEq]
  refine ⟨⟨hSoundCalls, hGoal⟩, hEffPlugins, hEffGaps, ?_⟩
  intro hUntainted
  have hPostUntainted : post.taintedRun = false := by
    rw [hEffTaint]
    exact hUntainted
  refine ⟨⟨hGoal, hPostUntainted⟩, ?_⟩
  refine Iff.trans (classifyAssurance_eq_coreVerified_iff post) ?_
  rw [hPostUntainted, hEffGaps, hEffPlugins]
  cases ob.prov with
  | ring0Pinned _ =>
    dsimp only [gateExpectedPostPlugins, gateProvenancePlugins]
    refine ⟨?_, ?_⟩
    · intro ⟨_, hNoB, hInner⟩
      cases prefixPlugins with
      | nil => exact ⟨rfl, hInner, rfl, hNoB⟩
      | cons _ _ => cases hInner
    · intro ⟨hPreNil, hSufNil, _, hNoB⟩
      rw [hPreNil, hSufNil]
      exact ⟨rfl, hNoB, rfl⟩
  | callerGate _ _ =>
    dsimp only [gateExpectedPostPlugins, gateProvenancePlugins]
    refine ⟨?_, fun ⟨_, _, hP, _⟩ => by cases hP⟩
    intro ⟨_, _, hAppNil⟩
    rw [hPlugins] at hAppNil
    cases prefixPlugins with
    | nil => cases hAppNil
    | cons _ _ => cases hAppNil

/-- Duplicate `.opGate` preservation theorem: if `ob.preLedger.effectivePlugins`
contains a second occurrence of `ob.assumption` (for example from a second
undischarged obligation or linked module), discharging `ob` once preserves the
second occurrence and **never** classifies as `.coreVerified`. -/
theorem inPlaceCertGate_duplicate_assumption_blocks_coreVerified
    {In Out Wit : Type} {Pre : In → Prop} {extSem : In → Out}
    {isPinnedGate : InPlaceCertGate In Out Wit Pre extSem → Prop}
    {g : InPlaceCertGate In Out Wit Pre extSem} {Goal : Prop}
    (ob : GateObligation isPinnedGate g Goal)
    (prefixPlugins suffixPlugins : List ExtAssumption)
    (wits : List Wit)
    (hPlugins :
      ob.preLedger.effectivePlugins =
        prefixPlugins ++ ob.assumption :: suffixPlugins)
    (hNoPre : ¬ (ob.assumption ∈ prefixPlugins))
    (hDup : ob.assumption ∈ suffixPlugins) :
    ob.assumption ∈ (ob.discharge wits).effectivePlugins ∧
    classifyAssurance (ob.discharge wits) ≠ .coreVerified := by
  have hInPost : ob.assumption ∈ (ob.discharge wits).effectivePlugins := by
    unfold GateObligation.discharge
    cases inPlaceGateCheckCalls g ob.calls wits with
    | false =>
      rw [hPlugins]
      exact mem_append_right prefixPlugins (List.Mem.tail _ hDup)
    | true =>
      dsimp only
      cases ob.prov with
      | ring0Pinned _ =>
        dsimp only [gateDischargePlugins]
        rw [hPlugins,
            eraseOneExtAssumption_split ob.assumption prefixPlugins
              suffixPlugins hNoPre]
        exact mem_append_right prefixPlugins hDup
      | callerGate _ _ =>
        exact mem_append_left ob.has_assumption
  exact ⟨hInPost, extAssumption_prevents_coreVerified (ob.discharge wits)
    hInPost⟩

/-- Whenever `preLedger` contains at least one assumption `p ≠ ob.assumption`,
discharging `ob` preserves `p` and CANNOT classify as `.coreVerified`. -/
theorem inPlaceCertGate_residual_plugin_blocks_coreVerified
    {In Out Wit : Type} {Pre : In → Prop} {extSem : In → Out}
    {isPinnedGate : InPlaceCertGate In Out Wit Pre extSem → Prop}
    {g : InPlaceCertGate In Out Wit Pre extSem} {Goal : Prop}
    (ob : GateObligation isPinnedGate g Goal)
    (wits : List Wit)
    {p : ExtAssumption}
    (hMem : p ∈ ob.preLedger.effectivePlugins)
    (hNe : p ≠ ob.assumption) :
    p ∈ (ob.discharge wits).effectivePlugins ∧
    classifyAssurance (ob.discharge wits) ≠ .coreVerified := by
  have hInPost : p ∈ (ob.discharge wits).effectivePlugins := by
    unfold GateObligation.discharge
    cases inPlaceGateCheckCalls g ob.calls wits with
    | false => exact hMem
    | true =>
      dsimp only
      cases ob.prov with
      | ring0Pinned _ =>
        exact eraseOneExtAssumption_preserves_other ob.assumption p hNe
          ob.preLedger.effectivePlugins hMem
      | callerGate _ _ =>
        exact mem_append_left hMem
  exact ⟨hInPost,
    extAssumption_prevents_coreVerified (ob.discharge wits) hInPost⟩

/-- Fail-closed rejection: when `inPlaceGateCheckCalls g ob.calls wits = false`
(too few or too many witnesses, wrong output on any call, or oversized witness
on any call), `BoolCertCut` is uninhabited and `ob.discharge wits` leaves
`ob.preLedger` untouched (`ob.assumption` is NOT erased). -/
theorem inPlaceCertGate_invalid_cert_preserves_ledger
    {In Out Wit : Type} {Pre : In → Prop} {extSem : In → Out}
    {isPinnedGate : InPlaceCertGate In Out Wit Pre extSem → Prop}
    {g : InPlaceCertGate In Out Wit Pre extSem} {Goal : Prop}
    (ob : GateObligation isPinnedGate g Goal)
    (wits : List Wit)
    (hRej : inPlaceGateCheckCalls g ob.calls wits = false) :
    ¬ BoolCertCut (inPlaceGateCheckCalls g ob.calls) wits ∧
    ob.discharge wits = ob.preLedger ∧
    ob.assumption ∈ (ob.discharge wits).effectivePlugins ∧
    classifyAssurance (ob.discharge wits) ≠ .coreVerified := by
  have hNoCut : ¬ BoolCertCut (inPlaceGateCheckCalls g ob.calls) wits := by
    intro hCut
    have hTrue := BoolCertCut.unseal hCut
    rw [hRej] at hTrue
    cases hTrue
  have hPreEq : ob.discharge wits = ob.preLedger := by
    unfold GateObligation.discharge
    rw [hRej]
  rw [hPreEq]
  exact ⟨hNoCut, rfl, ob.has_assumption,
    extAssumption_prevents_coreVerified ob.preLedger ob.has_assumption⟩

/-- Anti-spoofing discharge theorem on a gate `g`: any `GateObligation` `ob'`
whose `calls`, `goalDigest`, or `callBatchId` differs from
`(calls, goalDigest, callBatchId)` leaves
`g.batchAssumption callBatchId goalDigest calls` intact in `effectivePlugins`
and can **never** classify as `.coreVerified`, even if `ob'` reuses the same
`callBatchId` and certifies all of its own calls. -/
theorem inPlaceCertGate_spoofed_batch_blocks_discharge
    {In Out Wit : Type} {Pre : In → Prop} {extSem : In → Out}
    {isPinnedGate : InPlaceCertGate In Out Wit Pre extSem → Prop}
    {g : InPlaceCertGate In Out Wit Pre extSem} {Goal' : Prop}
    (callBatchId goalDigest : String)
    (calls : List (In × Out))
    (ob' : GateObligation isPinnedGate g Goal')
    (wits : List Wit)
    (hMem :
      g.batchAssumption callBatchId goalDigest calls ∈
        ob'.preLedger.effectivePlugins)
    (hMismatch :
      ob'.calls ≠ calls ∨
      ob'.goalDigest ≠ goalDigest ∨
      ob'.callBatchId ≠ callBatchId) :
    g.batchAssumption callBatchId goalDigest calls ∈
      (ob'.discharge wits).effectivePlugins ∧
    classifyAssurance (ob'.discharge wits) ≠ .coreVerified := by
  have hNe :
      g.batchAssumption callBatchId goalDigest calls ≠ ob'.assumption := by
    intro hEq
    have ⟨hB, hGd, hCalls⟩ := g.batchAssumption_inj hEq.symm
    cases hMismatch with
    | inl hNeC => exact hNeC hCalls
    | inr hRest =>
      cases hRest with
      | inl hNeG => exact hNeG hGd
      | inr hNeB => exact hNeB hB
  exact inPlaceCertGate_residual_plugin_blocks_coreVerified ob' wits hMem hNe

theorem eq_of_mem_singleton {α : Type} :
    ∀ {x y : α}, x ∈ [y] → x = y
  | _, _, .head _ => rfl
  | _, _, .tail _ hNil => nomatch hNil

/-- Cross-gate solo-ledger anti-laundering theorem under root pinning
`isPinnedGate := (· = g)`: if `preLedger.effectivePlugins` equals the singleton
`[g.batchAssumption callBatchId goalDigest calls]`, no candidate gate `g'` over
`(In, Out, Wit, Pre, extSem)`, no obligation
`ob' : GateObligation (fun cand => cand = g) g' Goal'` (for **any**
`Goal' : Prop`, including `True`), and no witness list `wits` can reach
`classifyAssurance (ob'.discharge wits) = .coreVerified` without `g' = g`,
`ob'.calls = calls`, `ob'.goalDigest = goalDigest`,
`ob'.callBatchId = callBatchId`, AND `AllCallsSound extSem calls` holding across
**every** recorded call in `calls`. -/
theorem inPlaceCertGate_pinned_solo_coreVerified_implies_allCallsSound
    {In Out Wit : Type} {Pre : In → Prop} {extSem : In → Out}
    (g : InPlaceCertGate In Out Wit Pre extSem)
    {g' : InPlaceCertGate In Out Wit Pre extSem} {Goal' : Prop}
    (callBatchId goalDigest : String)
    (calls : List (In × Out))
    (ob' : GateObligation (fun cand => cand = g) g' Goal')
    (wits : List Wit)
    (hSolo :
      ob'.preLedger.effectivePlugins =
        [g.batchAssumption callBatchId goalDigest calls])
    (hCore : classifyAssurance (ob'.discharge wits) = .coreVerified) :
    g' = g ∧
    ob'.callBatchId = callBatchId ∧
    ob'.goalDigest = goalDigest ∧
    ob'.calls = calls ∧
    AllCallsSound extSem calls := by
  cases hChk : inPlaceGateCheckCalls g' ob'.calls wits with
  | false =>
    have hBlocked :=
      (inPlaceCertGate_invalid_cert_preserves_ledger ob' wits hChk).2.2.2
    exact False.elim (hBlocked hCore)
  | true =>
    have hGateEq : g' = g := by
      cases hP : ob'.prov with
      | ring0Pinned hPin => exact hPin
      | callerGate _ _ =>
        exact False.elim
          ((callerGate_discharge_preserves_all_plugins ob' wits hP).2 hCore)
    let b' := ob'.callBatchId
    let gd' := ob'.goalDigest
    let c' := ob'.calls
    have hMem :
        ob'.assumption ∈ [g.batchAssumption callBatchId goalDigest calls] := by
      rw [← hSolo]
      exact ob'.has_assumption
    have hAsmEq :
        g'.batchAssumption b' gd' c' =
          g.batchAssumption callBatchId goalDigest calls :=
      eq_of_mem_singleton hMem
    have hAsmEqG :
        g.batchAssumption b' gd' c' =
          g.batchAssumption callBatchId goalDigest calls :=
      Eq.trans
        (congrArg (fun x => x.batchAssumption b' gd' c') hGateEq.symm)
        hAsmEq
    have ⟨hB, hGd, hCalls⟩ := g.batchAssumption_inj hAsmEqG
    have hSound : AllCallsSound extSem c' :=
      inPlaceGateCheckCalls_sound g' c' wits ob'.calls_admissible hChk
    rw [hCalls] at hSound
    exact ⟨hGateEq, hB, hGd, hCalls, hSound⟩

end Anneal.Framework.AssuranceConservation

end
