-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Expected
import Anneal.MirWp
import Anneal.MirWp.MarkerCrate
import Anneal.MirWp.LeBytesBridge
import Anneal.InitLemmas
import Anneal.Codec.Utf

set_option maxRecDepth 16384

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
open Anneal.MirWp.MarkerCrate Anneal.MirWp.LeBytesBridge

/-! ## Part 1: Selected MIR Sealing-Marker Verification -/

private theorem list_take_append_drop {α : Type} :
    ∀ (n : Nat) (xs : List α), xs.take n ++ xs.drop n = xs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (List.cons x) (list_take_append_drop n xs)

private theorem list_drop_drop {α : Type} :
    ∀ (m n : Nat) (xs : List α), (xs.drop n).drop m = xs.drop (n + m)
  | _, 0, xs => by rw [Nat.zero_add]; rfl
  | m, n + 1, [] => by
    rw [Nat.succ_add]
    change List.drop m [] = []
    cases m <;> rfl
  | m, n + 1, _ :: xs => by
    rw [Nat.succ_add]
    exact list_drop_drop m n xs

private theorem all_canonical_split (n : Nat) {bs : List Body} {ids : List String}
    (h1 : allCanonicalUnitMarkers (bs.take n) (ids.take n) = true)
    (h2 : allCanonicalUnitMarkers (bs.drop n) (ids.drop n) = true) :
    allCanonicalUnitMarkers bs ids = true := by
  rw [← list_take_append_drop n bs, ← list_take_append_drop n ids]
  exact allCanonicalUnitMarkers_append h1 h2

private theorem all_canonical_split_drop (k n : Nat) {bs : List Body} {ids : List String}
    (h1 : allCanonicalUnitMarkers ((bs.drop k).take n) ((ids.drop k).take n) = true)
    (h2 : allCanonicalUnitMarkers (bs.drop (k + n)) (ids.drop (k + n)) = true) :
    allCanonicalUnitMarkers (bs.drop k) (ids.drop k) = true := by
  refine all_canonical_split n h1 ?_
  rw [list_drop_drop, list_drop_drop]
  exact h2

private theorem all_chunk_0 :
    allCanonicalUnitMarkers (Captured.program.bodies.take 10)
      (Spec.floatStrAtomicMarkerIdentities.take 10) = true := rfl

private theorem all_chunk_1 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 10).take 10)
      ((Spec.floatStrAtomicMarkerIdentities.drop 10).take 10) = true := rfl

private theorem all_chunk_2 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 20).take 10)
      ((Spec.floatStrAtomicMarkerIdentities.drop 20).take 10) = true := rfl

private theorem all_chunk_3 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 30).take 10)
      ((Spec.floatStrAtomicMarkerIdentities.drop 30).take 10) = true := rfl

private theorem all_chunk_4 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 40).take 10)
      ((Spec.floatStrAtomicMarkerIdentities.drop 40).take 10) = true := rfl

private theorem all_chunk_5 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 50).take 10)
      ((Spec.floatStrAtomicMarkerIdentities.drop 50).take 10) = true := rfl

private theorem all_chunk_6 :
    allCanonicalUnitMarkers (Captured.program.bodies.drop 60)
      (Spec.floatStrAtomicMarkerIdentities.drop 60) = true := rfl

private theorem all_canonical_markers :
    allCanonicalUnitMarkers Captured.program.bodies Spec.floatStrAtomicMarkerIdentities = true :=
  all_canonical_split 10 all_chunk_0 <|
  all_canonical_split_drop 10 10 all_chunk_1 <|
  all_canonical_split_drop 20 10 all_chunk_2 <|
  all_canonical_split_drop 30 10 all_chunk_3 <|
  all_canonical_split_drop 40 10 all_chunk_4 <|
  all_canonical_split_drop 50 10 all_chunk_5 all_chunk_6

private theorem bodies_unique_identities :
    bodiesHaveUniqueIdentities Captured.program.bodies = true := rfl

/-! ## Part 2: Model-Side Float, UTF-8 `str`, and `Atomic*` Proofs -/

private theorem list_length_replicate {α : Type} :
    ∀ (n : Nat) (a : α), (List.replicate n a).length = n
  | 0, _ => rfl
  | n + 1, a => congrArg Nat.succ (list_length_replicate n a)

private theorem initBytes?_replicate_init (b : UInt8) :
    ∀ (n : Nat),
      initBytes? (List.replicate n (AllocByte.init b none)) =
        some (List.replicate n b)
  | 0 => rfl
  | n + 1 => by
    unfold List.replicate initBytes?
    rw [initBytes?_replicate_init b n]

private theorem not_mem_uninit_of_initBytes? :
    ∀ {bs : List AllocByte} {raw : List UInt8},
      initBytes? bs = some raw → AllocByte.uninit ∉ bs
  | [], _, _, hMem => by cases hMem
  | .uninit :: _, _, h, _ => by cases h
  | .init _ _ :: rest, _, h, hMem => by
    unfold initBytes? at h
    cases hRest : initBytes? rest with
    | none => rw [hRest] at h; cases h
    | some _ =>
      cases hMem with
      | tail _ hTail => exact not_mem_uninit_of_initBytes? hRest hTail

/-! ### Section 2B Proofs: RFC 3629 UTF-8 DFA, Grammar, and Refutations -/

private theorem nat_eq_of_beq :
    ∀ {a b : Nat}, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => congrArg Nat.succ (nat_eq_of_beq h)

private theorem nat_le_of_ble :
    ∀ {a b : Nat}, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => Nat.succ_le_succ (nat_le_of_ble h)

private theorem bool_and_true_iff {a b : Bool} :
    (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private theorem bool_or_true_iff {a b : Bool} :
    (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

private theorem inByteRange_lo {lo hi : Nat} {b : UInt8}
    (h : Spec.inByteRange lo hi b = true) : lo ≤ b.toNat :=
  nat_le_of_ble (bool_and_true_iff.mp h).1

private theorem inByteRange_hi {lo hi : Nat} {b : UInt8}
    (h : Spec.inByteRange lo hi b = true) : b.toNat ≤ hi :=
  nat_le_of_ble (bool_and_true_iff.mp h).2

private theorem nat_ble_false_of_lt {a b : Nat} (hLt : b < a) :
    Nat.ble a b = false := by
  cases h : Nat.ble a b with
  | false => rfl
  | true => exact False.elim (Nat.not_le_of_gt hLt (nat_le_of_ble h))

private theorem nat_beq_false_of_ne {a b : Nat} (hNe : a ≠ b) :
    Nat.beq a b = false := by
  cases h : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (hNe (nat_eq_of_beq h))

private theorem inByteRange_false_of_gt_hi {lo hi : Nat} {b : UInt8}
    (hGt : hi < b.toNat) : Spec.inByteRange lo hi b = false := by
  unfold Spec.inByteRange
  rw [nat_ble_false_of_lt hGt]
  cases Nat.ble lo b.toNat <;> rfl

private theorem uint8_eq_of_toNat_beq {b : UInt8} {k : Nat}
    (hk : k < 256) (hBeq : Nat.beq b.toNat k = true) :
    b = UInt8.ofNat k := by
  have hEq : b.toNat = k := nat_eq_of_beq hBeq
  cases b with
  | ofBitVec bv =>
    cases bv with
    | ofFin fn =>
      apply congrArg UInt8.ofBitVec
      apply congrArg BitVec.ofFin
      apply Fin.eq_of_val_eq
      change fn.val = (UInt8.ofNat k).toNat
      rw [show fn.val = k from hEq]
      exact (Nat.mod_eq_of_lt hk).symm

private theorem utf8Step_0_twoByte {b₀ : UInt8}
    (h0 : Spec.inByteRange 0xC2 0xDF b₀ = true) :
    Spec.utf8Step 0 b₀ = 1 := by
  have hLo := inByteRange_lo h0
  have hGt7F : 0x7F < b₀.toNat :=
    Nat.lt_of_lt_of_le (by decide : 0x7F < 0xC2) hLo
  have hStep : Spec.utf8Step 0 b₀ =
      (if Nat.ble b₀.toNat 0x7F then 0
      else if Spec.inByteRange 0xC2 0xDF b₀ then 1
      else if Nat.beq b₀.toNat 0xE0 then 2
      else if Spec.inByteRange 0xE1 0xEC b₀ ||
          Spec.inByteRange 0xEE 0xEF b₀ then 3
      else if Nat.beq b₀.toNat 0xED then 4
      else if Nat.beq b₀.toNat 0xF0 then 5
      else if Spec.inByteRange 0xF1 0xF3 b₀ then 6
      else if Nat.beq b₀.toNat 0xF4 then 7
      else 8) := rfl
  rw [hStep, ite_bool_false (nat_ble_false_of_lt hGt7F), ite_bool_true h0]

private theorem utf8Step_0_threeStd {b₀ : UInt8}
    (h0 : (Spec.inByteRange 0xE1 0xEC b₀ ||
      Spec.inByteRange 0xEE 0xEF b₀) = true) :
    Spec.utf8Step 0 b₀ = 3 := by
  have hGeE1 : 0xE1 ≤ b₀.toNat := by
    cases bool_or_true_iff.mp h0 with
    | inl hL => exact inByteRange_lo hL
    | inr hR =>
      exact Nat.le_trans (by decide : 0xE1 ≤ 0xEE) (inByteRange_lo hR)
  have hGt7F : 0x7F < b₀.toNat :=
    Nat.lt_of_lt_of_le (by decide : 0x7F < 0xE1) hGeE1
  have hGtDF : 0xDF < b₀.toNat :=
    Nat.lt_of_lt_of_le (by decide : 0xDF < 0xE1) hGeE1
  have hNeE0 : b₀.toNat ≠ 0xE0 := fun hEq => by
    rw [hEq] at hGeE1
    exact Nat.not_le_of_gt (by decide : 0xE0 < 0xE1) hGeE1
  have hStep : Spec.utf8Step 0 b₀ =
      (if Nat.ble b₀.toNat 0x7F then 0
      else if Spec.inByteRange 0xC2 0xDF b₀ then 1
      else if Nat.beq b₀.toNat 0xE0 then 2
      else if Spec.inByteRange 0xE1 0xEC b₀ ||
          Spec.inByteRange 0xEE 0xEF b₀ then 3
      else if Nat.beq b₀.toNat 0xED then 4
      else if Nat.beq b₀.toNat 0xF0 then 5
      else if Spec.inByteRange 0xF1 0xF3 b₀ then 6
      else if Nat.beq b₀.toNat 0xF4 then 7
      else 8) := rfl
  rw [hStep,
    ite_bool_false (nat_ble_false_of_lt hGt7F),
    ite_bool_false (inByteRange_false_of_gt_hi hGtDF),
    ite_bool_false (nat_beq_false_of_ne hNeE0),
    ite_bool_true h0]

private theorem utf8Step_0_fourStd {b₀ : UInt8}
    (h0 : Spec.inByteRange 0xF1 0xF3 b₀ = true) :
    Spec.utf8Step 0 b₀ = 6 := by
  have hLo := inByteRange_lo h0
  have hGt7F : 0x7F < b₀.toNat :=
    Nat.lt_of_lt_of_le (by decide : 0x7F < 0xF1) hLo
  have hGtDF : 0xDF < b₀.toNat :=
    Nat.lt_of_lt_of_le (by decide : 0xDF < 0xF1) hLo
  have hGtEC : 0xEC < b₀.toNat :=
    Nat.lt_of_lt_of_le (by decide : 0xEC < 0xF1) hLo
  have hGtEF : 0xEF < b₀.toNat :=
    Nat.lt_of_lt_of_le (by decide : 0xEF < 0xF1) hLo
  have hNeE0 : b₀.toNat ≠ 0xE0 := fun hEq => by
    rw [hEq] at hLo
    exact Nat.not_le_of_gt (by decide : 0xE0 < 0xF1) hLo
  have hNeED : b₀.toNat ≠ 0xED := fun hEq => by
    rw [hEq] at hLo
    exact Nat.not_le_of_gt (by decide : 0xED < 0xF1) hLo
  have hNeF0 : b₀.toNat ≠ 0xF0 := fun hEq => by
    rw [hEq] at hLo
    exact Nat.not_le_of_gt (by decide : 0xF0 < 0xF1) hLo
  have hThreeStd : (Spec.inByteRange 0xE1 0xEC b₀ ||
      Spec.inByteRange 0xEE 0xEF b₀) = false := by
    rw [inByteRange_false_of_gt_hi hGtEC, inByteRange_false_of_gt_hi hGtEF]
    rfl
  have hStep : Spec.utf8Step 0 b₀ =
      (if Nat.ble b₀.toNat 0x7F then 0
      else if Spec.inByteRange 0xC2 0xDF b₀ then 1
      else if Nat.beq b₀.toNat 0xE0 then 2
      else if Spec.inByteRange 0xE1 0xEC b₀ ||
          Spec.inByteRange 0xEE 0xEF b₀ then 3
      else if Nat.beq b₀.toNat 0xED then 4
      else if Nat.beq b₀.toNat 0xF0 then 5
      else if Spec.inByteRange 0xF1 0xF3 b₀ then 6
      else if Nat.beq b₀.toNat 0xF4 then 7
      else 8) := rfl
  rw [hStep,
    ite_bool_false (nat_ble_false_of_lt hGt7F),
    ite_bool_false (inByteRange_false_of_gt_hi hGtDF),
    ite_bool_false (nat_beq_false_of_ne hNeE0),
    ite_bool_false hThreeStd,
    ite_bool_false (nat_beq_false_of_ne hNeED),
    ite_bool_false (nat_beq_false_of_ne hNeF0),
    ite_bool_true h0]

private theorem foldl_utf8Step_invalid :
    ∀ (raw : List UInt8), raw.foldl Spec.utf8Step 8 = 8
  | [] => rfl
  | _ :: rest => foldl_utf8Step_invalid rest

private theorem peel_state_1 {xs : List UInt8}
    (h : Nat.beq (xs.foldl Spec.utf8Step 1) 0 = true) :
    ∃ b rest, xs = b :: rest ∧ Spec.inByteRange 0x80 0xBF b = true ∧
      Spec.IsValidUtf8Bytes rest = true := by
  cases xs with
  | nil => cases h
  | cons b rest =>
    have h1 : Spec.utf8Step 1 b =
        (if Spec.inByteRange 0x80 0xBF b then 0 else 8) := rfl
    dsimp only [List.foldl] at h
    rw [h1] at h
    cases hb : Spec.inByteRange 0x80 0xBF b with
    | false =>
      rw [ite_bool_false hb, foldl_utf8Step_invalid] at h
      cases h
    | true =>
      rw [ite_bool_true hb] at h
      exact ⟨b, rest, rfl, hb, h⟩

private theorem peel_state_3 {xs : List UInt8}
    (h : Nat.beq (xs.foldl Spec.utf8Step 3) 0 = true) :
    ∃ b₁ b₂ rest, xs = b₁ :: b₂ :: rest ∧
      Spec.inByteRange 0x80 0xBF b₁ = true ∧
      Spec.inByteRange 0x80 0xBF b₂ = true ∧
      Spec.IsValidUtf8Bytes rest = true := by
  cases xs with
  | nil => cases h
  | cons b₁ rest₁ =>
    have h3 : Spec.utf8Step 3 b₁ =
        (if Spec.inByteRange 0x80 0xBF b₁ then 1 else 8) := rfl
    dsimp only [List.foldl] at h
    rw [h3] at h
    cases hb1 : Spec.inByteRange 0x80 0xBF b₁ with
    | false =>
      rw [ite_bool_false hb1, foldl_utf8Step_invalid] at h
      cases h
    | true =>
      rw [ite_bool_true hb1] at h
      let ⟨b₂, rest, hEq, hb2, hRest⟩ := peel_state_1 h
      subst hEq
      exact ⟨b₁, b₂, rest, rfl, hb1, hb2, hRest⟩

private theorem peel_state_2 {xs : List UInt8}
    (h : Nat.beq (xs.foldl Spec.utf8Step 2) 0 = true) :
    ∃ b₁ b₂ rest, xs = b₁ :: b₂ :: rest ∧
      Spec.inByteRange 0xA0 0xBF b₁ = true ∧
      Spec.inByteRange 0x80 0xBF b₂ = true ∧
      Spec.IsValidUtf8Bytes rest = true := by
  cases xs with
  | nil => cases h
  | cons b₁ rest₁ =>
    have h2 : Spec.utf8Step 2 b₁ =
        (if Spec.inByteRange 0xA0 0xBF b₁ then 1 else 8) := rfl
    dsimp only [List.foldl] at h
    rw [h2] at h
    cases hb1 : Spec.inByteRange 0xA0 0xBF b₁ with
    | false =>
      rw [ite_bool_false hb1, foldl_utf8Step_invalid] at h
      cases h
    | true =>
      rw [ite_bool_true hb1] at h
      let ⟨b₂, rest, hEq, hb2, hRest⟩ := peel_state_1 h
      subst hEq
      exact ⟨b₁, b₂, rest, rfl, hb1, hb2, hRest⟩

private theorem peel_state_4 {xs : List UInt8}
    (h : Nat.beq (xs.foldl Spec.utf8Step 4) 0 = true) :
    ∃ b₁ b₂ rest, xs = b₁ :: b₂ :: rest ∧
      Spec.inByteRange 0x80 0x9F b₁ = true ∧
      Spec.inByteRange 0x80 0xBF b₂ = true ∧
      Spec.IsValidUtf8Bytes rest = true := by
  cases xs with
  | nil => cases h
  | cons b₁ rest₁ =>
    have h4 : Spec.utf8Step 4 b₁ =
        (if Spec.inByteRange 0x80 0x9F b₁ then 1 else 8) := rfl
    dsimp only [List.foldl] at h
    rw [h4] at h
    cases hb1 : Spec.inByteRange 0x80 0x9F b₁ with
    | false =>
      rw [ite_bool_false hb1, foldl_utf8Step_invalid] at h
      cases h
    | true =>
      rw [ite_bool_true hb1] at h
      let ⟨b₂, rest, hEq, hb2, hRest⟩ := peel_state_1 h
      subst hEq
      exact ⟨b₁, b₂, rest, rfl, hb1, hb2, hRest⟩

private theorem peel_state_5 {xs : List UInt8}
    (h : Nat.beq (xs.foldl Spec.utf8Step 5) 0 = true) :
    ∃ b₁ b₂ b₃ rest, xs = b₁ :: b₂ :: b₃ :: rest ∧
      Spec.inByteRange 0x90 0xBF b₁ = true ∧
      Spec.inByteRange 0x80 0xBF b₂ = true ∧
      Spec.inByteRange 0x80 0xBF b₃ = true ∧
      Spec.IsValidUtf8Bytes rest = true := by
  cases xs with
  | nil => cases h
  | cons b₁ rest₁ =>
    have h5 : Spec.utf8Step 5 b₁ =
        (if Spec.inByteRange 0x90 0xBF b₁ then 3 else 8) := rfl
    dsimp only [List.foldl] at h
    rw [h5] at h
    cases hb1 : Spec.inByteRange 0x90 0xBF b₁ with
    | false =>
      rw [ite_bool_false hb1, foldl_utf8Step_invalid] at h
      cases h
    | true =>
      rw [ite_bool_true hb1] at h
      let ⟨b₂, b₃, rest, hEq, hb2, hb3, hRest⟩ := peel_state_3 h
      subst hEq
      exact ⟨b₁, b₂, b₃, rest, rfl, hb1, hb2, hb3, hRest⟩

private theorem peel_state_6 {xs : List UInt8}
    (h : Nat.beq (xs.foldl Spec.utf8Step 6) 0 = true) :
    ∃ b₁ b₂ b₃ rest, xs = b₁ :: b₂ :: b₃ :: rest ∧
      Spec.inByteRange 0x80 0xBF b₁ = true ∧
      Spec.inByteRange 0x80 0xBF b₂ = true ∧
      Spec.inByteRange 0x80 0xBF b₃ = true ∧
      Spec.IsValidUtf8Bytes rest = true := by
  cases xs with
  | nil => cases h
  | cons b₁ rest₁ =>
    have h6 : Spec.utf8Step 6 b₁ =
        (if Spec.inByteRange 0x80 0xBF b₁ then 3 else 8) := rfl
    dsimp only [List.foldl] at h
    rw [h6] at h
    cases hb1 : Spec.inByteRange 0x80 0xBF b₁ with
    | false =>
      rw [ite_bool_false hb1, foldl_utf8Step_invalid] at h
      cases h
    | true =>
      rw [ite_bool_true hb1] at h
      let ⟨b₂, b₃, rest, hEq, hb2, hb3, hRest⟩ := peel_state_3 h
      subst hEq
      exact ⟨b₁, b₂, b₃, rest, rfl, hb1, hb2, hb3, hRest⟩

private theorem peel_state_7 {xs : List UInt8}
    (h : Nat.beq (xs.foldl Spec.utf8Step 7) 0 = true) :
    ∃ b₁ b₂ b₃ rest, xs = b₁ :: b₂ :: b₃ :: rest ∧
      Spec.inByteRange 0x80 0x8F b₁ = true ∧
      Spec.inByteRange 0x80 0xBF b₂ = true ∧
      Spec.inByteRange 0x80 0xBF b₃ = true ∧
      Spec.IsValidUtf8Bytes rest = true := by
  cases xs with
  | nil => cases h
  | cons b₁ rest₁ =>
    have h7 : Spec.utf8Step 7 b₁ =
        (if Spec.inByteRange 0x80 0x8F b₁ then 3 else 8) := rfl
    dsimp only [List.foldl] at h
    rw [h7] at h
    cases hb1 : Spec.inByteRange 0x80 0x8F b₁ with
    | false =>
      rw [ite_bool_false hb1, foldl_utf8Step_invalid] at h
      cases h
    | true =>
      rw [ite_bool_true hb1] at h
      let ⟨b₂, b₃, rest, hEq, hb2, hb3, hRest⟩ := peel_state_3 h
      subst hEq
      exact ⟨b₁, b₂, b₃, rest, rfl, hb1, hb2, hb3, hRest⟩

private theorem utf8Step_1_true {b : UInt8}
    (h : Spec.inByteRange 0x80 0xBF b = true) :
    Spec.utf8Step 1 b = 0 := by
  have hs : Spec.utf8Step 1 b =
      (if Spec.inByteRange 0x80 0xBF b then 0 else 8) := rfl
  rw [hs, ite_bool_true h]

private theorem utf8Step_3_true {b : UInt8}
    (h : Spec.inByteRange 0x80 0xBF b = true) :
    Spec.utf8Step 3 b = 1 := by
  have hs : Spec.utf8Step 3 b =
      (if Spec.inByteRange 0x80 0xBF b then 1 else 8) := rfl
  rw [hs, ite_bool_true h]

private theorem validUtf8_iff_stepDecomp (raw : List UInt8) :
    Spec.IsValidUtf8Bytes raw = true ↔ Spec.ValidUtf8StepDecomp raw := by
  constructor
  · intro hValid
    cases raw with
    | nil => exact Or.inl rfl
    | cons b₀ xs =>
      unfold Spec.IsValidUtf8Bytes at hValid
      dsimp only [List.foldl] at hValid
      have h0Step : Spec.utf8Step 0 b₀ =
          (if Nat.ble b₀.toNat 0x7F then 0
          else if Spec.inByteRange 0xC2 0xDF b₀ then 1
          else if Nat.beq b₀.toNat 0xE0 then 2
          else if Spec.inByteRange 0xE1 0xEC b₀ ||
              Spec.inByteRange 0xEE 0xEF b₀ then 3
          else if Nat.beq b₀.toNat 0xED then 4
          else if Nat.beq b₀.toNat 0xF0 then 5
          else if Spec.inByteRange 0xF1 0xF3 b₀ then 6
          else if Nat.beq b₀.toNat 0xF4 then 7
          else 8) := rfl
      rw [h0Step] at hValid
      cases c1 : Nat.ble b₀.toNat 0x7F with
      | true =>
        rw [ite_bool_true c1] at hValid
        exact Or.inr (Or.inl ⟨b₀, xs, rfl, c1, hValid⟩)
      | false =>
        rw [ite_bool_false c1] at hValid
        cases c2 : Spec.inByteRange 0xC2 0xDF b₀ with
        | true =>
          rw [ite_bool_true c2] at hValid
          let ⟨b₁, rest, hEq, hb1, hRest⟩ := peel_state_1 hValid
          subst hEq
          exact Or.inr (Or.inr (Or.inl ⟨b₀, b₁, rest, rfl, c2, hb1, hRest⟩))
        | false =>
          rw [ite_bool_false c2] at hValid
          cases c3 : Nat.beq b₀.toNat 0xE0 with
          | true =>
            rw [ite_bool_true c3] at hValid
            have hb0 := uint8_eq_of_toNat_beq (by decide : 0xE0 < 256) c3
            subst hb0
            let ⟨b₁, b₂, rest, hEq, hb1, hb2, hRest⟩ := peel_state_2 hValid
            subst hEq
            exact Or.inr (Or.inr (Or.inr (Or.inl
              ⟨b₁, b₂, rest, rfl, hb1, hb2, hRest⟩)))
          | false =>
            rw [ite_bool_false c3] at hValid
            cases c4 : (Spec.inByteRange 0xE1 0xEC b₀ ||
                Spec.inByteRange 0xEE 0xEF b₀) with
            | true =>
              rw [ite_bool_true c4] at hValid
              let ⟨b₁, b₂, rest, hEq, hb1, hb2, hRest⟩ := peel_state_3 hValid
              subst hEq
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨b₀, b₁, b₂, rest, rfl, c4, hb1, hb2, hRest⟩))))
            | false =>
              rw [ite_bool_false c4] at hValid
              cases c5 : Nat.beq b₀.toNat 0xED with
              | true =>
                rw [ite_bool_true c5] at hValid
                have hb0 := uint8_eq_of_toNat_beq (by decide : 0xED < 256) c5
                subst hb0
                let ⟨b₁, b₂, rest, hEq, hb1, hb2, hRest⟩ := peel_state_4 hValid
                subst hEq
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨b₁, b₂, rest, rfl, hb1, hb2, hRest⟩)))))
              | false =>
                rw [ite_bool_false c5] at hValid
                cases c6 : Nat.beq b₀.toNat 0xF0 with
                | true =>
                  rw [ite_bool_true c6] at hValid
                  have hb0 := uint8_eq_of_toNat_beq (by decide : 0xF0 < 256) c6
                  subst hb0
                  let ⟨b₁, b₂, b₃, rest, hEq, hb1, hb2, hb3, hRest⟩ :=
                    peel_state_5 hValid
                  subst hEq
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨b₁, b₂, b₃, rest, rfl, hb1, hb2, hb3, hRest⟩))))))
                | false =>
                  rw [ite_bool_false c6] at hValid
                  cases c7 : Spec.inByteRange 0xF1 0xF3 b₀ with
                  | true =>
                    rw [ite_bool_true c7] at hValid
                    let ⟨b₁, b₂, b₃, rest, hEq, hb1, hb2, hb3, hRest⟩ :=
                      peel_state_6 hValid
                    subst hEq
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      (Or.inr (Or.inl
                        ⟨b₀, b₁, b₂, b₃, rest, rfl, c7, hb1, hb2, hb3,
                          hRest⟩)))))))
                  | false =>
                    rw [ite_bool_false c7] at hValid
                    cases c8 : Nat.beq b₀.toNat 0xF4 with
                    | true =>
                      rw [ite_bool_true c8] at hValid
                      have hb0 :=
                        uint8_eq_of_toNat_beq (by decide : 0xF4 < 256) c8
                      subst hb0
                      let ⟨b₁, b₂, b₃, rest, hEq, hb1, hb2, hb3, hRest⟩ :=
                        peel_state_7 hValid
                      subst hEq
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inr
                          ⟨b₁, b₂, b₃, rest, rfl, hb1, hb2, hb3, hRest⟩)))))))
                    | false =>
                      rw [ite_bool_false c8, foldl_utf8Step_invalid] at hValid
                      cases hValid
  · intro hDecomp
    cases hDecomp with
    | inl hNil => subst hNil; rfl
    | inr h1 =>
      cases h1 with
      | inl hAscii =>
        let ⟨b₀, rest, hEq, h0, hRest⟩ := hAscii
        subst hEq
        unfold Spec.IsValidUtf8Bytes
        dsimp only [List.foldl]
        have hs : Spec.utf8Step 0 b₀ = 0 := by
          have hStep : Spec.utf8Step 0 b₀ =
              (if Nat.ble b₀.toNat 0x7F then 0
              else if Spec.inByteRange 0xC2 0xDF b₀ then 1
              else if Nat.beq b₀.toNat 0xE0 then 2
              else if Spec.inByteRange 0xE1 0xEC b₀ ||
                  Spec.inByteRange 0xEE 0xEF b₀ then 3
              else if Nat.beq b₀.toNat 0xED then 4
              else if Nat.beq b₀.toNat 0xF0 then 5
              else if Spec.inByteRange 0xF1 0xF3 b₀ then 6
              else if Nat.beq b₀.toNat 0xF4 then 7
              else 8) := rfl
          rw [hStep, ite_bool_true h0]
        rw [hs]
        exact hRest
      | inr h2 =>
        cases h2 with
        | inl hTwo =>
          let ⟨b₀, b₁, rest, hEq, h0, h1, hRest⟩ := hTwo
          subst hEq
          unfold Spec.IsValidUtf8Bytes
          dsimp only [List.foldl]
          rw [utf8Step_0_twoByte h0, utf8Step_1_true h1]
          exact hRest
        | inr h3 =>
          cases h3 with
          | inl hE0 =>
            let ⟨b₁, b₂, rest, hEq, h1, h2, hRest⟩ := hE0
            subst hEq
            unfold Spec.IsValidUtf8Bytes
            dsimp only [List.foldl]
            have hs0 : Spec.utf8Step 0 0xE0 = 2 := rfl
            have hs1 : Spec.utf8Step 2 b₁ = 1 := by
              have hStep : Spec.utf8Step 2 b₁ =
                  (if Spec.inByteRange 0xA0 0xBF b₁ then 1 else 8) := rfl
              rw [hStep, ite_bool_true h1]
            rw [hs0, hs1, utf8Step_1_true h2]
            exact hRest
          | inr h4 =>
            cases h4 with
            | inl hThreeStd =>
              let ⟨b₀, b₁, b₂, rest, hEq, h0, h1, h2, hRest⟩ := hThreeStd
              subst hEq
              unfold Spec.IsValidUtf8Bytes
              dsimp only [List.foldl]
              rw [utf8Step_0_threeStd h0, utf8Step_3_true h1,
                utf8Step_1_true h2]
              exact hRest
            | inr h5 =>
              cases h5 with
              | inl hEd =>
                let ⟨b₁, b₂, rest, hEq, h1, h2, hRest⟩ := hEd
                subst hEq
                unfold Spec.IsValidUtf8Bytes
                dsimp only [List.foldl]
                have hs0 : Spec.utf8Step 0 0xED = 4 := rfl
                have hs1 : Spec.utf8Step 4 b₁ = 1 := by
                  have hStep : Spec.utf8Step 4 b₁ =
                      (if Spec.inByteRange 0x80 0x9F b₁ then 1 else 8) := rfl
                  rw [hStep, ite_bool_true h1]
                rw [hs0, hs1, utf8Step_1_true h2]
                exact hRest
              | inr h6 =>
                cases h6 with
                | inl hF0 =>
                  let ⟨b₁, b₂, b₃, rest, hEq, h1, h2, h3, hRest⟩ := hF0
                  subst hEq
                  unfold Spec.IsValidUtf8Bytes
                  dsimp only [List.foldl]
                  have hs0 : Spec.utf8Step 0 0xF0 = 5 := rfl
                  have hs1 : Spec.utf8Step 5 b₁ = 3 := by
                    have hStep : Spec.utf8Step 5 b₁ =
                        (if Spec.inByteRange 0x90 0xBF b₁ then 3 else 8) := rfl
                    rw [hStep, ite_bool_true h1]
                  rw [hs0, hs1, utf8Step_3_true h2, utf8Step_1_true h3]
                  exact hRest
                | inr h7 =>
                  cases h7 with
                  | inl hFourStd =>
                    let ⟨b₀, b₁, b₂, b₃, rest, hEq, h0, h1, h2, h3, hRest⟩ :=
                      hFourStd
                    subst hEq
                    unfold Spec.IsValidUtf8Bytes
                    dsimp only [List.foldl]
                    have hs1 : Spec.utf8Step 6 b₁ = 3 := by
                      have hStep : Spec.utf8Step 6 b₁ =
                          (if Spec.inByteRange 0x80 0xBF b₁ then 3
                            else 8) := rfl
                      rw [hStep, ite_bool_true h1]
                    rw [utf8Step_0_fourStd h0, hs1, utf8Step_3_true h2,
                      utf8Step_1_true h3]
                    exact hRest
                  | inr hF4 =>
                    let ⟨b₁, b₂, b₃, rest, hEq, h1, h2, h3, hRest⟩ := hF4
                    subst hEq
                    unfold Spec.IsValidUtf8Bytes
                    dsimp only [List.foldl]
                    have hs0 : Spec.utf8Step 0 0xF4 = 7 := rfl
                    have hs1 : Spec.utf8Step 7 b₁ = 3 := by
                      have hStep : Spec.utf8Step 7 b₁ =
                          (if Spec.inByteRange 0x80 0x8F b₁ then 3
                            else 8) := rfl
                      rw [hStep, ite_bool_true h1]
                    rw [hs0, hs1, utf8Step_3_true h2, utf8Step_1_true h3]
                    exact hRest

private theorem foldl_append {α β : Type} (f : α → β → α) :
    ∀ (xs ys : List β) (init : α),
      (xs ++ ys).foldl f init = ys.foldl f (xs.foldl f init)
  | [], _, _ => rfl
  | x :: xs, ys, init => foldl_append f xs ys (f init x)

private theorem validUtf8_append (raw₁ raw₂ : List UInt8)
    (h₁ : Spec.IsValidUtf8Bytes raw₁ = true)
    (h₂ : Spec.IsValidUtf8Bytes raw₂ = true) :
    Spec.IsValidUtf8Bytes (raw₁ ++ raw₂) = true := by
  have hR₁ : raw₁.foldl Spec.utf8Step 0 = 0 := nat_eq_of_beq h₁
  unfold Spec.IsValidUtf8Bytes
  rw [foldl_append, hR₁]
  exact h₂

private theorem foldl_replicate_zero :
    ∀ (n : Nat),
      (List.replicate n (0 : UInt8)).foldl Spec.utf8Step 0 = 0
  | 0 => rfl
  | n + 1 => foldl_replicate_zero n

private theorem str_fromZeros_sound : Spec.StrFromZerosSound := by
  intro n
  refine ⟨List.replicate n 0, initBytes?_replicate_init 0 n, ?_⟩
  unfold Spec.IsValidUtf8Bytes
  rw [foldl_replicate_zero n]
  rfl

private theorem initBytes?_inj {bs : List AllocByte} {r₁ r₂ : List UInt8}
    (h₁ : initBytes? bs = some r₁) (h₂ : initBytes? bs = some r₂) :
    r₁ = r₂ := by
  rw [h₁] at h₂
  injection h₂

private theorem str_not_fromBytes_replicate_ff (n : Nat) :
    Spec.AllInitBytes (n + 1)
        (List.replicate (n + 1) (AllocByte.init 0xFF none)) ∧
    ¬ Spec.IsValidUtf8AllocBytes
        (List.replicate (n + 1) (AllocByte.init 0xFF none)) := by
  have hInit := initBytes?_replicate_init 0xFF (n + 1)
  refine ⟨⟨list_length_replicate (n + 1) (AllocByte.init 0xFF none),
      List.replicate (n + 1) 0xFF, hInit⟩,
    fun ⟨raw, hraw, hValid⟩ => ?_⟩
  have hEq : raw = List.replicate (n + 1) 0xFF := initBytes?_inj hraw hInit
  subst hEq
  unfold Spec.IsValidUtf8Bytes at hValid
  have hFold :
      (List.replicate (n + 1) (0xFF : UInt8)).foldl Spec.utf8Step 0 =
        (List.replicate n (0xFF : UInt8)).foldl Spec.utf8Step 8 := rfl
  rw [hFold, foldl_utf8Step_invalid] at hValid
  cases hValid

/-! ### Section 2C Proofs: `Atomic*` Backing Scalars & `UnsafeCell` Laws -/

private theorem checkVal_bool_inv {v : Val} (h : checkVal v .bool = true) :
    ∃ b : Bool, v = .bool b := by
  have hTy := checkVal_iff_ty?.mp h
  cases v with
  | bool b => exact ⟨b, rfl⟩
  | unit | char _ | ordering _ | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _
  | rangeTo _
  | rangeFrom _ | range _ _ | optionVal _ | array _ | bytes _ => cases hTy
  | scalar sv =>
    dsimp only [Val.ty?] at hTy
    cases hWf : sv.wf <;> rw [hWf] at hTy <;> cases hTy
  | enumVal ety idx =>
    dsimp only [Val.ty?] at hTy
    cases hE : (enumAdmitted ety && Nat.blt idx ety.discriminants.length) <;>
      rw [hE] at hTy <;> cases hTy
  | tuple fs =>
    let ⟨_, hEq⟩ := Val.ty?_tuple_some hTy
    cases hEq

private theorem bool_fromZeros (endian : TargetEndian) :
    Spec.IsFromZeros endian .bool :=
  ⟨⟨1, 0⟩, .bool false, rfl, by cases endian <;> rfl, rfl⟩

private theorem bool_intoBytes (endian : TargetEndian) :
    Spec.IsIntoBytes endian .bool := by
  refine ⟨⟨1, 0⟩, rfl, ?_, ?_⟩
  · intro v hv
    let ⟨b, hb⟩ := checkVal_bool_inv hv
    subst hb
    exact ⟨[AllocByte.init (if b then 1 else 0) none], rfl⟩
  · intro v bs hEnc
    unfold encodeVal at hEnc
    cases hcv : checkVal v .bool with
    | false => rw [hcv] at hEnc; cases hEnc
    | true =>
      rw [hcv] at hEnc
      let ⟨b, hb⟩ := checkVal_bool_inv hcv
      subst hb
      dsimp only at hEnc
      injection hEnc with hBs
      subst hBs
      exact ⟨rfl, [if b then 1 else 0], rfl, rfl⟩

private theorem bool_tryFromBytes_sound (endian : TargetEndian) :
    Spec.BoolTryFromBytesSound endian := by
  intro bs raw hbs hraw
  have hrawLen : raw.length = 1 := (initBytes?_length hraw).trans hbs
  cases raw with
  | nil => cases hrawLen
  | cons b rest =>
    cases rest with
    | cons _ _ => cases hrawLen
    | nil =>
      have hDec : decodeUInt endian [b] = b.toNat :=
        decodeUInt_singleton endian b
      have hb256 : b.toNat < 256 := b.toBitVec.isLt
      have hb128 : b.toNat < Nat.pow 2 128 :=
        Nat.lt_trans hb256 (by decide)
      let bits : BitVec 128 := BitVec.ofNat 128 b.toNat
      have hBitsNat : bits.toNat = b.toNat := Nat.mod_eq_of_lt hb128
      have hBitsLt : bits.toNat < intWidthModulus .i8 := by
        rw [hBitsNat]; exact hb256
      have hTrunc : truncateBits .i8 bits = bits :=
        truncateBits_of_toNat_lt hBitsLt
      have hLenBeq : (!Nat.beq bs.length 1) = false := by
        rw [hbs]; rfl
      constructor
      · intro hLt2
        rw [hDec] at hLt2
        unfold decodeVal
        dsimp only [layoutOfTy]
        rw [ite_bool_false hLenBeq, ite_bool_false (rfl : Nat.beq 1 0 = false),
          hraw]
        dsimp only [evalConstLit]
        rw [hDec, show BitVec.ofNat 128 b.toNat = bits from rfl,
          hTrunc, ite_bool_false (bv128_bne_self_eq_false bits), hBitsNat]
        cases hb0 : b.toNat with
        | zero => exact ⟨false, rfl, rfl⟩
        | succ k =>
          rw [hb0] at hLt2
          cases hk : k with
          | zero => exact ⟨true, rfl, rfl⟩
          | succ m =>
            rw [hk] at hLt2
            exact False.elim
              (Nat.not_lt_zero m
                (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hLt2)))
      · intro hGe2
        rw [hDec] at hGe2
        unfold decodeVal
        dsimp only [layoutOfTy]
        rw [ite_bool_false hLenBeq, ite_bool_false (rfl : Nat.beq 1 0 = false),
          hraw]
        dsimp only [evalConstLit]
        rw [hDec, show BitVec.ofNat 128 b.toNat = bits from rfl,
          hTrunc, ite_bool_false (bv128_bne_self_eq_false bits), hBitsNat]
        have hU8Nat : (UInt8.ofNat b.toNat).toNat = b.toNat :=
          Nat.mod_eq_of_lt hb256
        have hNe0 : (UInt8.ofNat b.toNat == 0) = false := by
          cases hEq0 : (UInt8.ofNat b.toNat == 0) with
          | false => rfl
          | true =>
            have hNat0 : b.toNat = 0 := by
              rw [← hU8Nat]
              exact congrArg UInt8.toNat (eq_of_beq hEq0)
            rw [hNat0] at hGe2
            exact False.elim (Nat.not_le_of_gt (by decide : 0 < 2) hGe2)
        have hNe1 : (UInt8.ofNat b.toNat == 1) = false := by
          cases hEq1 : (UInt8.ofNat b.toNat == 1) with
          | false => rfl
          | true =>
            have hNat1 : b.toNat = 1 := by
              rw [← hU8Nat]
              exact congrArg UInt8.toNat (eq_of_beq hEq1)
            rw [hNat1] at hGe2
            exact False.elim (Nat.not_le_of_gt (by decide : 1 < 2) hGe2)
        rw [ite_bool_false hNe0, ite_bool_false hNe1]

private theorem bool_not_fromBytes (endian : TargetEndian) :
    decodeVal endian .bool [.init 0x02 none] = .error .undefined ∧
    ¬ Spec.IsFromBytes endian .bool := by
  have hBad : decodeVal endian .bool [.init 0x02 none] = .error .undefined := by
    cases endian <;> rfl
  refine ⟨hBad, fun ⟨layout, hLay, hAll⟩ => ?_⟩
  injection hLay with hLayEq
  subst hLayEq
  let ⟨_, hOk, _⟩ := hAll [.init 0x02 none] [0x02] rfl rfl
  rw [hBad] at hOk
  cases hOk

private theorem int_fromBytes (endian : TargetEndian) (w : IntWidth)
    (s : Bool) : Spec.IsFromBytes endian (.int w s) := by
  refine ⟨intLayout w, rfl, fun bs raw hbs hraw => ?_⟩
  have hrawLen : raw.length = w.byteSize :=
    (initBytes?_length hraw).trans (hbs.trans (intLayout_size_eq_byteSize w))
  have hDecLt : decodeUInt endian raw < intWidthModulus w := by
    have h := decodeUInt_lt endian raw
    rw [hrawLen, two_pow_eight_mul_byteSize w] at h
    exact h
  have hDecLt128 : decodeUInt endian raw < Nat.pow 2 128 :=
    Nat.lt_of_lt_of_le hDecLt (intWidthModulus_le_128 w)
  let bits : BitVec 128 := BitVec.ofNat 128 (decodeUInt endian raw)
  have hBitsNat : bits.toNat = decodeUInt endian raw :=
    Nat.mod_eq_of_lt hDecLt128
  have hBitsLt : bits.toNat < intWidthModulus w := by
    rw [hBitsNat]; exact hDecLt
  have hTrunc : truncateBits w bits = bits :=
    truncateBits_of_toNat_lt hBitsLt
  have hLenBeq : (!Nat.beq bs.length (intLayout w).size) = false := by
    rw [hbs, Anneal.InitLemmas.nat_beq_refl]
    rfl
  unfold decodeVal
  dsimp only [layoutOfTy]
  rw [ite_bool_false hLenBeq, ite_bool_false (intLayout_size_beq_zero w),
    hraw]
  dsimp only [evalConstLit]
  rw [show BitVec.ofNat 128 (decodeUInt endian raw) = bits from rfl,
    hTrunc, ite_bool_false (bv128_bne_self_eq_false bits)]
  exact ⟨.scalar ⟨w, s, bits⟩, rfl, checkVal_scalar_of_toNat_lt hBitsLt⟩

private theorem int_fromZeros (endian : TargetEndian) (w : IntWidth)
    (s : Bool) : Spec.IsFromZeros endian (.int w s) := by
  let ⟨layout, hLay, hAll⟩ := int_fromBytes endian w s
  let ⟨v, hDec, hCv⟩ :=
    hAll (List.replicate layout.size (AllocByte.init 0 none))
      (List.replicate layout.size 0)
      (list_length_replicate layout.size (AllocByte.init 0 none))
      (initBytes?_replicate_init 0 layout.size)
  exact ⟨layout, v, hLay, hDec, hCv⟩

private theorem int_intoBytes (endian : TargetEndian) (w : IntWidth)
    (s : Bool) : Spec.IsIntoBytes endian (.int w s) := by
  refine ⟨intLayout w, rfl, ?_, ?_⟩
  · intro v hv
    let ⟨bits, hvEq, _⟩ := checkVal_int_iff.mp hv
    subst hvEq
    refine ⟨(encodeUInt endian w.byteSize bits.toNat).map
      (fun b => AllocByte.init b none), ?_⟩
    unfold encodeVal
    rw [hv]
    rfl
  · intro v bs hEnc
    unfold encodeVal at hEnc
    cases hcv : checkVal v (.int w s) with
    | false => rw [hcv] at hEnc; cases hEnc
    | true =>
      rw [hcv] at hEnc
      let ⟨bits, hvEq, _⟩ := checkVal_int_iff.mp hcv
      subst hvEq
      dsimp only at hEnc
      injection hEnc with hBs
      subst hBs
      refine ⟨?_, encodeUInt endian w.byteSize bits.toNat,
        initBytes?_map_init (encodeUInt endian w.byteSize bits.toNat), rfl⟩
      rw [list_length_map, encodeUInt_length, intLayout_size_eq_byteSize w]

/-- The `impls.rs:468-492` argument: a 1-byte layout whose size is a multiple
of its alignment has alignment 1, since `1 % 2 ^ (a + 1) = 1`. -/
private theorem one_byte_align_one (l : LayoutData) (hs : l.size = 1)
    (hm : Spec.SizeMultipleOfAlign l) : l.alignLog2 = 0 := by
  unfold Spec.SizeMultipleOfAlign at hm
  rw [hs] at hm
  cases ha : l.alignLog2 with
  | zero => rfl
  | succ a =>
    rw [ha] at hm
    have hpos : 0 < Nat.pow 2 a := Nat.two_pow_pos a
    have h2 : 1 < Nat.pow 2 (a + 1) := by
      change 1 < Nat.pow 2 a * 2
      rw [Nat.mul_two]
      exact Nat.lt_of_lt_of_le (by decide : 1 < 1 + 1)
        (Nat.add_le_add hpos hpos)
    have h1 : 1 % Nat.pow 2 (a + 1) = 1 := Nat.mod_eq_of_lt h2
    exact absurd (h1.symm.trans hm) (by decide)

private theorem int_multibyte_not_unaligned (w : IntWidth) (s : Bool)
    (hw : w ≠ .i8) :
    (∃ layout, layoutOfTy (.int w s) = some layout ∧ 0 < layout.alignLog2) ∧
    ¬ Spec.IsUnaligned (.int w s) := by
  cases w with
  | i8 => exact False.elim (hw rfl)
  | i16 =>
    refine ⟨⟨⟨2, 1⟩, rfl, by decide⟩, fun ⟨_, hLay, hZ⟩ => ?_⟩
    injection hLay with hEq; subst hEq; cases hZ
  | i32 =>
    refine ⟨⟨⟨4, 2⟩, rfl, by decide⟩, fun ⟨_, hLay, hZ⟩ => ?_⟩
    injection hLay with hEq; subst hEq; cases hZ
  | i64 =>
    refine ⟨⟨⟨8, 3⟩, rfl, by decide⟩, fun ⟨_, hLay, hZ⟩ => ?_⟩
    injection hLay with hEq; subst hEq; cases hZ
  | i128 =>
    refine ⟨⟨⟨16, 4⟩, rfl, by decide⟩, fun ⟨_, hLay, hZ⟩ => ?_⟩
    injection hLay with hEq; subst hEq; cases hZ
  | isize =>
    refine ⟨⟨⟨8, 3⟩, rfl, by decide⟩, fun ⟨_, hLay, hZ⟩ => ?_⟩
    injection hLay with hEq; subst hEq; cases hZ

private theorem uint8_ofNat_toNat (b : UInt8) : UInt8.ofNat b.toNat = b := by
  cases b with
  | ofBitVec bv =>
    exact congrArg UInt8.ofBitVec
      (bitVec_eq_of_toNat_eq (Nat.mod_eq_of_lt bv.isLt))

/-! ### Section 2A Proofs: IEEE `f32`/`f64` Byte Validity & Alignment -/

private theorem float_fromBytes (fw : Spec.FloatWidth) :
    Spec.FloatFromBytesSound fw := by
  intro endian bs raw hbs hraw
  have hrawLen : raw.length = (Spec.floatLayout fw).size :=
    (initBytes?_length hraw).trans hbs
  refine ⟨⟨hbs, raw, hraw⟩, ?_, ?_⟩
  · have h := decodeUInt_lt endian raw
    rw [hrawLen] at h
    exact h
  · have h := encodeUInt_decodeUInt endian raw
    rw [hrawLen] at h
    exact h

private theorem float_intoBytes (fw : Spec.FloatWidth) :
    Spec.FloatIntoBytesSound fw := by
  intro endian bits hLt
  refine ⟨⟨?_, _, initBytes?_map_init _⟩, ?_⟩
  · rw [list_length_map, encodeUInt_length]
  · rw [decodeUInt_encodeUInt]
    exact Nat.mod_eq_of_lt hLt

private theorem float_laws (fw : Spec.FloatWidth) :
    Spec.FloatValidBytes fw (Spec.zeroAllocBytes (Spec.floatLayout fw).size) ∧
    Spec.FloatFromBytesSound fw ∧
    (∀ endian : TargetEndian,
      Spec.FloatValidBytes fw
        ((encodeUInt endian (Spec.floatLayout fw).size
          (Spec.floatQuietNanBits fw)).map
          (fun b => AllocByte.init b none)) ∧
      Spec.FloatValidBytes fw
        ((encodeUInt endian (Spec.floatLayout fw).size
          (Spec.floatSignalingNanBits fw)).map
          (fun b => AllocByte.init b none))) ∧
    Spec.FloatIntoBytesSound fw ∧
    Spec.floatQuietNanBits fw <
      Nat.pow 2 (8 * (Spec.floatLayout fw).size) ∧
    Spec.floatSignalingNanBits fw <
      Nat.pow 2 (8 * (Spec.floatLayout fw).size) ∧
    (∀ bs : List AllocByte,
      AllocByte.uninit ∈ bs → ¬ Spec.FloatValidBytes fw bs) ∧
    0 < (Spec.floatLayout fw).alignLog2 := by
  refine ⟨?_, float_fromBytes fw, ?_, float_intoBytes fw, ?_, ?_, ?_, ?_⟩
  · exact ⟨list_length_replicate (Spec.floatLayout fw).size
        (AllocByte.init 0 none),
      List.replicate (Spec.floatLayout fw).size 0,
      initBytes?_replicate_init 0 (Spec.floatLayout fw).size⟩
  · intro endian
    constructor
    · refine ⟨?_, _, initBytes?_map_init _⟩
      rw [list_length_map, encodeUInt_length]
    · refine ⟨?_, _, initBytes?_map_init _⟩
      rw [list_length_map, encodeUInt_length]
  · cases fw <;> decide
  · cases fw <;> decide
  · intro bs hMem ⟨_, _, hraw⟩
    exact not_mem_uninit_of_initBytes? hraw hMem
  · cases fw <;> decide

/-! ### Section 2B Proofs: `str` `IntoBytes` via `u8` `encodeVal` -/

private theorem u8_encodeVal (endian : TargetEndian) (b : UInt8) :
    encodeVal endian (.int .i8 false)
        (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩) =
      .ok [AllocByte.init b none] := by
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hb128 : b.toNat < Nat.pow 2 128 := Nat.lt_trans hb (by decide)
  have hBits : (BitVec.ofNat 128 b.toNat).toNat = b.toNat :=
    Nat.mod_eq_of_lt hb128
  have hcv : checkVal (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)
      (.int .i8 false) = true :=
    checkVal_scalar_of_toNat_lt (by rw [hBits]; exact hb)
  have hNot : (!checkVal (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)
      (.int .i8 false)) = false := by
    rw [hcv]
    rfl
  unfold encodeVal
  rw [ite_bool_false hNot]
  change (Except.ok ((encodeUInt endian 1 (BitVec.ofNat 128 b.toNat).toNat).map
      (fun b => AllocByte.init b none)) : Except FaultKind (List AllocByte)) = _
  rw [hBits, encodeUInt_singleton]
  have hMod : b.toNat.mod 256 = b.toNat := Nat.mod_eq_of_lt hb
  rw [hMod, uint8_ofNat_toNat]
  rfl

private theorem str_intoBytes_sound : Spec.StrIntoBytesSound :=
  ⟨u8_encodeVal,
    fun raw hValid => ⟨raw, initBytes?_map_init raw, hValid⟩,
    ⟨⟨1, 0⟩, rfl, rfl⟩⟩

/-! ### Section 2B+: `Trusted.MirSemantics` `validUtf8Bytes` /
`strSliceUtf8InMem` & `core::str` Boundary Proofs via `Anneal.Codec.Utf` -/

private theorem succ_le_of_le_of_beq_false {c n : Nat} (hLe : c ≤ n)
    (hBeq : Nat.beq n c = false) : c + 1 ≤ n :=
  Nat.lt_of_le_of_ne hLe (fun hEq => by
    rw [← hEq, Anneal.InitLemmas.nat_beq_refl c] at hBeq
    cases hBeq)

private theorem inByteRange_false_of_lt_lo {lo hi : Nat} {b : UInt8}
    (hLt : b.toNat < lo) : Spec.inByteRange lo hi b = false := by
  unfold Spec.inByteRange
  rw [nat_ble_false_of_lt hLt]
  rfl

private theorem inByteRange_true_of_bounds {lo hi : Nat} {b : UInt8}
    (hLo : lo ≤ b.toNat) (hHi : b.toNat ≤ hi) :
    Spec.inByteRange lo hi b = true := by
  unfold Spec.inByteRange
  rw [(Anneal.InitLemmas.nat_ble_iff lo b.toNat).mpr hLo,
      (Anneal.InitLemmas.nat_ble_iff b.toNat hi).mpr hHi]
  rfl

private inductive StateMatch : Nat → Anneal.Codec.Utf.Utf8State → Prop where
  | m0 : StateMatch 0 .ready
  | m1 (acc : Nat) : StateMatch 1 (.need1 acc)
  | m2 (acc : Nat) : StateMatch 2 (.need2 0xA0 0xBF acc)
  | m3 (acc : Nat) : StateMatch 3 (.need2 0x80 0xBF acc)
  | m4 (acc : Nat) : StateMatch 4 (.need2 0x80 0x9F acc)
  | m5 (acc : Nat) : StateMatch 5 (.need3 0x90 0xBF acc)
  | m6 (acc : Nat) : StateMatch 6 (.need3 0x80 0xBF acc)
  | m7 (acc : Nat) : StateMatch 7 (.need3 0x80 0x8F acc)
  | m8 : StateMatch 8 .err

private theorem stateMatch_readout {s : Nat} {cs : Anneal.Codec.Utf.Utf8State}
    (h : StateMatch s cs) :
    Nat.beq s 0 = Anneal.Codec.Utf.isReadyUtf8State cs := by
  cases h <;> rfl

private theorem stateMatch_step {s : Nat} {cs : Anneal.Codec.Utf.Utf8State}
    (b : UInt8) (h : StateMatch s cs) :
    StateMatch (Spec.utf8Step s b)
      (Anneal.Codec.Utf.utf8StepState cs b).1 := by
  cases h with
  | m8 => exact .m8
  | m1 acc =>
    have hs : Spec.utf8Step 1 b =
        (if Nat.ble 0x80 b.toNat && Nat.ble b.toNat 0xBF then 0 else 8) := rfl
    rw [hs]
    dsimp only [Anneal.Codec.Utf.utf8StepState]
    cases (Nat.ble 0x80 b.toNat && Nat.ble b.toNat 0xBF) with
    | true => exact .m0
    | false => exact .m8
  | m2 acc =>
    have hs : Spec.utf8Step 2 b =
        (if Nat.ble 0xA0 b.toNat && Nat.ble b.toNat 0xBF then 1 else 8) := rfl
    rw [hs]
    dsimp only [Anneal.Codec.Utf.utf8StepState]
    cases (Nat.ble 0xA0 b.toNat && Nat.ble b.toNat 0xBF) with
    | true => exact .m1 _
    | false => exact .m8
  | m3 acc =>
    have hs : Spec.utf8Step 3 b =
        (if Nat.ble 0x80 b.toNat && Nat.ble b.toNat 0xBF then 1 else 8) := rfl
    rw [hs]
    dsimp only [Anneal.Codec.Utf.utf8StepState]
    cases (Nat.ble 0x80 b.toNat && Nat.ble b.toNat 0xBF) with
    | true => exact .m1 _
    | false => exact .m8
  | m4 acc =>
    have hs : Spec.utf8Step 4 b =
        (if Nat.ble 0x80 b.toNat && Nat.ble b.toNat 0x9F then 1 else 8) := rfl
    rw [hs]
    dsimp only [Anneal.Codec.Utf.utf8StepState]
    cases (Nat.ble 0x80 b.toNat && Nat.ble b.toNat 0x9F) with
    | true => exact .m1 _
    | false => exact .m8
  | m5 acc =>
    have hs : Spec.utf8Step 5 b =
        (if Nat.ble 0x90 b.toNat && Nat.ble b.toNat 0xBF then 3 else 8) := rfl
    rw [hs]
    dsimp only [Anneal.Codec.Utf.utf8StepState]
    cases (Nat.ble 0x90 b.toNat && Nat.ble b.toNat 0xBF) with
    | true => exact .m3 _
    | false => exact .m8
  | m6 acc =>
    have hs : Spec.utf8Step 6 b =
        (if Nat.ble 0x80 b.toNat && Nat.ble b.toNat 0xBF then 3 else 8) := rfl
    rw [hs]
    dsimp only [Anneal.Codec.Utf.utf8StepState]
    cases (Nat.ble 0x80 b.toNat && Nat.ble b.toNat 0xBF) with
    | true => exact .m3 _
    | false => exact .m8
  | m7 acc =>
    have hs : Spec.utf8Step 7 b =
        (if Nat.ble 0x80 b.toNat && Nat.ble b.toNat 0x8F then 3 else 8) := rfl
    rw [hs]
    dsimp only [Anneal.Codec.Utf.utf8StepState]
    cases (Nat.ble 0x80 b.toNat && Nat.ble b.toNat 0x8F) with
    | true => exact .m3 _
    | false => exact .m8
  | m0 =>
    have h0Step : Spec.utf8Step 0 b =
        (if Nat.ble b.toNat 0x7F then 0
        else if Spec.inByteRange 0xC2 0xDF b then 1
        else if Nat.beq b.toNat 0xE0 then 2
        else if Spec.inByteRange 0xE1 0xEC b ||
            Spec.inByteRange 0xEE 0xEF b then 3
        else if Nat.beq b.toNat 0xED then 4
        else if Nat.beq b.toNat 0xF0 then 5
        else if Spec.inByteRange 0xF1 0xF3 b then 6
        else if Nat.beq b.toNat 0xF4 then 7
        else 8) := rfl
    rw [h0Step]
    dsimp only [Anneal.Codec.Utf.utf8StepState]
    cases h80 : Nat.blt b.toNat 0x80 with
    | true =>
      have hLe7F : b.toNat ≤ 0x7F :=
        Nat.le_of_lt_succ ((Anneal.InitLemmas.nat_blt_iff b.toNat 0x80).mp h80)
      rw [ite_bool_true
        ((Anneal.InitLemmas.nat_ble_iff b.toNat 0x7F).mpr hLe7F)]
      exact .m0
    | false =>
      have hGe80 : 0x80 ≤ b.toNat :=
        (Anneal.InitLemmas.nat_blt_false_iff b.toNat 0x80).mp h80
      rw [ite_bool_false (nat_ble_false_of_lt hGe80)]
      cases hC2 : Nat.blt b.toNat 0xC2 with
      | true =>
        have hLtC2 : b.toNat < 0xC2 :=
          (Anneal.InitLemmas.nat_blt_iff b.toNat 0xC2).mp hC2
        have hLtE0 : b.toNat < 0xE0 := Nat.lt_trans hLtC2 (by decide)
        have hLtE1 : b.toNat < 0xE1 := Nat.lt_trans hLtC2 (by decide)
        have hLtEE : b.toNat < 0xEE := Nat.lt_trans hLtC2 (by decide)
        have hLtED : b.toNat < 0xED := Nat.lt_trans hLtC2 (by decide)
        have hLtF0 : b.toNat < 0xF0 := Nat.lt_trans hLtC2 (by decide)
        have hLtF1 : b.toNat < 0xF1 := Nat.lt_trans hLtC2 (by decide)
        have hLtF4 : b.toNat < 0xF4 := Nat.lt_trans hLtC2 (by decide)
        rw [inByteRange_false_of_lt_lo hLtC2,
            nat_beq_false_of_ne (Nat.ne_of_lt hLtE0),
            inByteRange_false_of_lt_lo hLtE1,
            inByteRange_false_of_lt_lo hLtEE,
            nat_beq_false_of_ne (Nat.ne_of_lt hLtED),
            nat_beq_false_of_ne (Nat.ne_of_lt hLtF0),
            inByteRange_false_of_lt_lo hLtF1,
            nat_beq_false_of_ne (Nat.ne_of_lt hLtF4)]
        exact .m8
      | false =>
        have hGeC2 : 0xC2 ≤ b.toNat :=
          (Anneal.InitLemmas.nat_blt_false_iff b.toNat 0xC2).mp hC2
        dsimp only [Anneal.Codec.Utf.utf8LeadStep]
        cases hDF : Nat.ble b.toNat 0xDF with
        | true =>
          rw [inByteRange_true_of_bounds hGeC2 (nat_le_of_ble hDF)]
          exact .m1 _
        | false =>
          have hGeE0 : 0xE0 ≤ b.toNat :=
            (Anneal.InitLemmas.nat_ble_false_iff b.toNat 0xDF).mp hDF
          rw [inByteRange_false_of_gt_hi hGeE0]
          cases hE0 : Nat.beq b.toNat 0xE0 with
          | true => exact .m2 0
          | false =>
            have hGeE1 : 0xE1 ≤ b.toNat :=
              succ_le_of_le_of_beq_false hGeE0 hE0
            cases hEC : Nat.ble b.toNat 0xEC with
            | true =>
              rw [inByteRange_true_of_bounds hGeE1 (nat_le_of_ble hEC)]
              exact .m3 _
            | false =>
              have hGeED : 0xED ≤ b.toNat :=
                (Anneal.InitLemmas.nat_ble_false_iff b.toNat 0xEC).mp hEC
              rw [inByteRange_false_of_gt_hi hGeED]
              cases hED : Nat.beq b.toNat 0xED with
              | true =>
                have hEqED : b.toNat = 0xED := nat_eq_of_beq hED
                have hLtEE : b.toNat < 0xEE := by rw [hEqED]; decide
                rw [inByteRange_false_of_lt_lo hLtEE]
                exact .m4 13
              | false =>
                have hGeEE : 0xEE ≤ b.toNat :=
                  succ_le_of_le_of_beq_false hGeED hED
                cases hEF : Nat.ble b.toNat 0xEF with
                | true =>
                  rw [inByteRange_true_of_bounds hGeEE (nat_le_of_ble hEF)]
                  exact .m3 _
                | false =>
                  have hGeF0 : 0xF0 ≤ b.toNat :=
                    (Anneal.InitLemmas.nat_ble_false_iff b.toNat 0xEF).mp hEF
                  rw [inByteRange_false_of_gt_hi hGeF0]
                  cases hF0 : Nat.beq b.toNat 0xF0 with
                  | true => exact .m5 0
                  | false =>
                    have hGeF1 : 0xF1 ≤ b.toNat :=
                      succ_le_of_le_of_beq_false hGeF0 hF0
                    cases hF3 : Nat.ble b.toNat 0xF3 with
                    | true =>
                      rw [inByteRange_true_of_bounds hGeF1 (nat_le_of_ble hF3)]
                      exact .m6 _
                    | false =>
                      have hGeF4 : 0xF4 ≤ b.toNat :=
                        (Anneal.InitLemmas.nat_ble_false_iff b.toNat 0xF3).mp
                          hF3
                      rw [inByteRange_false_of_gt_hi hGeF4]
                      cases hF4 : Nat.beq b.toNat 0xF4 with
                      | true => exact .m7 4
                      | false => exact .m8

private theorem stateMatch_foldl :
    ∀ (raw : List UInt8) {s : Nat} {cs : Anneal.Codec.Utf.Utf8State},
      StateMatch s cs →
      StateMatch (raw.foldl Spec.utf8Step s)
        (Anneal.Codec.Utf.runUtf8State cs raw)
  | [], _, _, h => h
  | b :: rest, _, _, h =>
    stateMatch_foldl rest (stateMatch_step b h)

private theorem specValidUtf8_eq_codecValidUtf8 (raw : List UInt8) :
    Spec.IsValidUtf8Bytes raw = Anneal.Codec.Utf.validUtf8Bytes raw :=
  stateMatch_readout (stateMatch_foldl raw .m0)

private noncomputable def utf8StateGo (st : Anneal.Codec.Utf.Utf8State)
    (bs : List UInt8) : Bool :=
  match st with
  | .ready         => Trusted.MirSemantics.validUtf8Go 0 0x80 0xBF bs
  | .need1 _       => Trusted.MirSemantics.validUtf8Go 1 0x80 0xBF bs
  | .need2 lo hi _ => Trusted.MirSemantics.validUtf8Go 2 lo hi bs
  | .need3 lo hi _ => Trusted.MirSemantics.validUtf8Go 3 lo hi bs
  | .err           => false

private theorem utf8StateGo_ready_lead (n : Nat) (rest : List UInt8)
    (hGe80 : Nat.blt n 0x80 = false) (hGeC2 : Nat.blt n 0xC2 = false) :
    utf8StateGo (Anneal.Codec.Utf.utf8LeadStep n) rest =
      (if Nat.blt n 0x80 then Trusted.MirSemantics.validUtf8Go 0 0x80 0xBF rest
       else if Nat.ble 0xC2 n && Nat.ble n 0xDF then
         Trusted.MirSemantics.validUtf8Go 1 0x80 0xBF rest
       else if Nat.beq n 0xE0 then
         Trusted.MirSemantics.validUtf8Go 2 0xA0 0xBF rest
       else if Nat.beq n 0xED then
         Trusted.MirSemantics.validUtf8Go 2 0x80 0x9F rest
       else if Nat.ble 0xE1 n && Nat.ble n 0xEF then
         Trusted.MirSemantics.validUtf8Go 2 0x80 0xBF rest
       else if Nat.beq n 0xF0 then
         Trusted.MirSemantics.validUtf8Go 3 0x90 0xBF rest
       else if Nat.ble 0xF1 n && Nat.ble n 0xF3 then
         Trusted.MirSemantics.validUtf8Go 3 0x80 0xBF rest
       else if Nat.beq n 0xF4 then
         Trusted.MirSemantics.validUtf8Go 3 0x80 0x8F rest
       else false) := by
  have hC2 : 0xC2 ≤ n := (Anneal.InitLemmas.nat_blt_false_iff n 0xC2).mp hGeC2
  rw [hGe80, (Anneal.InitLemmas.nat_ble_iff 0xC2 n).mpr hC2, Bool.true_and]
  dsimp only [Anneal.Codec.Utf.utf8LeadStep]
  cases hDF : Nat.ble n 0xDF with
  | true => rfl
  | false =>
    have hE0Le : 0xE0 ≤ n :=
      (Anneal.InitLemmas.nat_ble_false_iff n 0xDF).mp hDF
    cases hE0 : Nat.beq n 0xE0 with
    | true => rfl
    | false =>
      have hE1Le : 0xE1 ≤ n := succ_le_of_le_of_beq_false hE0Le hE0
      rw [(Anneal.InitLemmas.nat_ble_iff 0xE1 n).mpr hE1Le, Bool.true_and]
      cases hEC : Nat.ble n 0xEC with
      | true =>
        have hLeEC : n ≤ 0xEC := (Anneal.InitLemmas.nat_ble_iff n 0xEC).mp hEC
        have hLtED : n < 0xED := Nat.lt_of_le_of_lt hLeEC (by decide)
        have hLeEF : n ≤ 0xEF := Nat.le_trans hLeEC (by decide)
        rw [nat_beq_false_of_ne (Nat.ne_of_lt hLtED),
            (Anneal.InitLemmas.nat_ble_iff n 0xEF).mpr hLeEF]
        rfl
      | false =>
        have hEDLe : 0xED ≤ n :=
          (Anneal.InitLemmas.nat_ble_false_iff n 0xEC).mp hEC
        cases hED : Nat.beq n 0xED with
        | true => rfl
        | false =>
          cases hEF : Nat.ble n 0xEF with
          | true => rfl
          | false =>
            have hF0Le : 0xF0 ≤ n :=
              (Anneal.InitLemmas.nat_ble_false_iff n 0xEF).mp hEF
            cases hF0 : Nat.beq n 0xF0 with
            | true => rfl
            | false =>
              have hF1Le : 0xF1 ≤ n := succ_le_of_le_of_beq_false hF0Le hF0
              rw [(Anneal.InitLemmas.nat_ble_iff 0xF1 n).mpr hF1Le,
                  Bool.true_and]
              cases hF3 : Nat.ble n 0xF3 with
              | true => rfl
              | false => cases Nat.beq n 0xF4 <;> rfl

private theorem utf8StateGo_step (st : Anneal.Codec.Utf.Utf8State) (b : UInt8)
    (rest : List UInt8) :
    utf8StateGo (Anneal.Codec.Utf.utf8StepState st b).1 rest =
      utf8StateGo st (b :: rest) := by
  cases st with
  | err => rfl
  | need1 acc =>
    dsimp only [Anneal.Codec.Utf.utf8StepState, utf8StateGo,
      Trusted.MirSemantics.validUtf8Go]
    cases Nat.ble 0x80 b.toNat && Nat.ble b.toNat 0xBF <;> rfl
  | need2 lo hi acc =>
    dsimp only [Anneal.Codec.Utf.utf8StepState, utf8StateGo,
      Trusted.MirSemantics.validUtf8Go]
    cases Nat.ble lo b.toNat && Nat.ble b.toNat hi <;> rfl
  | need3 lo hi acc =>
    dsimp only [Anneal.Codec.Utf.utf8StepState, utf8StateGo,
      Trusted.MirSemantics.validUtf8Go]
    cases Nat.ble lo b.toNat && Nat.ble b.toNat hi <;> rfl
  | ready =>
    dsimp only [Anneal.Codec.Utf.utf8StepState, utf8StateGo,
      Trusted.MirSemantics.validUtf8Go]
    cases h80 : Nat.blt b.toNat 0x80 with
    | true => rfl
    | false =>
      cases hC2 : Nat.blt b.toNat 0xC2 with
      | true =>
        have hLtC2 : b.toNat < 0xC2 :=
          (Anneal.InitLemmas.nat_blt_iff b.toNat 0xC2).mp hC2
        have hLtE0 : b.toNat < 0xE0 := Nat.lt_trans hLtC2 (by decide)
        have hLtE1 : b.toNat < 0xE1 := Nat.lt_trans hLtC2 (by decide)
        have hLtED : b.toNat < 0xED := Nat.lt_trans hLtC2 (by decide)
        have hLtF0 : b.toNat < 0xF0 := Nat.lt_trans hLtC2 (by decide)
        have hLtF1 : b.toNat < 0xF1 := Nat.lt_trans hLtC2 (by decide)
        have hLtF4 : b.toNat < 0xF4 := Nat.lt_trans hLtC2 (by decide)
        rw [(Anneal.InitLemmas.nat_ble_false_iff 0xC2 b.toNat).mpr hLtC2,
            Bool.false_and,
            nat_beq_false_of_ne (Nat.ne_of_lt hLtE0),
            nat_beq_false_of_ne (Nat.ne_of_lt hLtED),
            (Anneal.InitLemmas.nat_ble_false_iff 0xE1 b.toNat).mpr hLtE1,
            Bool.false_and,
            nat_beq_false_of_ne (Nat.ne_of_lt hLtF0),
            (Anneal.InitLemmas.nat_ble_false_iff 0xF1 b.toNat).mpr hLtF1,
            Bool.false_and,
            nat_beq_false_of_ne (Nat.ne_of_lt hLtF4)]
        rfl
      | false =>
        have h := utf8StateGo_ready_lead b.toNat rest h80 hC2
        rw [h80] at h
        exact h

private theorem runUtf8State_eq_utf8StateGo :
    ∀ (bs : List UInt8) (st : Anneal.Codec.Utf.Utf8State),
      Anneal.Codec.Utf.isReadyUtf8State
        (Anneal.Codec.Utf.runUtf8State st bs) = utf8StateGo st bs
  | [], st => by cases st <;> rfl
  | b :: rest, st => by
    dsimp only [Anneal.Codec.Utf.runUtf8State, List.foldl]
    have hIH :=
      runUtf8State_eq_utf8StateGo rest (Anneal.Codec.Utf.utf8StepState st b).1
    dsimp only [Anneal.Codec.Utf.runUtf8State] at hIH
    rw [hIH, utf8StateGo_step st b rest]

private theorem codecValidUtf8_eq_mirValidUtf8 (raw : List UInt8) :
    Anneal.Codec.Utf.validUtf8Bytes raw =
      Trusted.MirSemantics.validUtf8Bytes raw :=
  runUtf8State_eq_utf8StateGo raw .ready

private theorem specValidUtf8_eq_mirValidUtf8 (raw : List UInt8) :
    Spec.IsValidUtf8Bytes raw = Trusted.MirSemantics.validUtf8Bytes raw :=
  (specValidUtf8_eq_codecValidUtf8 raw).trans
    (codecValidUtf8_eq_mirValidUtf8 raw)

private theorem validUtf8AllocBytes_iff_mir (bs : List AllocByte) :
    Spec.IsValidUtf8AllocBytes bs ↔
      ∃ raw : List UInt8,
        initBytes? bs = some raw ∧
        Trusted.MirSemantics.validUtf8Bytes raw = true := by
  constructor
  · intro ⟨raw, hInit, hVal⟩
    rw [specValidUtf8_eq_mirValidUtf8] at hVal
    exact ⟨raw, hInit, hVal⟩
  · intro ⟨raw, hInit, hVal⟩
    rw [← specValidUtf8_eq_mirValidUtf8] at hVal
    exact ⟨raw, hInit, hVal⟩

private theorem drop_take_length_eq {α : Type} :
    ∀ (xs : List α) (off k : Nat),
      off + k ≤ xs.length → ((xs.drop off).take k).length = k
  | _, 0, 0, _ => rfl
  | [], 0, _ + 1, h => nomatch h
  | _ :: rest, 0, k + 1, h => by
    rw [Nat.zero_add] at h
    exact congrArg Nat.succ
      (drop_take_length_eq rest 0 k
        (by rw [Nat.zero_add]; exact Nat.le_of_succ_le_succ h))
  | [], _ + 1, _, h => by
    rw [Nat.succ_add] at h
    nomatch h
  | _ :: rest, off + 1, k, h => by
    rw [Nat.succ_add] at h
    exact drop_take_length_eq rest off k (Nat.le_of_succ_le_succ h)

private theorem take_zero_nil {α : Type} (xs : List α) : xs.take 0 = [] := by
  cases xs <;> rfl

private theorem str_slice_utf8_in_mem_sound : Spec.StrSliceUtf8InMemSound := by
  intro m p aid a len hAid hFind hBounds
  unfold Trusted.MirSemantics.strSliceUtf8InMem
  cases hZero : Nat.beq len.toNat 0 with
  | true =>
    have hLen0 : len.toNat = 0 := nat_eq_of_beq hZero
    rw [hLen0, take_zero_nil]
    exact ⟨fun _ => ⟨[], rfl, rfl⟩, fun _ => rfl⟩
  | false =>
    rw [ite_bool_false (rfl : false = false)]
    rw [hAid]
    dsimp only
    rw [hFind]
    dsimp only
    let slice := (a.bytes.drop p.offsetBytes.toNat).take len.toNat
    have hLenEq : slice.length = len.toNat :=
      drop_take_length_eq a.bytes p.offsetBytes.toNat len.toNat hBounds
    have hNotNe : (!Nat.beq slice.length len.toNat) = false := by
      rw [hLenEq, Anneal.InitLemmas.nat_beq_refl]
      rfl
    rw [ite_bool_false hNotNe]
    cases hInit : initBytes? slice with
    | none =>
      exact ⟨fun h => Bool.noConfusion h,
        fun ⟨_, hraw, _⟩ => by rw [hInit] at hraw; cases hraw⟩
    | some raw =>
      dsimp only
      constructor
      · intro hMir
        rw [← specValidUtf8_eq_mirValidUtf8] at hMir
        exact ⟨raw, hInit, hMir⟩
      · intro ⟨raw', hraw', hSpec⟩
        have hEq : raw' = raw := initBytes?_inj hraw' hInit
        subst hEq
        rw [← specValidUtf8_eq_mirValidUtf8]
        exact hSpec

private theorem isUtf8ContByte_eq_inByteRange (b : UInt8) :
    Anneal.Codec.Utf.isUtf8ContByte b = Spec.inByteRange 0x80 0xBF b := by
  unfold Anneal.Codec.Utf.isUtf8ContByte Spec.inByteRange
  cases hLt : Nat.blt b.toNat 0xC0 with
  | true =>
    have hLe : b.toNat ≤ 0xBF :=
      Nat.le_of_lt_succ ((Anneal.InitLemmas.nat_blt_iff b.toNat 0xC0).mp hLt)
    rw [(Anneal.InitLemmas.nat_ble_iff b.toNat 0xBF).mpr hLe]
  | false =>
    have hGe : 0xC0 ≤ b.toNat :=
      (Anneal.InitLemmas.nat_blt_false_iff b.toNat 0xC0).mp hLt
    rw [(Anneal.InitLemmas.nat_ble_false_iff b.toNat 0xBF).mpr hGe]

private theorem isStrCharBoundary_eq_codec :
    ∀ (raw : List UInt8) (idx : Nat),
      Spec.isStrCharBoundary raw idx =
        Anneal.Codec.Utf.isUtf8CharBoundary raw idx
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | b :: rest, 0 => by
    unfold Spec.isStrCharBoundary Anneal.Codec.Utf.isUtf8CharBoundary
    have hBeq0 : Nat.beq 0 (b :: rest).length = false := rfl
    have hDrop0 : (b :: rest).drop 0 = b :: rest := rfl
    have hNth0 : Anneal.InitLemmas.listNth (b :: rest) 0 = some b := rfl
    rw [hDrop0, hBeq0, hNth0]
    dsimp only
    rw [isUtf8ContByte_eq_inByteRange]
  | b :: rest, n + 1 => by
    have ih := isStrCharBoundary_eq_codec rest n
    unfold Spec.isStrCharBoundary Anneal.Codec.Utf.isUtf8CharBoundary at ih ⊢
    have hBeq : Nat.beq (n + 1) (b :: rest).length = Nat.beq n rest.length :=
      rfl
    have hDrop : (b :: rest).drop (n + 1) = rest.drop n := rfl
    have hNth : Anneal.InitLemmas.listNth (b :: rest) (n + 1) =
        Anneal.InitLemmas.listNth rest n := rfl
    rw [hDrop, hBeq, hNth]
    exact ih

private theorem str_split_at_checked_sound : Spec.StrSplitAtCheckedSound := by
  intro raw idx hValid hIdx
  rw [specValidUtf8_eq_codecValidUtf8] at hValid
  rw [specValidUtf8_eq_codecValidUtf8, specValidUtf8_eq_codecValidUtf8,
      isStrCharBoundary_eq_codec]
  exact Anneal.Codec.Utf.validUtf8_take_drop_iff_charBoundary hValid hIdx

private theorem float_str_atomic_bit_validity :
    Spec.FloatStrAtomicBitValiditySpec :=
  ⟨rfl,
    fun _ _ => rfl,
    rfl,
    rfl,
    float_laws,
    validUtf8_iff_stepDecomp,
    validUtf8_append,
    str_fromZeros_sound,
    str_intoBytes_sound,
    specValidUtf8_eq_mirValidUtf8,
    validUtf8AllocBytes_iff_mir,
    str_slice_utf8_in_mem_sound,
    str_split_at_checked_sound,
    rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      str_not_fromBytes_replicate_ff,
      fun endian =>
        ⟨bool_fromZeros endian,
          bool_intoBytes endian,
          bool_tryFromBytes_sound endian,
          bool_not_fromBytes endian,
          fun w s =>
            ⟨int_fromZeros endian w s,
              int_fromBytes endian w s,
              int_intoBytes endian w s⟩⟩,
      rfl,
      fun _ => rfl,
      one_byte_align_one,
      rfl,
      int_multibyte_not_unaligned,
      rfl, rfl, rfl, rfl, rfl,
      ⟨fun h => Bool.noConfusion h,
        fun h => Bool.noConfusion h,
        fun h => Bool.noConfusion h⟩⟩⟩

/-! ## Top-Level Proof-Unit Theorem -/

theorem verify : Expected.claim :=
  ⟨rfl, rfl, rfl, rfl, rfl, bodies_unique_identities,
   bodiesVerified_of_allCanonicalUnitMarkers rfl rfl rfl all_canonical_markers,
   ⟨⟨length_eq_of_allCanonicalUnitMarkers all_canonical_markers,
     unitMarkerMemAt_of_allCanonicalUnitMarkers rfl rfl rfl all_canonical_markers⟩,
    float_str_atomic_bit_validity⟩⟩

end Proof
