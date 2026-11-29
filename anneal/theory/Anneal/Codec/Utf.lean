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
public import Init.Data.Nat.Div.Basic
public import Init.Data.BitVec.BasicAux
public import Init.Data.UInt.BasicAux
public import Init.Data.List.Basic
public import Anneal.InitLemmas

public section

/-!
# Pass-1 RFC 3629 UTF-8 & UTF-16 Bounds Algebra (`Anneal.Codec.Utf`)

Zero-TCB, Pass-1-pure (`prelude` + locked `Init.*` only, `0` `._unsafe_rec`,
`0` `sorryAx`, `0` `Classical.choice`, `0` `Quot.sound`, axioms `⊆ [propext]`)
RFC 3629 UTF-8 state machine, `core::str` code-point boundary characterization,
and UTF-16 lossy transcoding capacity algebra (`L_utf8 ≤ 3 * L_utf16`).
-/

namespace Anneal.Codec.Utf
open Anneal.InitLemmas

private abbrev leRfl {a b : Nat} (h : Nat.ble a b = true := by rfl) : a ≤ b := (nat_ble_iff a b).mp h
private abbrev ltRfl {a b : Nat} (h : Nat.blt a b = true := by rfl) : a < b := (nat_blt_iff a b).mp h

/-- `true` iff `u` is a scalar in `0..0xD7FF` or `0xE000..0x10FFFF`. -/
@[expose] def isUnicodeScalarNat (u : Nat) : Bool :=
  Nat.blt u 0xD800 || (Nat.ble 0xE000 u && Nat.ble u 0x10FFFF)
/-- Boolean check that every element of `us` is a Unicode scalar value. -/
@[expose] def allUnicodeScalarB (us : List Nat) : Bool :=
  us.foldr (fun u acc => isUnicodeScalarNat u && acc) true
/-- Propositional wrapper for `allUnicodeScalarB us = true`. -/
@[expose] def AllUnicodeScalar (us : List Nat) : Prop := allUnicodeScalarB us = true
/-- States of the RFC 3629 UTF-8 validator and decoder DFA. -/
inductive Utf8State : Type where
  | ready : Utf8State | need1 (acc : Nat) : Utf8State | need2 (lo hi acc : Nat) : Utf8State
  | need3 (lo hi acc : Nat) : Utf8State | err : Utf8State
/-- `true` iff `st` is the accepting `.ready` state (exhaustive 5-arm match,
`0` `_sparseCasesOn`). -/
@[expose] def isReadyUtf8State : Utf8State → Bool
  | .ready       => true
  | .need1 _     => false
  | .need2 _ _ _ => false
  | .need3 _ _ _ => false
  | .err         => false

/-- Lead-byte transition for non-ASCII `x ≥ 0xC2` (RFC 3629 §4 / Unicode
Standard Table 3-7). -/
@[expose] def utf8LeadStep (x : Nat) : Utf8State :=
  match Nat.ble x 0xDF with
  | true => .need1 (x - 0xC0)
  | false => match Nat.beq x 0xE0 with
    | true => .need2 0xA0 0xBF 0
    | false => match Nat.ble x 0xEC with
      | true => .need2 0x80 0xBF (x - 0xE0)
      | false => match Nat.beq x 0xED with
        | true => .need2 0x80 0x9F 13
        | false => match Nat.ble x 0xEF with
          | true => .need2 0x80 0xBF (x - 0xE0)
          | false => match Nat.beq x 0xF0 with
            | true => .need3 0x90 0xBF 0
            | false => match Nat.ble x 0xF3 with
              | true => .need3 0x80 0xBF (x - 0xF0)
              | false => match Nat.beq x 0xF4 with | true => .need3 0x80 0x8F 4 | false => .err

/-- Single-byte transition of the RFC 3629 UTF-8 DFA. -/
@[expose] def utf8StepState (st : Utf8State) (b : UInt8) : Utf8State × Option Nat :=
  let x := b.toNat
  match st with
  | .ready => match Nat.blt x 0x80 with
    | true => (.ready, some x)
    | false => match Nat.blt x 0xC2 with | true => (.err, none) | false => (utf8LeadStep x, none)
  | .need1 acc => match Nat.ble 0x80 x && Nat.ble x 0xBF with
    | true => (.ready, some (acc * 64 + (x - 0x80))) | false => (.err, none)
  | .need2 lo hi acc => match Nat.ble lo x && Nat.ble x hi with
    | true => (.need1 (acc * 64 + (x - 0x80)), none) | false => (.err, none)
  | .need3 lo hi acc => match Nat.ble lo x && Nat.ble x hi with
    | true => (.need2 0x80 0xBF (acc * 64 + (x - 0x80)), none) | false => (.err, none)
  | .err => (.err, none)

/-- Run the RFC 3629 state transition across `bs` (`List.foldl`). -/
@[expose] def runUtf8State (st : Utf8State) (bs : List UInt8) : Utf8State :=
  bs.foldl (fun s b => (utf8StepState s b).1) st
/-- RFC 3629 UTF-8 byte-slice validity (`core::str::from_utf8` check). -/
@[expose] def validUtf8Bytes (bs : List UInt8) : Bool := isReadyUtf8State (runUtf8State .ready bs)
/-- Run the UTF-8 decoder accumulating emitted scalars in reverse order. -/
@[expose] def runDecodeUtf8 (st : Utf8State) (revOut : List Nat) (bs : List UInt8) : Utf8State × List Nat :=
  bs.foldl (fun p b =>
    let r := utf8StepState p.1 b; match r.2 with | none => (r.1, p.2) | some u => (r.1, u :: p.2)) (st, revOut)
/-- Decode valid UTF-8 bytes into Unicode scalars, or `none` if invalid
(exhaustive 5-arm match, `0` `_sparseCasesOn`). -/
@[expose] def decodeUtf8 (bs : List UInt8) : Option (List Nat) :=
  let r := runDecodeUtf8 .ready [] bs
  match r.1 with
  | .ready       => some r.2.reverse
  | .need1 _     => none
  | .need2 _ _ _ => none
  | .need3 _ _ _ => none
  | .err         => none

/-- Encode a single Unicode scalar value `u` into `1..4` UTF-8 bytes. -/
@[expose] def encodeUtf8Scalar (u : Nat) : List UInt8 :=
  match Nat.blt u 0x80 with
  | true => [UInt8.ofNat u]
  | false =>
    let u1 := Nat.div u 64; let bLast := UInt8.ofNat (0x80 + Nat.mod u 64)
    match Nat.blt u 0x800 with
    | true => [UInt8.ofNat (0xC0 + u1), bLast]
    | false =>
      let u2 := Nat.div u1 64; let bMid := UInt8.ofNat (0x80 + Nat.mod u1 64)
      match Nat.blt u 0x10000 with
      | true => [UInt8.ofNat (0xE0 + u2), bMid, bLast]
      | false => [UInt8.ofNat (0xF0 + Nat.div u2 64), UInt8.ofNat (0x80 + Nat.mod u2 64), bMid, bLast]
/-- Encode a list of Unicode scalar values into UTF-8 bytes (`List.foldr`). -/
@[expose] def encodeUtf8 (us : List Nat) : List UInt8 := us.foldr (fun u acc => encodeUtf8Scalar u ++ acc) []
/-- `true` iff `b` is a UTF-8 continuation byte (`0x80..0xBF`). -/
@[expose] def isUtf8ContByte (b : UInt8) : Bool := Nat.ble 0x80 b.toNat && Nat.blt b.toNat 0xC0
/-- `true` iff `idx` is a UTF-8 code-point boundary in `bs`. -/
@[expose] def isUtf8CharBoundary (bs : List UInt8) (idx : Nat) : Bool :=
  match Nat.beq idx bs.length with
  | true => true | false => match listNth bs idx with | some b => (!isUtf8ContByte b) | none => false

private theorem runDecodeUtf8_fst :
    ∀ (bs : List UInt8) (st : Utf8State) (revOut : List Nat), (runDecodeUtf8 st revOut bs).1 = runUtf8State st bs
  | [], _, _ => rfl
  | b :: rest, st, _ => by
    dsimp only [runDecodeUtf8, runUtf8State, List.foldl]
    cases (utf8StepState st b).2 <;> exact runDecodeUtf8_fst rest (utf8StepState st b).1 _

/-- `validUtf8Bytes bs` holds iff `decodeUtf8 bs` succeeds (`[]` axioms). -/
theorem validUtf8Bytes_eq_isSome_decodeUtf8 (bs : List UInt8) : validUtf8Bytes bs = (decodeUtf8 bs).isSome := by
  dsimp only [validUtf8Bytes, decodeUtf8]; rw [runDecodeUtf8_fst]; cases runUtf8State .ready bs <;> rfl

private theorem runUtf8State_append :
    ∀ (xs ys : List UInt8) (st : Utf8State), runUtf8State st (xs ++ ys) = runUtf8State (runUtf8State st xs) ys
  | [], _, _ => rfl | b :: xs, ys, st => runUtf8State_append xs ys (utf8StepState st b).1
private theorem runDecodeUtf8_append :
    ∀ (xs ys : List UInt8) (st : Utf8State) (revOut : List Nat),
      runDecodeUtf8 st revOut (xs ++ ys) = let m := runDecodeUtf8 st revOut xs; runDecodeUtf8 m.1 m.2 ys
  | [], _, _, _ => rfl
  | b :: xs, ys, st, _ => by
    dsimp only [List.cons_append, runDecodeUtf8, List.foldl]
    cases (utf8StepState st b).2 <;> exact runDecodeUtf8_append xs ys (utf8StepState st b).1 _
private theorem runUtf8State_err : ∀ bs : List UInt8, runUtf8State .err bs = .err
  | [] => rfl | _ :: rest => runUtf8State_err rest
private def Utf8StateWf : Utf8State → Prop
  | .ready | .err => True
  | .need1 acc => acc ≤ 863 ∨ (896 ≤ acc ∧ acc ≤ 17407)
  | .need2 lo hi acc => 0x80 ≤ lo ∧ hi ≤ 0xBF ∧ ((acc ≤ 12 ∨ (14 ≤ acc ∧ acc ≤ 271)) ∨ (hi ≤ 0x9F ∧ acc = 13))
  | .need3 lo hi acc => 0x80 ≤ lo ∧ hi ≤ 0xBF ∧ ((1 ≤ acc ∧ acc ≤ 3) ∨ (0x90 ≤ lo ∧ acc = 0) ∨ (hi ≤ 0x8F ∧ acc = 4))
private theorem lin64_bounds {a loA hiA c loC hiC : Nat}
    (haLo : loA ≤ a) (haHi : a ≤ hiA) (hcLo : loC ≤ c) (hcHi : c ≤ hiC) :
    loA * 64 + loC ≤ a * 64 + c ∧ a * 64 + c ≤ hiA * 64 + hiC :=
  ⟨Nat.add_le_add (Nat.mul_le_mul_right 64 haLo) hcLo, Nat.add_le_add (Nat.mul_le_mul_right 64 haHi) hcHi⟩
private theorem gt_of_ge_and_beq_false {x k : Nat} (hGe : k ≤ x) (hNe : Nat.beq x k = false) : k + 1 ≤ x := by
  cases Nat.eq_or_lt_of_le hGe with | inl hE => rw [← hE, nat_beq_refl] at hNe; nomatch hNe | inr hL => exact hL
private theorem some_inj_nat {a b : Nat} (h : some a = some b) : a = b :=
  congrArg (fun o => match o with | some x => x | none => 0) h
private theorem utf8LeadStep_wf {x : Nat} : Utf8StateWf (utf8LeadStep x) := by
  dsimp only [utf8LeadStep]
  cases hDF : Nat.ble x 0xDF with
  | true => exact Or.inl (Nat.le_trans (Nat.sub_le x 0xC0) (Nat.le_trans ((nat_ble_iff _ _).mp hDF) leRfl))
  | false => cases Nat.beq x 0xE0 with
    | true => exact ⟨leRfl, leRfl, Or.inl (Or.inl leRfl)⟩
    | false => cases hEC : Nat.ble x 0xEC with
      | true => exact ⟨leRfl, leRfl, Or.inl (Or.inl (Nat.sub_le_sub_right ((nat_ble_iff _ _).mp hEC) 0xE0))⟩
      | false => cases hED : Nat.beq x 0xED with
        | true => exact ⟨leRfl, leRfl, Or.inr ⟨leRfl, rfl⟩⟩
        | false =>
          have hGeEE := gt_of_ge_and_beq_false ((nat_ble_false_iff _ _).mp hEC) hED
          cases hEF : Nat.ble x 0xEF with
          | true => exact ⟨leRfl, leRfl, Or.inl (Or.inr ⟨Nat.sub_le_sub_right hGeEE 0xE0,
              Nat.le_trans (Nat.sub_le_sub_right ((nat_ble_iff _ _).mp hEF) 0xE0) leRfl⟩)⟩
          | false => cases hF0 : Nat.beq x 0xF0 with
            | true => exact ⟨leRfl, leRfl, Or.inr (Or.inl ⟨leRfl, rfl⟩)⟩
            | false =>
              have hGeF1 := gt_of_ge_and_beq_false ((nat_ble_false_iff _ _).mp hEF) hF0
              cases hF3 : Nat.ble x 0xF3 with
              | true => exact ⟨leRfl, leRfl, Or.inl ⟨Nat.sub_le_sub_right hGeF1 0xF0,
                  Nat.sub_le_sub_right ((nat_ble_iff _ _).mp hF3) 0xF0⟩⟩
              | false => cases Nat.beq x 0xF4 with | true => exact ⟨leRfl, leRfl, Or.inr (Or.inr ⟨leRfl, rfl⟩)⟩ | false => exact trivial
private theorem utf8StepState_wf {st : Utf8State} (b : UInt8) (hWf : Utf8StateWf st) :
    Utf8StateWf (utf8StepState st b).1 ∧
      (∀ u, (utf8StepState st b).2 = some u → isUnicodeScalarNat u = true) ∧
      (st = .ready → isUtf8ContByte b = true → (utf8StepState st b).1 = .err) ∧
      (st ≠ .ready → (utf8StepState st b).1 ≠ .err → isUtf8ContByte b = true) := by
  cases st with
  | err => exact ⟨trivial, (fun _ h => nomatch h), (fun h => nomatch h), (fun _ hNe => False.elim (hNe rfl))⟩
  | ready =>
    dsimp only [utf8StepState]
    cases h1 : Nat.blt b.toNat 0x80 with
    | true =>
      have hLt := (nat_blt_iff _ _).mp h1
      refine ⟨trivial, (fun u hu => ?_), (fun _ hc => ?_), (fun hNe => False.elim (hNe rfl))⟩
      · rw [← some_inj_nat hu]; dsimp only [isUnicodeScalarNat]; rw [(nat_blt_iff _ _).mpr (Nat.lt_trans hLt ltRfl)]; rfl
      · exact False.elim (Nat.not_lt_of_ge ((nat_ble_iff _ _).mp (bool_and_left hc)) hLt)
    | false => cases h2 : Nat.blt b.toNat 0xC2 with
      | true => exact ⟨trivial, (fun _ h => nomatch h), (fun _ _ => rfl), (fun hNe => False.elim (hNe rfl))⟩
      | false =>
        refine ⟨utf8LeadStep_wf, (fun _ h => nomatch h), (fun _ hc => ?_), (fun hNe => False.elim (hNe rfl))⟩
        exact False.elim (Nat.not_lt_of_ge (Nat.le_trans leRfl ((nat_blt_false_iff _ _).mp h2)) ((nat_blt_iff _ _).mp (bool_and_right hc)))
  | need1 acc =>
    dsimp only [utf8StepState]
    cases hC : (Nat.ble 0x80 b.toNat && Nat.ble b.toNat 0xBF) with
    | false => exact ⟨trivial, (fun _ h => nomatch h), (fun h => nomatch h), (fun _ hNe => False.elim (hNe rfl))⟩
    | true =>
      have hHi := (nat_ble_iff _ _).mp (bool_and_right hC)
      have hCont : isUtf8ContByte b = true := by
        dsimp only [isUtf8ContByte]; rw [bool_and_left hC, (nat_blt_iff _ _).mpr (Nat.lt_of_le_of_lt hHi ltRfl)]; rfl
      have hcHi : b.toNat - 0x80 ≤ 63 := Nat.sub_le_sub_right hHi 0x80
      refine ⟨trivial, (fun u hu => ?_), (fun h => nomatch h), (fun _ _ => hCont)⟩
      rw [← some_inj_nat hu]; dsimp only [isUnicodeScalarNat]
      cases hWf with
      | inl hAL => rw [(nat_blt_iff _ _).mpr (Nat.lt_of_le_of_lt (lin64_bounds (Nat.zero_le _) hAL (Nat.zero_le _) hcHi).2 ltRfl)]; rfl
      | inr hAH =>
        have hU := lin64_bounds hAH.1 hAH.2 (Nat.zero_le _) hcHi
        rw [(nat_ble_iff 0xE000 _).mpr hU.1, (nat_ble_iff _ 0x10FFFF).mpr hU.2]; cases Nat.blt (acc * 64 + (b.toNat - 0x80)) 0xD800 <;> rfl
  | need2 lo hi acc =>
    dsimp only [utf8StepState]
    cases hR : (Nat.ble lo b.toNat && Nat.ble b.toNat hi) with
    | false => exact ⟨trivial, (fun _ h => nomatch h), (fun h => nomatch h), (fun _ hNe => False.elim (hNe rfl))⟩
    | true =>
      have hXHi := (nat_ble_iff _ _).mp (bool_and_right hR)
      have h80 := Nat.le_trans hWf.1 ((nat_ble_iff _ _).mp (bool_and_left hR)); have hBF := Nat.le_trans hXHi hWf.2.1
      have hCont : isUtf8ContByte b = true := by
        dsimp only [isUtf8ContByte]; rw [(nat_ble_iff _ _).mpr h80, (nat_blt_iff _ _).mpr (Nat.lt_of_le_of_lt hBF ltRfl)]; rfl
      have hcHi : b.toNat - 0x80 ≤ 63 := Nat.sub_le_sub_right hBF 0x80
      refine ⟨?_, (fun _ h => nomatch h), (fun h => nomatch h), (fun _ _ => hCont)⟩
      cases hWf.2.2 with
      | inl hStd => cases hStd with
        | inl h12 => exact Or.inl (Nat.le_trans (lin64_bounds (Nat.zero_le _) h12 (Nat.zero_le _) hcHi).2 leRfl)
        | inr h14 => exact Or.inr (lin64_bounds h14.1 h14.2 (Nat.zero_le _) hcHi)
      | inr hEd =>
        rw [hEd.2]; exact Or.inl (lin64_bounds (Nat.le_refl 13) (Nat.le_refl 13) (Nat.zero_le _) (Nat.sub_le_sub_right (Nat.le_trans hXHi hEd.1) 0x80)).2
  | need3 lo hi acc =>
    dsimp only [utf8StepState]
    cases hR : (Nat.ble lo b.toNat && Nat.ble b.toNat hi) with
    | false => exact ⟨trivial, (fun _ h => nomatch h), (fun h => nomatch h), (fun _ hNe => False.elim (hNe rfl))⟩
    | true =>
      have hXLo := (nat_ble_iff _ _).mp (bool_and_left hR); have hXHi := (nat_ble_iff _ _).mp (bool_and_right hR)
      have h80 := Nat.le_trans hWf.1 hXLo; have hBF := Nat.le_trans hXHi hWf.2.1
      have hCont : isUtf8ContByte b = true := by
        dsimp only [isUtf8ContByte]; rw [(nat_ble_iff _ _).mpr h80, (nat_blt_iff _ _).mpr (Nat.lt_of_le_of_lt hBF ltRfl)]; rfl
      have hcHi : b.toNat - 0x80 ≤ 63 := Nat.sub_le_sub_right hBF 0x80
      refine ⟨⟨leRfl, leRfl, Or.inl (Or.inr ?_)⟩, (fun _ h => nomatch h), (fun h => nomatch h), (fun _ _ => hCont)⟩
      cases hWf.2.2 with
      | inl h13 => have hB := lin64_bounds h13.1 h13.2 (Nat.zero_le _) hcHi; exact ⟨Nat.le_trans leRfl hB.1, Nat.le_trans hB.2 leRfl⟩
      | inr hRest => cases hRest with
        | inl hF0 =>
          rw [hF0.2]; have hB := lin64_bounds (Nat.le_refl 0) (Nat.le_refl 0) (Nat.sub_le_sub_right (Nat.le_trans hF0.1 hXLo) 0x80) hcHi
          exact ⟨Nat.le_trans leRfl hB.1, Nat.le_trans hB.2 leRfl⟩
        | inr hF4 =>
          rw [hF4.2]; have hB := lin64_bounds (Nat.le_refl 4) (Nat.le_refl 4) (Nat.zero_le _) (Nat.sub_le_sub_right (Nat.le_trans hXHi hF4.1) 0x80)
          exact ⟨Nat.le_trans leRfl hB.1, hB.2⟩
private theorem runUtf8State_wf : ∀ (bs : List UInt8) {st : Utf8State}, Utf8StateWf st → Utf8StateWf (runUtf8State st bs)
  | [], _, hWf => hWf | b :: rest, _, hWf => runUtf8State_wf rest (utf8StepState_wf b hWf).1
private theorem allScalar_cons {u : Nat} {us : List Nat}
    (hu : isUnicodeScalarNat u = true) (hus : allUnicodeScalarB us = true) : allUnicodeScalarB (u :: us) = true := by
  change (isUnicodeScalarNat u && allUnicodeScalarB us) = true; rw [hu, hus]; rfl
private theorem allUnicodeScalarB_reverseAux :
    ∀ (xs acc : List Nat), allUnicodeScalarB xs = true → allUnicodeScalarB acc = true → allUnicodeScalarB (List.reverseAux xs acc) = true
  | [], _, _, hAcc => hAcc
  | _ :: xs, _acc, hXs, hAcc => allUnicodeScalarB_reverseAux xs _ (bool_and_right hXs) (allScalar_cons (bool_and_left hXs) hAcc)
private theorem runDecodeUtf8_allScalar :
    ∀ (bs : List UInt8) {st : Utf8State} {revOut : List Nat},
      Utf8StateWf st → allUnicodeScalarB revOut = true → allUnicodeScalarB (runDecodeUtf8 st revOut bs).2 = true
  | [], _, _, _, hOut => hOut
  | b :: rest, st, _, hWf, hOut => by
    have hStep := utf8StepState_wf b hWf; dsimp only [runDecodeUtf8, List.foldl]
    cases hEm : (utf8StepState st b).2 with
    | none => exact runDecodeUtf8_allScalar rest hStep.1 hOut
    | some u => exact runDecodeUtf8_allScalar rest hStep.1 (allScalar_cons (hStep.2.1 u hEm) hOut)

/-- Every scalar emitted by `decodeUtf8` satisfies `AllUnicodeScalar`. -/
theorem decodeUtf8_allUnicodeScalar {bs : List UInt8} {us : List Nat} (hDec : decodeUtf8 bs = some us) : AllUnicodeScalar us := by
  dsimp only [decodeUtf8] at hDec
  have hRev := runDecodeUtf8_allScalar bs (st := .ready) (revOut := []) trivial rfl
  revert hDec; cases (runDecodeUtf8 .ready [] bs).1 with
  | ready => intro hDec; injection hDec with hE; subst hE; exact allUnicodeScalarB_reverseAux _ [] hRev rfl
  | need1 _ | need2 _ _ _ | need3 _ _ _ | err => intro hDec; nomatch hDec

private theorem div_ge_of_mul_le {u d k : Nat} (hd : 0 < d) (h : d * k ≤ u) : k ≤ Nat.div u d := by
  cases Nat.lt_or_ge (Nat.div u d) k with
  | inr hGe => exact hGe
  | inl hLt =>
    have hStep : d * Nat.div u d + Nat.mod u d < d * (Nat.div u d + 1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left (nat_mod_lt u hd) _
    rw [nat_div_add_mod u d] at hStep; exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left d hLt) h) hStep)
private theorem recons64 (x : Nat) : Nat.div x 64 * 64 + Nat.mod x 64 = x := by rw [Nat.mul_comm]; exact nat_div_add_mod x 64
private theorem mod64_ge_of_div0 {x k : Nat} (hGe : k ≤ x) (h0 : Nat.div x 64 = 0) : k ≤ Nat.mod x 64 := by
  have hR := recons64 x; rw [h0, Nat.zero_mul, Nat.zero_add] at hR; rw [hR]; exact hGe
private theorem mod64_le_of_div {x q b : Nat} (hLt : x < q * 64 + (b + 1)) (hQ : Nat.div x 64 = q) : Nat.mod x 64 ≤ b := by
  have hR := recons64 x; rw [hQ] at hR; rw [← hR] at hLt; exact Nat.le_of_lt_succ (nat_lt_of_add_lt_add_left hLt)
private theorem contByte_step (r : Nat) (hr : r < 64) :
    (UInt8.ofNat (0x80 + r)).toNat = 0x80 + r ∧ Nat.ble 0x80 (0x80 + r) = true ∧
      Nat.ble (0x80 + r) 0xBF = true ∧ (0x80 + r) - 0x80 = r :=
  ⟨u8_toNat_ofNat_of_lt (Nat.lt_trans (Nat.add_lt_add_left hr 0x80) ltRfl), (nat_ble_iff _ _).mpr (Nat.le_add_right 0x80 r),
   (nat_ble_iff _ _).mpr (Nat.add_le_add_left (Nat.le_of_lt_succ hr) 0x80), nat_add_sub_cancel_left 0x80 r⟩
private theorem step_need1 (acc r0 : Nat) (hr0 : r0 < 64) (revOut : List Nat) :
    runDecodeUtf8 (.need1 acc) revOut [UInt8.ofNat (0x80 + r0)] = (.ready, (acc * 64 + r0) :: revOut) := by
  let c0 := contByte_step r0 hr0; dsimp only [runDecodeUtf8, List.foldl, utf8StepState]; rw [c0.1, c0.2.1, c0.2.2.1, c0.2.2.2]; rfl
private theorem step_need2_range (lo hi acc r1 r0 : Nat)
    (hLo : Nat.ble lo (0x80 + r1) = true) (hHi : Nat.ble (0x80 + r1) hi = true)
    (hr1 : r1 < 64) (hr0 : r0 < 64) (revOut : List Nat) :
    runDecodeUtf8 (.need2 lo hi acc) revOut [UInt8.ofNat (0x80 + r1), UInt8.ofNat (0x80 + r0)] =
      (.ready, ((acc * 64 + r1) * 64 + r0) :: revOut) := by
  let c1 := contByte_step r1 hr1
  have hS1 : utf8StepState (.need2 lo hi acc) (UInt8.ofNat (0x80 + r1)) = (.need1 (acc * 64 + r1), none) := by
    dsimp only [utf8StepState]; rw [c1.1, hLo, hHi, c1.2.2.2]; rfl
  change runDecodeUtf8 _ _ [UInt8.ofNat (0x80 + r0)] = _; rw [hS1]; exact step_need1 _ r0 hr0 revOut
private theorem step_need3_range (lo hi acc r2 r1 r0 : Nat)
    (hLo : Nat.ble lo (0x80 + r2) = true) (hHi : Nat.ble (0x80 + r2) hi = true)
    (hr2 : r2 < 64) (hr1 : r1 < 64) (hr0 : r0 < 64) (revOut : List Nat) :
    runDecodeUtf8 (.need3 lo hi acc) revOut [UInt8.ofNat (0x80 + r2), UInt8.ofNat (0x80 + r1), UInt8.ofNat (0x80 + r0)] =
      (.ready, (((acc * 64 + r2) * 64 + r1) * 64 + r0) :: revOut) := by
  let c2 := contByte_step r2 hr2; let c1 := contByte_step r1 hr1
  have hS1 : utf8StepState (.need3 lo hi acc) (UInt8.ofNat (0x80 + r2)) = (.need2 0x80 0xBF (acc * 64 + r2), none) := by
    dsimp only [utf8StepState]; rw [c2.1, hLo, hHi, c2.2.2.2]; rfl
  change runDecodeUtf8 _ _ [UInt8.ofNat (0x80 + r1), UInt8.ofNat (0x80 + r0)] = _
  rw [hS1]; exact step_need2_range 0x80 0xBF (acc * 64 + r2) r1 r0 c1.2.1 c1.2.2.1 hr1 hr0 revOut
private theorem nat_beq_false_ne_utf {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hB : Nat.beq a b with | false => rfl | true => exact False.elim (h (nat_eq_of_beq hB))
private theorem lead_step_eq {lead : Nat} (hLo : 0xC2 ≤ lead) (hHi : lead < 256) :
    utf8StepState .ready (UInt8.ofNat lead) = (utf8LeadStep lead, none) := by
  dsimp only [utf8StepState]
  rw [u8_toNat_ofNat_of_lt hHi, (nat_blt_false_iff _ 0x80).mpr (Nat.le_trans leRfl hLo), (nat_blt_false_iff _ 0xC2).mpr hLo]
private theorem runDecodeUtf8_encodeUtf8Scalar {u : Nat} (revOut : List Nat)
    (hScalar : isUnicodeScalarNat u = true) : runDecodeUtf8 .ready revOut (encodeUtf8Scalar u) = (.ready, u :: revOut) := by
  dsimp only [encodeUtf8Scalar]
  cases h80 : Nat.blt u 0x80 with
  | true =>
    have hU8 := u8_toNat_ofNat_of_lt (Nat.lt_trans ((nat_blt_iff _ _).mp h80) ltRfl)
    dsimp only [runDecodeUtf8, List.foldl, utf8StepState]; rw [hU8, h80]
  | false =>
    have hGe80 := (nat_blt_false_iff _ _).mp h80; have hr0 : Nat.mod u 64 < 64 := nat_mod_lt u ltRfl
    cases h800 : Nat.blt u 0x800 with
    | true =>
      have hQ1Lo : 2 ≤ Nat.div u 64 := div_ge_of_mul_le ltRfl hGe80
      have hQ1Hi : Nat.div u 64 ≤ 31 := Nat.le_of_lt_succ (nat_div_lt_of_lt_mul ((nat_blt_iff _ _).mp h800))
      have hB0 : utf8StepState .ready (UInt8.ofNat (0xC0 + Nat.div u 64)) = (.need1 (Nat.div u 64), none) := by
        rw [lead_step_eq (Nat.add_le_add_left hQ1Lo 0xC0) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hQ1Hi 0xC0) ltRfl)]
        dsimp only [utf8LeadStep]; rw [(nat_ble_iff _ 0xDF).mpr (Nat.add_le_add_left hQ1Hi 0xC0), nat_add_sub_cancel_left 0xC0]
      change runDecodeUtf8 _ _ [UInt8.ofNat (0x80 + Nat.mod u 64)] = _; rw [hB0, step_need1 _ _ hr0, recons64 u]
    | false =>
      let u1 := Nat.div u 64; have hU1Ge32 : 32 ≤ u1 := div_ge_of_mul_le ltRfl ((nat_blt_false_iff _ _).mp h800)
      have hr1 : Nat.mod u1 64 < 64 := nat_mod_lt u1 ltRfl; let c1 := contByte_step (Nat.mod u1 64) hr1
      cases h10000 : Nat.blt u 0x10000 with
      | true =>
        let u2 := Nat.div u1 64
        have hU2Hi : u2 ≤ 15 := Nat.le_of_lt_succ (nat_div_lt_of_lt_mul (nat_div_lt_of_lt_mul ((nat_blt_iff _ _).mp h10000)))
        have hLS := lead_step_eq (Nat.le_trans leRfl (Nat.le_add_right 0xE0 u2)) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hU2Hi 0xE0) ltRfl)
        have hGtDF := (nat_ble_false_iff (0xE0 + u2) 0xDF).mpr (Nat.lt_of_lt_of_le ltRfl (Nat.le_add_right 0xE0 u2))
        cases hEq0 : Nat.beq u2 0 with
        | true =>
          have hu2_0 := nat_eq_of_beq hEq0
          have hB0 : utf8StepState .ready (UInt8.ofNat (0xE0 + u2)) = (.need2 0xA0 0xBF 0, none) := by rw [hLS, hu2_0]; rfl
          change runDecodeUtf8 _ _ [_, _] = _
          rw [hB0, step_need2_range 0xA0 0xBF 0 _ _ ((nat_ble_iff 0xA0 _).mpr (Nat.add_le_add_left (mod64_ge_of_div0 hU1Ge32 hu2_0) 0x80))
            c1.2.2.1 hr1 hr0, ← hu2_0, recons64 u1, recons64 u]
        | false =>
          have hu2Pos := gt_of_ge_and_beq_false (Nat.zero_le u2) hEq0
          have hNeE0 : Nat.beq (0xE0 + u2) 0xE0 = false := nat_beq_false_ne_utf (Nat.ne_of_gt (Nat.lt_add_of_pos_right hu2Pos))
          cases hLe12 : Nat.ble u2 12 with
          | true =>
            have hB0 : utf8StepState .ready (UInt8.ofNat (0xE0 + u2)) = (.need2 0x80 0xBF u2, none) := by
              rw [hLS]; dsimp only [utf8LeadStep]
              rw [hGtDF, hNeE0, (nat_ble_iff _ 0xEC).mpr (Nat.add_le_add_left ((nat_ble_iff _ _).mp hLe12) 0xE0), nat_add_sub_cancel_left 0xE0 u2]
            change runDecodeUtf8 _ _ [_, _] = _; rw [hB0, step_need2_range 0x80 0xBF u2 _ _ c1.2.1 c1.2.2.1 hr1 hr0, recons64 u1, recons64 u]
          | false =>
            have hu2Ge13 := (nat_ble_false_iff _ _).mp hLe12
            cases hEq13 : Nat.beq u2 13 with
            | true =>
              have hu2_13 := nat_eq_of_beq hEq13
              have hU1Le : u1 ≤ 895 := by
                rw [← recons64 u1, show Nat.div u1 64 = 13 from hu2_13]
                exact (lin64_bounds (Nat.le_refl 13) (Nat.le_refl 13) (Nat.zero_le _) (Nat.le_of_lt_succ hr1)).2
              have hULtE000 : u < 0xE000 := by
                rw [← recons64 u]
                exact Nat.lt_of_le_of_lt (lin64_bounds (Nat.zero_le _) hU1Le (Nat.zero_le _) (Nat.le_of_lt_succ hr0)).2 ltRfl
              have hULtD800 : u < 0xD800 := by
                dsimp only [isUnicodeScalarNat] at hScalar
                rw [(nat_ble_false_iff 0xE000 u).mpr hULtE000, Bool.false_and, Bool.or_false] at hScalar; exact (nat_blt_iff _ _).mp hScalar
              have hModLe31 : Nat.mod u1 64 ≤ 31 := mod64_le_of_div (nat_div_lt_of_lt_mul hULtD800) hu2_13
              have hB0 : utf8StepState .ready (UInt8.ofNat (0xE0 + u2)) = (.need2 0x80 0x9F 13, none) := by rw [hLS, hu2_13]; rfl
              change runDecodeUtf8 _ _ [_, _] = _
              rw [hB0, step_need2_range 0x80 0x9F 13 _ _ c1.2.1 ((nat_ble_iff _ 0x9F).mpr (Nat.add_le_add_left hModLe31 0x80))
                hr1 hr0, ← hu2_13, recons64 u1, recons64 u]
            | false =>
              have hu2Ge14 := gt_of_ge_and_beq_false hu2Ge13 hEq13
              have hNeED : Nat.beq (0xE0 + u2) 0xED = false :=
                nat_beq_false_ne_utf (Nat.ne_of_gt (Nat.lt_of_lt_of_le ltRfl (Nat.add_le_add_left hu2Ge14 0xE0)))
              have hB0 : utf8StepState .ready (UInt8.ofNat (0xE0 + u2)) = (.need2 0x80 0xBF u2, none) := by
                rw [hLS]; dsimp only [utf8LeadStep]
                rw [hGtDF, hNeE0, (nat_ble_false_iff _ 0xEC).mpr (Nat.add_lt_add_left hu2Ge13 0xE0), hNeED,
                  (nat_ble_iff _ 0xEF).mpr (Nat.add_le_add_left hU2Hi 0xE0), nat_add_sub_cancel_left 0xE0 u2]
              change runDecodeUtf8 _ _ [_, _] = _; rw [hB0, step_need2_range 0x80 0xBF u2 _ _ c1.2.1 c1.2.2.1 hr1 hr0, recons64 u1, recons64 u]
      | false =>
        have hGe10000 := (nat_blt_false_iff _ _).mp h10000
        have hULeMax : u ≤ 0x10FFFF := by
          dsimp only [isUnicodeScalarNat] at hScalar
          rw [(nat_blt_false_iff u 0xD800).mpr (Nat.le_trans leRfl hGe10000), Bool.false_or] at hScalar
          exact (nat_ble_iff _ _).mp (bool_and_right hScalar)
        let u2 := Nat.div u1 64; have hU2Ge16 : 16 ≤ u2 := div_ge_of_mul_le ltRfl (div_ge_of_mul_le ltRfl hGe10000)
        have hU2Lt272 : u2 < 272 := nat_div_lt_of_lt_mul (nat_div_lt_of_lt_mul (Nat.lt_of_le_of_lt hULeMax ltRfl))
        let u3 := Nat.div u2 64; have hU3Hi : u3 ≤ 4 := Nat.le_of_lt_succ (nat_div_lt_of_lt_mul (Nat.lt_trans hU2Lt272 ltRfl))
        have hr2 : Nat.mod u2 64 < 64 := nat_mod_lt u2 ltRfl; let c2 := contByte_step (Nat.mod u2 64) hr2
        have hGeF0 : 0xF0 ≤ 0xF0 + u3 := Nat.le_add_right 0xF0 u3
        have hLS := lead_step_eq (Nat.le_trans leRfl hGeF0) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hU3Hi 0xF0) ltRfl)
        cases hEq0 : Nat.beq u3 0 with
        | true =>
          have hu3_0 := nat_eq_of_beq hEq0
          have hB0 : utf8StepState .ready (UInt8.ofNat (0xF0 + u3)) = (.need3 0x90 0xBF 0, none) := by rw [hLS, hu3_0]; rfl
          change runDecodeUtf8 _ _ [_, _, _] = _
          rw [hB0, step_need3_range 0x90 0xBF 0 _ _ _ ((nat_ble_iff 0x90 _).mpr (Nat.add_le_add_left (mod64_ge_of_div0 hU2Ge16 hu3_0) 0x80))
            c2.2.2.1 hr2 hr1 hr0, ← hu3_0, recons64 u2, recons64 u1, recons64 u]
        | false =>
          have hu3Pos := gt_of_ge_and_beq_false (Nat.zero_le u3) hEq0
          cases hLe3 : Nat.ble u3 3 with
          | true =>
            have hNeF0 : Nat.beq (0xF0 + u3) 0xF0 = false := nat_beq_false_ne_utf (Nat.ne_of_gt (Nat.lt_add_of_pos_right hu3Pos))
            have hB0 : utf8StepState .ready (UInt8.ofNat (0xF0 + u3)) = (.need3 0x80 0xBF u3, none) := by
              rw [hLS]; dsimp only [utf8LeadStep]
              rw [(nat_ble_false_iff _ 0xDF).mpr (Nat.lt_of_lt_of_le ltRfl hGeF0),
                nat_beq_false_ne_utf (Nat.ne_of_gt (Nat.lt_of_lt_of_le ltRfl hGeF0)),
                (nat_ble_false_iff _ 0xEC).mpr (Nat.lt_of_lt_of_le ltRfl hGeF0),
                nat_beq_false_ne_utf (Nat.ne_of_gt (Nat.lt_of_lt_of_le ltRfl hGeF0)),
                (nat_ble_false_iff _ 0xEF).mpr (Nat.lt_of_lt_of_le ltRfl hGeF0),
                hNeF0, (nat_ble_iff _ 0xF3).mpr (Nat.add_le_add_left ((nat_ble_iff _ _).mp hLe3) 0xF0),
                nat_add_sub_cancel_left 0xF0 u3]
            change runDecodeUtf8 _ _ [_, _, _] = _
            rw [hB0, step_need3_range 0x80 0xBF u3 _ _ _ c2.2.1 c2.2.2.1 hr2 hr1 hr0, recons64 u2, recons64 u1, recons64 u]
          | false =>
            have hu3_4 := Nat.le_antisymm hU3Hi ((nat_ble_false_iff _ _).mp hLe3)
            have hModLe15 : Nat.mod u2 64 ≤ 15 := mod64_le_of_div hU2Lt272 hu3_4
            have hB0 : utf8StepState .ready (UInt8.ofNat (0xF0 + u3)) = (.need3 0x80 0x8F 4, none) := by rw [hLS, hu3_4]; rfl
            change runDecodeUtf8 _ _ [_, _, _] = _
            rw [hB0, step_need3_range 0x80 0x8F 4 _ _ _ c2.2.1 ((nat_ble_iff _ 0x8F).mpr (Nat.add_le_add_left hModLe15 0x80))
              hr2 hr1 hr0, ← hu3_4, recons64 u2, recons64 u1, recons64 u]
private theorem list_reverse_append_utf {α : Type} : ∀ (xs ys : List α), (xs ++ ys).reverse = ys.reverse ++ xs.reverse
  | [], ys => by rw [List.nil_append, List.reverse_nil, List.append_nil]
  | _ :: xs, ys => by rw [List.cons_append, List.reverse_cons, List.reverse_cons, list_reverse_append_utf xs ys, List.append_assoc]
private theorem list_reverse_reverse_utf {α : Type} : ∀ xs : List α, xs.reverse.reverse = xs
  | [] => rfl | _ :: xs => by rw [List.reverse_cons, list_reverse_append_utf, list_reverse_reverse_utf xs]; rfl
private theorem runDecodeUtf8_encodeUtf8 :
    ∀ (us revOut : List Nat), AllUnicodeScalar us → runDecodeUtf8 .ready revOut (encodeUtf8 us) = (.ready, List.reverseAux us revOut)
  | [], _, _ => rfl
  | u :: us, revOut, hAll => by
    dsimp only [encodeUtf8, List.foldr]; rw [runDecodeUtf8_append, runDecodeUtf8_encodeUtf8Scalar revOut (bool_and_left hAll)]
    exact runDecodeUtf8_encodeUtf8 us (u :: revOut) (bool_and_right hAll)

/-- Round-trip theorem: `decodeUtf8 (encodeUtf8 us) = some us` (`[propext]`). -/
theorem decodeUtf8_encodeUtf8 {us : List Nat} (hAll : AllUnicodeScalar us) : decodeUtf8 (encodeUtf8 us) = some us := by
  dsimp only [decodeUtf8]; rw [runDecodeUtf8_encodeUtf8 us [] hAll]; exact congrArg some (list_reverse_reverse_utf us)
/-- Every encoded list of Unicode scalars satisfies `validUtf8Bytes`. -/
theorem validUtf8Bytes_encodeUtf8 {us : List Nat} (hAll : AllUnicodeScalar us) : validUtf8Bytes (encodeUtf8 us) = true := by
  rw [validUtf8Bytes_eq_isSome_decodeUtf8, decodeUtf8_encodeUtf8 hAll]; rfl

private theorem take_append_drop_utf {α : Type} : ∀ (idx : Nat) (bs : List α), bs.take idx ++ bs.drop idx = bs
  | 0, _ | _ + 1, [] => rfl | n + 1, b :: bs => congrArg (List.cons b) (take_append_drop_utf n bs)
private theorem listNth_eq_drop_head :
    ∀ (idx : Nat) (bs : List UInt8), listNth bs idx = match bs.drop idx with | [] => none | b :: _ => some b
  | 0, [] | 0, _ :: _ | _ + 1, [] => rfl | n + 1, _ :: bs => listNth_eq_drop_head n bs
private theorem drop_nil_iff_eq_length :
    ∀ (idx : Nat) (bs : List UInt8), idx ≤ bs.length → (bs.drop idx = [] ↔ idx = bs.length)
  | 0, [], _ => ⟨(fun _ => rfl), (fun _ => rfl)⟩
  | 0, _ :: _, _ => ⟨(fun hD => nomatch hD), (fun hEq => nomatch hEq)⟩
  | _ + 1, [], h => nomatch h
  | n + 1, _ :: bs, h =>
    let ih := drop_nil_iff_eq_length n bs (Nat.le_of_succ_le_succ h)
    ⟨(fun hD => congrArg Nat.succ (ih.mp hD)), (fun hEq => ih.mpr (Nat.succ.inj hEq))⟩
private theorem charBoundary_cons_aux (stMid : Utf8State) (b : UInt8) (rest : List UInt8)
    (hMidWf : Utf8StateWf stMid) (hRun : runUtf8State stMid (b :: rest) = .ready) :
    (isReadyUtf8State stMid && validUtf8Bytes (b :: rest)) = (!isUtf8ContByte b) := by
  dsimp only [runUtf8State, List.foldl] at hRun
  have hStepNeErr : (utf8StepState stMid b).1 ≠ .err := fun hErr => by
    rw [hErr] at hRun; have hAll := runUtf8State_err rest; dsimp only [runUtf8State] at hAll; rw [hAll] at hRun; nomatch hRun
  have hStepWf := utf8StepState_wf b hMidWf
  cases stMid with
  | ready =>
    have hNotCont : isUtf8ContByte b = false := by
      cases hC : isUtf8ContByte b with | false => rfl | true => exact False.elim (hStepNeErr (hStepWf.2.2.1 rfl hC))
    dsimp only [isReadyUtf8State, validUtf8Bytes, runUtf8State, List.foldl]; rw [hRun, hNotCont]; rfl
  | need1 _ | need2 _ _ _ | need3 _ _ _ | err => rw [hStepWf.2.2.2 (fun h => nomatch h) hStepNeErr]; rfl

/-- Exact `core::str::is_char_boundary` and `split_at_checked`
characterization. -/
theorem validUtf8_take_drop_iff_charBoundary {bs : List UInt8} {idx : Nat}
    (hValid : validUtf8Bytes bs = true) (hIdx : idx ≤ bs.length) :
    (validUtf8Bytes (bs.take idx) && validUtf8Bytes (bs.drop idx)) = isUtf8CharBoundary bs idx := by
  dsimp only [validUtf8Bytes, isReadyUtf8State] at hValid
  have hRunReady : runUtf8State .ready bs = .ready := by
    revert hValid; cases runUtf8State .ready bs with
    | ready => intro _; rfl | need1 _ | need2 _ _ _ | need3 _ _ _ | err => intro h; nomatch h
  rw [← take_append_drop_utf idx bs, runUtf8State_append] at hRunReady
  dsimp only [isUtf8CharBoundary]; rw [listNth_eq_drop_head]
  cases hDrop : bs.drop idx with
  | nil =>
    rw [(nat_beq_iff idx bs.length).mpr ((drop_nil_iff_eq_length idx bs hIdx).mp hDrop)]
    rw [hDrop] at hRunReady; dsimp only [runUtf8State, List.foldl] at hRunReady
    dsimp only [validUtf8Bytes, runUtf8State, List.foldl]; rw [hRunReady]; rfl
  | cons b rest =>
    have hNeLen : Nat.beq idx bs.length = false := nat_beq_false_ne_utf fun hE => by
      have hNil := (drop_nil_iff_eq_length idx bs hIdx).mpr hE; rw [hDrop] at hNil; nomatch hNil
    rw [hNeLen]; dsimp only; rw [hDrop] at hRunReady
    exact charBoundary_cons_aux (runUtf8State .ready (bs.take idx)) b rest (runUtf8State_wf (bs.take idx) trivial) hRunReady

/-- `true` iff `w` is a UTF-16 high surrogate `0xD800..0xDBFF`. -/
@[expose] def isHighSurrogate (w : Nat) : Bool := Nat.ble 0xD800 w && Nat.ble w 0xDBFF
/-- `true` iff `w` is a UTF-16 low surrogate `0xDC00..0xDFFF`. -/
@[expose] def isLowSurrogate (w : Nat) : Bool := Nat.ble 0xDC00 w && Nat.ble w 0xDFFF
/-- Decode a UTF-16 surrogate pair `(hi, lo)` into `0x10000..0x10FFFF`. -/
@[expose] def surrogatePairScalar (hi lo : Nat) : Nat := 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)
/-- Single code-unit step of lossy UTF-16 decoding (RFC 2781 surrogate pairs
with `U+FFFD` replacement on unpaired surrogates). -/
@[expose] def utf16LossyStep (st : Option Nat × List Nat) (cu : UInt16) : Option Nat × List Nat :=
  let w := cu.toNat
  match st.1 with
  | none => match isHighSurrogate w with
    | true => (some w, st.2)
    | false => match isLowSurrogate w with | true => (none, 0xFFFD :: st.2) | false => (none, w :: st.2)
  | some hi => match isLowSurrogate w with
    | true => (none, surrogatePairScalar hi w :: st.2)
    | false => match isHighSurrogate w with | true => (some w, 0xFFFD :: st.2) | false => (none, w :: 0xFFFD :: st.2)
/-- Decode an arbitrary `List UInt16` into valid scalars (`List.foldl`). -/
@[expose] def decodeUtf16Lossy (u16 : List UInt16) : List Nat :=
  let fin := u16.foldl utf16LossyStep (none, []); (match fin.1 with | none => fin.2 | some _ => 0xFFFD :: fin.2).reverse
/-- Transcode `List UInt16` into valid UTF-8 (`U+FFFD` on lone surrogates). -/
@[expose] def encodeUtf8LossyFromUtf16 (u16 : List UInt16) : List UInt8 := encodeUtf8 (decodeUtf16Lossy u16)

private theorem bmp_nonSurrogate_isScalar (cu : UInt16)
    (hHi : isHighSurrogate cu.toNat = false) (hLo : isLowSurrogate cu.toNat = false) : isUnicodeScalarNat cu.toNat = true := by
  dsimp only [isUnicodeScalarNat]
  cases hLtD8 : Nat.blt cu.toNat 0xD800 with
  | true => rfl
  | false =>
    dsimp only [isHighSurrogate] at hHi; rw [(nat_ble_iff _ _).mpr ((nat_blt_false_iff _ _).mp hLtD8), Bool.true_and] at hHi
    dsimp only [isLowSurrogate] at hLo; rw [(nat_ble_iff _ _).mpr ((nat_ble_false_iff _ _).mp hHi), Bool.true_and] at hLo
    rw [(nat_ble_iff _ _).mpr ((nat_ble_false_iff _ _).mp hLo), (nat_ble_iff _ _).mpr (Nat.le_trans (Nat.le_of_lt (u16_toNat_lt cu)) leRfl)]; rfl
private def utf16StateWf (st : Option Nat × List Nat) : Prop :=
  (match st.1 with | none => True | some hi => isHighSurrogate hi = true) ∧ allUnicodeScalarB st.2 = true
private def utf16Pot (st : Option Nat × List Nat) : Nat := (encodeUtf8 st.2).length + match st.1 with | none => 0 | some _ => 3
private theorem encodeUtf8_cons_len (u : Nat) (us : List Nat) :
    (encodeUtf8 (u :: us)).length = (encodeUtf8Scalar u).length + (encodeUtf8 us).length := List.length_append
private theorem encodeUtf8Scalar_len_le_4 (u : Nat) : (encodeUtf8Scalar u).length ≤ 4 := by
  dsimp only [encodeUtf8Scalar]; cases Nat.blt u 0x80 with
  | true => exact leRfl | false => cases Nat.blt u 0x800 with | true => exact leRfl | false => cases Nat.blt u 0x10000 <;> exact leRfl
private theorem encodeUtf8Scalar_len_le_3_of_lt {u : Nat} (h : u < 0x10000) : (encodeUtf8Scalar u).length ≤ 3 := by
  dsimp only [encodeUtf8Scalar]; cases Nat.blt u 0x80 with
  | true => exact leRfl | false => cases Nat.blt u 0x800 with | true => exact leRfl | false => rw [(nat_blt_iff _ _).mpr h]; exact leRfl
private theorem encodeUtf8_reverseAux_len :
    ∀ (xs acc : List Nat), (encodeUtf8 (List.reverseAux xs acc)).length = (encodeUtf8 xs).length + (encodeUtf8 acc).length
  | [], acc => by dsimp only [List.reverseAux]; change (encodeUtf8 acc).length = 0 + (encodeUtf8 acc).length; rw [Nat.zero_add]
  | x :: xs, acc => by
    dsimp only [List.reverseAux]
    rw [encodeUtf8_reverseAux_len xs (x :: acc), encodeUtf8_cons_len x acc,
      encodeUtf8_cons_len x xs, Nat.add_left_comm (encodeUtf8 xs).length, Nat.add_assoc]
private theorem utf16LossyStep_inv (st : Option Nat × List Nat) (cu : UInt16) (hWf : utf16StateWf st) :
    utf16StateWf (utf16LossyStep st cu) ∧ utf16Pot (utf16LossyStep st cu) ≤ utf16Pot st + 3 := by
  have hW3 := encodeUtf8Scalar_len_le_3_of_lt (u16_toNat_lt cu)
  have hFFFD : isUnicodeScalarNat 0xFFFD = true := rfl; have hFFFDLen : (encodeUtf8Scalar 0xFFFD).length = 3 := rfl
  cases hP : st.1 with
  | none =>
    dsimp only [utf16LossyStep, utf16StateWf, utf16Pot]; rw [hP]; dsimp only; rw [Nat.add_zero]
    cases hHi : isHighSurrogate cu.toNat with
    | true => exact ⟨⟨hHi, hWf.2⟩, Nat.le_refl _⟩
    | false => cases hLo : isLowSurrogate cu.toNat with
      | true =>
        refine ⟨⟨trivial, allScalar_cons hFFFD hWf.2⟩, ?_⟩
        rw [encodeUtf8_cons_len, hFFFDLen, Nat.add_zero, Nat.add_comm]; exact Nat.le_refl _
      | false =>
        refine ⟨⟨trivial, allScalar_cons (bmp_nonSurrogate_isScalar cu hHi hLo) hWf.2⟩, ?_⟩
        rw [encodeUtf8_cons_len, Nat.add_zero, Nat.add_comm]; exact Nat.add_le_add_left hW3 _
  | some hi =>
    have hHiValid : isHighSurrogate hi = true := by have h1 := hWf.1; rw [hP] at h1; exact h1
    dsimp only [utf16LossyStep, utf16StateWf, utf16Pot]; rw [hP]; dsimp only
    cases hLo : isLowSurrogate cu.toNat with
    | true =>
      have hPair : isUnicodeScalarNat (surrogatePairScalar hi cu.toNat) = true := by
        have hHS := Nat.sub_le_sub_right ((nat_ble_iff _ _).mp (bool_and_right hHiValid)) 0xD800
        have hLS := Nat.sub_le_sub_right ((nat_ble_iff _ _).mp (bool_and_right hLo)) 0xDC00
        have hGe : 0x10000 ≤ surrogatePairScalar hi cu.toNat := by dsimp only [surrogatePairScalar]; rw [Nat.add_assoc]; exact Nat.le_add_right 0x10000 _
        have hLe : surrogatePairScalar hi cu.toNat ≤ 0x10FFFF := Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right 0x400 hHS) 0x10000) hLS
        dsimp only [isUnicodeScalarNat]; rw [(nat_ble_iff 0xE000 _).mpr (Nat.le_trans leRfl hGe), (nat_ble_iff _ 0x10FFFF).mpr hLe]
        cases Nat.blt (surrogatePairScalar hi cu.toNat) 0xD800 <;> rfl
      refine ⟨⟨trivial, allScalar_cons hPair hWf.2⟩, ?_⟩
      rw [encodeUtf8_cons_len, Nat.add_zero, Nat.add_assoc, Nat.add_comm _ (encodeUtf8 st.2).length]
      exact Nat.add_le_add_left (Nat.le_trans (encodeUtf8Scalar_len_le_4 _) leRfl) _
    | false => cases hHi2 : isHighSurrogate cu.toNat with
      | true =>
        refine ⟨⟨hHi2, allScalar_cons hFFFD hWf.2⟩, ?_⟩
        rw [encodeUtf8_cons_len, hFFFDLen, Nat.add_assoc, Nat.add_left_comm 3 (encodeUtf8 st.2).length 3]; exact Nat.le_refl _
      | false =>
        refine ⟨⟨trivial, allScalar_cons (bmp_nonSurrogate_isScalar cu hHi2 hLo) (allScalar_cons hFFFD hWf.2)⟩, ?_⟩
        rw [encodeUtf8_cons_len, encodeUtf8_cons_len, hFFFDLen, Nat.add_zero,
          ← Nat.add_assoc (encodeUtf8Scalar cu.toNat).length 3, Nat.add_comm _ (encodeUtf8 st.2).length, Nat.add_assoc]
        exact Nat.add_le_add_left (Nat.add_le_add_right hW3 3) _
private theorem foldl_utf16_inv :
    ∀ (u16 : List UInt16) (st : Option Nat × List Nat), utf16StateWf st →
      utf16StateWf (u16.foldl utf16LossyStep st) ∧ utf16Pot (u16.foldl utf16LossyStep st) ≤ utf16Pot st + 3 * u16.length
  | [], st, hWf => by dsimp only [List.foldl, List.length]; rw [Nat.mul_zero, Nat.add_zero]; exact ⟨hWf, Nat.le_refl _⟩
  | cu :: rest, st, hWf => by
    let ⟨hWf1, hPot1⟩ := utf16LossyStep_inv st cu hWf; let ⟨hWf2, hPot2⟩ := foldl_utf16_inv rest (utf16LossyStep st cu) hWf1
    refine ⟨hWf2, Nat.le_trans hPot2 ?_⟩
    have hMul : 3 * (cu :: rest).length = 3 + 3 * rest.length := by dsimp only [List.length]; rw [Nat.mul_succ, Nat.add_comm]
    rw [hMul, ← Nat.add_assoc]; exact Nat.add_le_add_right hPot1 _

/-- `encodeUtf8LossyFromUtf16` always produces valid RFC 3629 UTF-8. -/
theorem validUtf8Bytes_encodeUtf8LossyFromUtf16 (u16 : List UInt16) :
    validUtf8Bytes (encodeUtf8LossyFromUtf16 u16) = true := by
  apply validUtf8Bytes_encodeUtf8; let ⟨hWf, _⟩ := foldl_utf16_inv u16 (none, []) ⟨trivial, rfl⟩
  dsimp only [AllUnicodeScalar, decodeUtf16Lossy]
  cases (u16.foldl utf16LossyStep (none, [])).1 with
  | none => exact allUnicodeScalarB_reverseAux _ [] hWf.2 rfl
  | some _ => exact allUnicodeScalarB_reverseAux _ [] (allScalar_cons (rfl : isUnicodeScalarNat 0xFFFD = true) hWf.2) rfl

/-- Tight `3×` transcoding capacity bound (`[propext]` only). -/
theorem utf8_len_le_three_mul_utf16_len (u16 : List UInt16) :
    (encodeUtf8LossyFromUtf16 u16).length ≤ 3 * u16.length := by
  let ⟨_, hPot⟩ := foldl_utf16_inv u16 (none, []) ⟨trivial, rfl⟩; have hNil : (encodeUtf8 []).length = 0 := rfl
  dsimp only [utf16Pot] at hPot; rw [hNil, Nat.add_zero, Nat.zero_add] at hPot
  dsimp only [encodeUtf8LossyFromUtf16, decodeUtf16Lossy]
  let fin := u16.foldl utf16LossyStep (none, [])
  change (encodeUtf8 (List.reverseAux (match fin.1 with | none => fin.2 | some _ => 0xFFFD :: fin.2) [])).length ≤ 3 * u16.length
  rw [encodeUtf8_reverseAux_len, hNil, Nat.add_zero]
  cases hF : fin.1 with
  | none => rw [hF, Nat.add_zero] at hPot; exact hPot
  | some _ => rw [hF] at hPot; rw [encodeUtf8_cons_len, (rfl : (encodeUtf8Scalar 0xFFFD).length = 3), Nat.add_comm]; exact hPot

end Anneal.Codec.Utf
end
