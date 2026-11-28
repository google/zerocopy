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
public import Init.Data.UInt.BasicAux
public import Init.Data.List.Basic
public import Anneal.InitLemmas
public import Anneal.Core.BitValidity
public import Anneal.Codec.Utf

public section

/-!
# First-Customer `zerocopy` `str` & UTF-8 / UTF-16 Canaries (`Utf.Canaries`)

Positive and negative kernel-checked canaries (`0` `._unsafe_rec`, `0`
`sorryAx`, axioms `⊆ [propext]`) exercising `Anneal.Codec.Utf`, bridging both
`isUnicodeScalarNat` and `validUtf8Bytes` to `Trusted.MirSemantics`
(`Anneal.Core.BitValidity` and `Trusted.MirSemantics.Bytes`), and checking
`zerocopy`'s `str` marker traits (`FromZeros` and `TryFromBytes` in
`zerocopy/src/impls.rs`) alongside `core::str` code-point boundary splitting.
-/

namespace Anneal.Codec.Utf.Canaries
open Anneal.InitLemmas Anneal.Core Anneal.Codec.Utf

/-- `Anneal.Codec.Utf.isUnicodeScalarNat` agrees identically with
`Trusted.MirSemantics.isUnicodeScalar` across every `u : Nat` (`[propext]`). -/
theorem isUnicodeScalarNat_eq_isUnicodeScalar (u : Nat) :
    isUnicodeScalarNat u = Trusted.MirSemantics.isUnicodeScalar u := by
  dsimp only [isUnicodeScalarNat, Trusted.MirSemantics.isUnicodeScalar]
  cases hLt : Nat.blt u 0xD800 with
  | true =>
    have hU := (nat_blt_iff _ _).mp hLt
    rw [(nat_ble_iff u 0x10FFFF).mpr
          (Nat.le_of_lt (Nat.lt_trans hU ((nat_blt_iff _ _).mp rfl))),
        (nat_ble_false_iff 0xD800 u).mpr hU]
    rfl
  | false =>
    rw [(nat_ble_iff 0xD800 u).mpr ((nat_blt_false_iff _ _).mp hLt),
        Bool.false_or, Bool.true_and]
    cases hLeDF : Nat.ble u 0xDFFF with
    | true =>
      rw [(nat_ble_false_iff 0xE000 u).mpr
            (Nat.lt_of_le_of_lt ((nat_ble_iff _ _).mp hLeDF)
              ((nat_blt_iff _ _).mp rfl)),
          Bool.false_and]
      cases Nat.ble u 0x10FFFF <;> rfl
    | false =>
      rw [(nat_ble_iff 0xE000 u).mpr ((nat_ble_false_iff _ _).mp hLeDF),
          Bool.true_and]
      cases Nat.ble u 0x10FFFF <;> rfl

private noncomputable def utf8StateGo (st : Utf8State)
    (bs : List UInt8) : Bool :=
  match st with
  | .ready         => Trusted.MirSemantics.validUtf8Go 0 0x80 0xBF bs
  | .need1 _       => Trusted.MirSemantics.validUtf8Go 1 0x80 0xBF bs
  | .need2 lo hi _ => Trusted.MirSemantics.validUtf8Go 2 lo hi bs
  | .need3 lo hi _ => Trusted.MirSemantics.validUtf8Go 3 lo hi bs
  | .err           => false

private theorem nat_beq_false_of_ne {a b : Nat} (hNe : a ≠ b) :
    Nat.beq a b = false := by
  cases h : Nat.beq a b with
  | false => rfl
  | true  => exact False.elim (hNe (nat_eq_of_beq h))

private theorem succ_le_of_le_of_beq_false {c n : Nat} (hLe : c ≤ n)
    (hBeq : Nat.beq n c = false) : c + 1 ≤ n :=
  Nat.lt_of_le_of_ne hLe (fun hEq => by
    rw [hEq, nat_beq_refl n] at hBeq; nomatch hBeq)

private theorem utf8StateGo_ready_lead (n : Nat) (rest : List UInt8)
    (hGe80 : Nat.blt n 0x80 = false) (hGeC2 : Nat.blt n 0xC2 = false) :
    utf8StateGo (utf8LeadStep n) rest =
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
  have hC2 : 0xC2 ≤ n := (nat_blt_false_iff n 0xC2).mp hGeC2
  rw [hGe80, (nat_ble_iff 0xC2 n).mpr hC2, Bool.true_and]
  dsimp only [utf8LeadStep]
  cases hDF : Nat.ble n 0xDF with
  | true => rfl
  | false =>
    have hE0Le : 0xE0 ≤ n := (nat_ble_false_iff n 0xDF).mp hDF
    cases hE0 : Nat.beq n 0xE0 with
    | true => rfl
    | false =>
      have hE1Le : 0xE1 ≤ n := succ_le_of_le_of_beq_false hE0Le hE0
      rw [(nat_ble_iff 0xE1 n).mpr hE1Le, Bool.true_and]
      cases hEC : Nat.ble n 0xEC with
      | true =>
        have hLeEC : n ≤ 0xEC := (nat_ble_iff n 0xEC).mp hEC
        have hLtED : n < 0xED :=
          Nat.lt_of_le_of_lt hLeEC ((nat_blt_iff 0xEC 0xED).mp rfl)
        have hLeEF : n ≤ 0xEF :=
          Nat.le_trans hLeEC ((nat_ble_iff 0xEC 0xEF).mp rfl)
        rw [nat_beq_false_of_ne (Nat.ne_of_lt hLtED),
            (nat_ble_iff n 0xEF).mpr hLeEF]
        rfl
      | false =>
        have hEDLe : 0xED ≤ n := (nat_ble_false_iff n 0xEC).mp hEC
        cases hED : Nat.beq n 0xED with
        | true => rfl
        | false =>
          have hEELe : 0xEE ≤ n := succ_le_of_le_of_beq_false hEDLe hED
          cases hEF : Nat.ble n 0xEF with
          | true => rfl
          | false =>
            have hF0Le : 0xF0 ≤ n := (nat_ble_false_iff n 0xEF).mp hEF
            cases hF0 : Nat.beq n 0xF0 with
            | true => rfl
            | false =>
              have hF1Le : 0xF1 ≤ n := succ_le_of_le_of_beq_false hF0Le hF0
              rw [(nat_ble_iff 0xF1 n).mpr hF1Le, Bool.true_and]
              cases hF3 : Nat.ble n 0xF3 with
              | true => rfl
              | false =>
                cases hF4 : Nat.beq n 0xF4 <;> rfl

private theorem utf8StateGo_step (st : Utf8State) (b : UInt8)
    (rest : List UInt8) :
    utf8StateGo (utf8StepState st b).1 rest = utf8StateGo st (b :: rest) := by
  cases st with
  | err => rfl
  | need1 acc =>
    dsimp only [utf8StepState, utf8StateGo, Trusted.MirSemantics.validUtf8Go]
    cases Nat.ble 0x80 b.toNat && Nat.ble b.toNat 0xBF <;> rfl
  | need2 lo hi acc =>
    dsimp only [utf8StepState, utf8StateGo, Trusted.MirSemantics.validUtf8Go]
    cases Nat.ble lo b.toNat && Nat.ble b.toNat hi <;> rfl
  | need3 lo hi acc =>
    dsimp only [utf8StepState, utf8StateGo, Trusted.MirSemantics.validUtf8Go]
    cases Nat.ble lo b.toNat && Nat.ble b.toNat hi <;> rfl
  | ready =>
    dsimp only [utf8StepState, utf8StateGo, Trusted.MirSemantics.validUtf8Go]
    cases h80 : Nat.blt b.toNat 0x80 with
    | true => rfl
    | false =>
      cases hC2 : Nat.blt b.toNat 0xC2 with
      | true =>
        have hLtC2 : b.toNat < 0xC2 := (nat_blt_iff b.toNat 0xC2).mp hC2
        have hFalseC2 : Nat.ble 0xC2 b.toNat = false :=
          (nat_ble_false_iff 0xC2 b.toNat).mpr hLtC2
        have hLtE0 : b.toNat < 0xE0 :=
          Nat.lt_trans hLtC2 ((nat_blt_iff 0xC2 0xE0).mp rfl)
        have hLtE1 : b.toNat < 0xE1 :=
          Nat.lt_trans hLtC2 ((nat_blt_iff 0xC2 0xE1).mp rfl)
        have hLtED : b.toNat < 0xED :=
          Nat.lt_trans hLtC2 ((nat_blt_iff 0xC2 0xED).mp rfl)
        have hLtF0 : b.toNat < 0xF0 :=
          Nat.lt_trans hLtC2 ((nat_blt_iff 0xC2 0xF0).mp rfl)
        have hLtF1 : b.toNat < 0xF1 :=
          Nat.lt_trans hLtC2 ((nat_blt_iff 0xC2 0xF1).mp rfl)
        have hLtF4 : b.toNat < 0xF4 :=
          Nat.lt_trans hLtC2 ((nat_blt_iff 0xC2 0xF4).mp rfl)
        rw [hFalseC2, Bool.false_and,
            nat_beq_false_of_ne (Nat.ne_of_lt hLtE0),
            nat_beq_false_of_ne (Nat.ne_of_lt hLtED),
            (nat_ble_false_iff 0xE1 b.toNat).mpr hLtE1, Bool.false_and,
            nat_beq_false_of_ne (Nat.ne_of_lt hLtF0),
            (nat_ble_false_iff 0xF1 b.toNat).mpr hLtF1, Bool.false_and,
            nat_beq_false_of_ne (Nat.ne_of_lt hLtF4)]
        rfl
      | false =>
        have h := utf8StateGo_ready_lead b.toNat rest h80 hC2
        rw [h80] at h
        exact h

private theorem runUtf8State_eq_utf8StateGo (bs : List UInt8) :
    ∀ st : Utf8State, isReadyUtf8State (runUtf8State st bs) = utf8StateGo st bs :=
  @List.rec UInt8
    (fun l => ∀ st : Utf8State,
      isReadyUtf8State (runUtf8State st l) = utf8StateGo st l)
    (fun st => by cases st <;> rfl)
    (fun b rest ih st => by
      dsimp only [runUtf8State, List.foldl]
      have hIH := ih (utf8StepState st b).1
      dsimp only [runUtf8State] at hIH
      rw [hIH, utf8StateGo_step st b rest])
    bs

/-- `Anneal.Codec.Utf.validUtf8Bytes` agrees identically with
`Trusted.MirSemantics.validUtf8Bytes` (`Trusted/MirSemantics/Bytes.lean`, used
by `strSliceUtf8InMem`) across every `bs : List UInt8`. -/
theorem validUtf8Bytes_eq_mirValidUtf8Bytes (bs : List UInt8) :
    validUtf8Bytes bs = Trusted.MirSemantics.validUtf8Bytes bs :=
  runUtf8State_eq_utf8StateGo bs .ready

/-- Semantic byte-slice validator for `zerocopy`'s `TryFromBytes for str`
(`zerocopy/src/impls.rs:175-180`): requires initialized `AllocByte`s whose raw
`UInt8` slice satisfies `validUtf8Bytes`. -/
@[expose] noncomputable def strTryFromBytesCheck
    (bs : List Trusted.MirSemantics.AllocByte) : Bool :=
  match Trusted.MirSemantics.initBytes? bs with
  | some raw => validUtf8Bytes raw
  | none => false

/-- `strTryFromBytesCheck` agrees identically with checking
`Trusted.MirSemantics.validUtf8Bytes` over `initBytes? bs`. -/
theorem strTryFromBytesCheck_eq_mirValidUtf8Bytes
    (bs : List Trusted.MirSemantics.AllocByte) :
    strTryFromBytesCheck bs =
      match Trusted.MirSemantics.initBytes? bs with
      | some raw => Trusted.MirSemantics.validUtf8Bytes raw
      | none => false := by
  dsimp only [strTryFromBytesCheck]
  cases Trusted.MirSemantics.initBytes? bs with
  | none => rfl
  | some raw => exact validUtf8Bytes_eq_mirValidUtf8Bytes raw

private theorem validUtf8Bytes_replicate_zero :
    ∀ n : Nat, runUtf8State .ready (List.replicate n (0 : UInt8)) = .ready :=
  @Nat.rec (fun n => runUtf8State .ready (List.replicate n (0 : UInt8)) = .ready)
    rfl (fun _ ih => ih)

/-- `zerocopy/src/impls.rs:165`: `str` implements `FromZeros` — `zeroInitBytes`
slices always pass `strTryFromBytesCheck`. -/
theorem zerocopy_str_isFromZeros (n : Nat) :
    strTryFromBytesCheck (zeroInitBytes n) = true := by
  dsimp only [strTryFromBytesCheck]
  rw [initBytes?_zeroInitBytes n]
  dsimp only [validUtf8Bytes]
  rw [validUtf8Bytes_replicate_zero n]
  rfl

/-- `core::str::split_at_checked` soundness & completeness on `TryFromBytes`-
validated `str` bytes: splitting at `idx ≤ raw.length` yields two valid UTF-8
slices iff `isUtf8CharBoundary raw idx`. -/
theorem core_str_split_at_checked_iff
    {bs : List Trusted.MirSemantics.AllocByte} {raw : List UInt8}
    {idx : Nat} (hInit : Trusted.MirSemantics.initBytes? bs = some raw)
    (hValid : strTryFromBytesCheck bs = true) (hIdx : idx ≤ raw.length) :
    (validUtf8Bytes (raw.take idx) && validUtf8Bytes (raw.drop idx)) =
      isUtf8CharBoundary raw idx := by
  dsimp only [strTryFromBytesCheck] at hValid
  rw [hInit] at hValid
  exact validUtf8_take_drop_iff_charBoundary hValid hIdx

/-- Positive 1/2/3/4-byte scalar round-trip and `core::str::is_char_boundary`
check on `U+20AC` (`[0xE2, 0x82, 0xAC]`: indices `0, 3` pass; `1, 2` fail). -/
theorem canary_utf8_roundtrip_and_split_at :
    let scalars := [0x41, 0x00A2, 0x20AC, 0x10348]
    let euro := encodeUtf8Scalar 0x20AC
    decodeUtf8 (encodeUtf8 scalars) = some scalars ∧
    euro = [0xE2, 0x82, 0xAC] ∧
    isUtf8CharBoundary euro 0 = true ∧ isUtf8CharBoundary euro 1 = false ∧
    isUtf8CharBoundary euro 2 = false ∧ isUtf8CharBoundary euro 3 = true ∧
    (validUtf8Bytes (euro.take 1) && validUtf8Bytes (euro.drop 1)) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative RFC 3629 canaries: rejects 2/3/4-byte overlongs, high/low UTF-16
surrogates (`U+D800`, `U+DFFF`), above-max `U+110000` (`0xF4 0x90 0x80 0x80`)
and `0xF5`, bare continuation `0x80`, truncated multi-byte sequences, and
uninitialized `AllocByte.uninit` in `strTryFromBytesCheck`. -/
theorem canary_utf8_rejects_ill_formed_and_uninit :
    validUtf8Bytes [0xC0, 0xAF] = false ∧ validUtf8Bytes [0xC1, 0xBF] = false ∧
    validUtf8Bytes [0xE0, 0x80, 0x80] = false ∧
    validUtf8Bytes [0xE0, 0x9F, 0xBF] = false ∧
    validUtf8Bytes [0xF0, 0x80, 0x80, 0x80] = false ∧
    validUtf8Bytes [0xF0, 0x8F, 0xBF, 0xBF] = false ∧
    validUtf8Bytes [0xED, 0xA0, 0x80] = false ∧
    validUtf8Bytes [0xED, 0xBF, 0xBF] = false ∧
    validUtf8Bytes [0xF4, 0x90, 0x80, 0x80] = false ∧
    validUtf8Bytes [0xF5, 0x80, 0x80, 0x80] = false ∧
    validUtf8Bytes [0x80] = false ∧ validUtf8Bytes [0xE2, 0x82] = false ∧
    strTryFromBytesCheck [.init 0x41 none, .uninit] = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- UTF-16 transcoding canaries: surrogate pair `[0xD83D, 0xDE00]` (`U+1F600`)
emits `4` bytes (`4 ≤ 3 * 2 = 6`), BMP `[0xFFFF]` emits `3` bytes (witnessing
exact `3 * 1 = 3` bound tightness), and lone surrogates `[0xD800]` and
`[0xDC00]` each emit `U+FFFD` (`[0xEF, 0xBF, 0xBD]`, `3` bytes). -/
theorem canary_utf16_surrogate_pair_lone_and_3x_tightness :
    encodeUtf8LossyFromUtf16 [0xD83D, 0xDE00] = [0xF0, 0x9F, 0x98, 0x80] ∧
    decodeUtf8 (encodeUtf8LossyFromUtf16 [0xD83D, 0xDE00]) = some [0x1F600] ∧
    (encodeUtf8LossyFromUtf16 [0xFFFF]).length =
      3 * ([0xFFFF] : List UInt16).length ∧
    encodeUtf8LossyFromUtf16 [0xD800] = [0xEF, 0xBF, 0xBD] ∧
    encodeUtf8LossyFromUtf16 [0xDC00] = [0xEF, 0xBF, 0xBD] ∧
    encodeUtf8LossyFromUtf16 [0xD800, 0xD83D, 0xDE00] =
      [0xEF, 0xBF, 0xBD, 0xF0, 0x9F, 0x98, 0x80] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Anneal.Codec.Utf.Canaries

end
