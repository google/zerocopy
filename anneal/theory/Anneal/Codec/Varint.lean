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
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Anneal.InitLemmas
public import Anneal.CanonicalDiode

public section

/-!
# Canonical Bounded LEB128 & ZigZag Varint Codecs (`Anneal.Codec.Varint`)

Zero-TCB, Pass-1-pure (`prelude` + locked `Init.*` only, `0` `._unsafe_rec`,
`0` `_sparseCasesOn`, `0` `sorryAx`, axioms `⊆ [propext]`) canonical prefix
codecs for bounded unsigned and signed LEB128 variable-length integers built
atop `Anneal.CanonicalDiode`:

1. **Generic Bounded LEB128 Core (`encodeLeb128Aux`, `decodeLeb128Aux`):**
   Structural `@Nat.rec` encoder, canonical non-overlong decoder (rejecting
   trailing zero continuation bytes, truncated streams, and final-byte
   high-bit overflow), and step-count bound (`≤ maxCont + 1`).
2. **Unsigned 32-bit & 64-bit Varints (`Varint32`, `Varint64`):**
   `1 ≤ len ≤ 5` (5th byte `< 16`) for `UInt32`, `1 ≤ len ≤ 10` (10th byte
   `< 2`) for `UInt64`, with full `PrefixDecEnc`, `PrefixEncDec`,
   `PrefixFree`, `NonEmptyEnc`, and whole-input `Codec.Lawful` theorems.
3. **Non-Negative 32-bit Varint (`Varint32NonNegative`):**
   Bounded domain `n < 2^31`, `1 ≤ len ≤ 5` (5th byte `< 8`), with full
   prefix and whole-input canonicality laws.
4. **ZigZag Bijections & Signed Varints (`VarintS32`, `VarintS64`):**
   Exact bijections `zigzagEncode32`/`zigzagDecode32` (`SInt32 ↔ UInt32`) and
   `zigzagEncode64`/`zigzagDecode64` (`SInt64 ↔ UInt64`), lifted through
   `PrefixCodec.mapBijection` to canonical signed LEB128 prefix codecs.
-/

namespace Anneal.Codec.Varint

open Anneal.InitLemmas
open Anneal.CanonicalDiode

/-! ## Part I: Arithmetic and Bijection Helpers -/

private theorem pow128_eq_pow2 : ∀ k : Nat, Nat.pow 128 k = Nat.pow 2 (7 * k)
  | 0 => rfl
  | k + 1 => by
    rw [nat_pow_succ, pow128_eq_pow2 k]
    have h7 : (128 : Nat) = Nat.pow 2 7 := rfl
    rw [h7, ← nat_pow_add 2 (7 * k) 7, Nat.mul_succ]

private theorem pow128_mul_pow2 (k r : Nat) :
    Nat.pow 128 k * Nat.pow 2 r = Nat.pow 2 (7 * k + r) := by
  rw [pow128_eq_pow2 k, ← nat_pow_add 2 (7 * k) r]

private theorem pow128_4_mul_16 : Nat.pow 128 4 * 16 = Nat.pow 2 32 :=
  pow128_mul_pow2 4 4

private theorem pow128_9_mul_2 : Nat.pow 128 9 * 2 = Nat.pow 2 64 :=
  pow128_mul_pow2 9 1

private theorem pow128_4_mul_8 : Nat.pow 128 4 * 8 = Nat.pow 2 31 :=
  pow128_mul_pow2 4 3

private theorem pow128_pos (k : Nat) : 0 < Nat.pow 128 k := by
  rw [pow128_eq_pow2 k]
  exact nat_two_pow_pos (7 * k)

private theorem div_128_pos_of_ge {n : Nat} (h : 128 ≤ n) : 0 < Nat.div n 128 := by
  cases hD : Nat.div n 128 with
  | succ _ => exact Nat.zero_lt_succ _
  | zero =>
    have hEq := nat_div_add_mod n 128
    rw [hD, Nat.mul_zero, Nat.zero_add] at hEq
    have hLt : Nat.mod n 128 < 128 := nat_mod_lt n (by decide)
    rw [hEq] at hLt
    exact False.elim (Nat.not_lt_of_ge h hLt)

private theorem u8_ofNat_toNat (b : UInt8) : UInt8.ofNat b.toNat = b :=
  u8_eq_of_toNat_eq (u8_toNat_ofNat_of_lt (u8_toNat_lt b))

private theorem u32_ofNat_toNat (v : UInt32) : UInt32.ofNat v.toNat = v :=
  u32_eq_of_toNat_eq (u32_toNat_ofNat_of_lt (u32_toNat_lt v))

private theorem u64_ofNat_toNat (v : UInt64) : UInt64.ofNat v.toNat = v :=
  u64_eq_of_toNat_eq (u64_toNat_ofNat_of_lt (u64_toNat_lt v))

private theorem nat_lt_mul_of_div_lt {lo hi lim : Nat}
    (hLo : lo < 128) (hHi : hi < lim) : lo + 128 * hi < 128 * lim := by
  have h1 : lo + 128 * hi < 128 + 128 * hi := Nat.add_lt_add_right hLo (128 * hi)
  have h2 : 128 + 128 * hi = 128 * (hi + 1) := by
    rw [Nat.mul_succ, Nat.add_comm]
  rw [h2] at h1
  exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left 128 hHi)

private theorem nat_div_add_mul_128 {lo hi : Nat} (hLo : lo < 128) :
    Nat.div (lo + 128 * hi) 128 = hi := by
  rw [nat_add_mul_div_left lo hi (by decide : 0 < 128),
    nat_div_eq_of_lt hLo, Nat.zero_add]

private theorem nat_mod_add_mul_128 {lo hi : Nat} (hLo : lo < 128) :
    Nat.mod (lo + 128 * hi) 128 = lo := by
  rw [nat_add_mul_mod_self_left, nat_mod_eq_of_lt hLo]

/-- Transport a `PrefixCodec B T` along a bijection `(toB, fromB)` between `A`
and `B`, preserving all canonical prefix and whole-input codec laws. -/
@[expose] def mapPrefixCodecBijection {A B T : Type} (p : PrefixCodec B T)
    (toB : A → B) (fromB : B → A) : PrefixCodec A T where
  enc a := p.enc (toB a)
  dec bs := (p.dec bs).map (fun r => (fromB r.1, r.2))

theorem mapPrefixCodecBijection_prefixDecEnc {A B T : Type}
    {p : PrefixCodec B T} {toB : A → B} {fromB : B → A}
    (hDecEnc : PrefixDecEnc p) (hLeft : ∀ a, fromB (toB a) = a) :
    PrefixDecEnc (mapPrefixCodecBijection p toB fromB) := by
  intro a rest
  dsimp only [mapPrefixCodecBijection]
  rw [hDecEnc (toB a) rest, Option.map_some]
  dsimp only
  rw [hLeft a]

theorem mapPrefixCodecBijection_prefixEncDec {A B T : Type}
    {p : PrefixCodec B T} {toB : A → B} {fromB : B → A}
    (hEncDec : PrefixEncDec p) (hRight : ∀ b, toB (fromB b) = b) :
    PrefixEncDec (mapPrefixCodecBijection p toB fromB) := by
  intro bs a rest hDec
  dsimp only [mapPrefixCodecBijection] at hDec
  dsimp only [mapPrefixCodecBijection]
  cases hp : p.dec bs with
  | none =>
    rw [hp] at hDec
    nomatch hDec
  | some r =>
    rw [hp, Option.map_some] at hDec
    injection hDec with hPair
    injection hPair with hA hRest
    rw [← hA, ← hRest, hRight r.1]
    exact hEncDec bs r.1 r.2 hp

theorem mapPrefixCodecBijection_nonEmptyEnc {A B T : Type}
    {p : PrefixCodec B T} {toB : A → B} {fromB : B → A}
    (hNe : NonEmptyEnc p) :
    NonEmptyEnc (mapPrefixCodecBijection p toB fromB) :=
  fun a => hNe (toB a)

/-! ## Part II: Generic Bounded Canonical LEB128 Core -/

/-- Structural `@Nat.rec` LEB128 encoder emitting at most `remCont + 1` bytes.
For `n < 128 ^ remCont * lastLim` with `lastLim ≤ 128`, this emits the unique
canonical non-overlong LEB128 byte sequence for `n`. -/
@[expose] def encodeLeb128Aux (remCont : Nat) (n : Nat) : List UInt8 :=
  @Nat.rec (fun _ => Nat → List UInt8)
    (fun v => [UInt8.ofNat v])
    (fun _ ih v =>
      match Nat.blt v 128 with
      | true => [UInt8.ofNat v]
      | false => UInt8.ofNat (128 + Nat.mod v 128) :: ih (Nat.div v 128))
    remCont n

theorem encodeLeb128Aux_zero (n : Nat) :
    encodeLeb128Aux 0 n = [UInt8.ofNat n] := rfl

theorem encodeLeb128Aux_succ (k n : Nat) :
    encodeLeb128Aux (k + 1) n =
      match Nat.blt n 128 with
      | true => [UInt8.ofNat n]
      | false =>
        UInt8.ofNat (128 + Nat.mod n 128) :: encodeLeb128Aux k (Nat.div n 128) :=
  rfl

/-- Non-zero termination guard used after at least one continuation byte. -/
@[expose] def okNonZero (req : Bool) (x : Nat) : Bool :=
  match req with
  | true => Nat.blt 0 x
  | false => true

/-- Structural `@Nat.rec` canonical bounded LEB128 prefix decoder.
Rejects truncated inputs, trailing zero continuation bytes (`requireNonZero`),
and final-byte overflow (`b.toNat ≥ lastLim`). -/
@[expose] def decodeLeb128Aux (remCont : Nat) (lastLim : Nat)
    (requireNonZero : Bool) (bs : List UInt8) : Option (Nat × List UInt8) :=
  @Nat.rec (fun _ => Bool → List UInt8 → Option (Nat × List UInt8))
    (fun req cur =>
      match cur with
      | [] => none
      | b :: rest =>
        let x := b.toNat
        match Nat.blt x lastLim && okNonZero req x with
        | true => some (x, rest)
        | false => none)
    (fun _ ih req cur =>
      match cur with
      | [] => none
      | b :: rest =>
        let x := b.toNat
        match Nat.blt x 128 with
        | true =>
          match okNonZero req x with
          | true => some (x, rest)
          | false => none
        | false =>
          match ih true rest with
          | none => none
          | some r => some ((x - 128) + 128 * r.1, r.2))
    remCont requireNonZero bs

/-- Number of bytes inspected by `decodeLeb128Aux` (bounded by `remCont + 1`
even on malformed or truncated inputs). -/
@[expose] def decodeLeb128StepsAux (remCont : Nat) (bs : List UInt8) : Nat :=
  @Nat.rec (fun _ => List UInt8 → Nat)
    (fun cur =>
      match cur with
      | [] => 0
      | _ :: _ => 1)
    (fun _ ih cur =>
      match cur with
      | [] => 0
      | b :: rest =>
        match Nat.blt b.toNat 128 with
        | true => 1
        | false => 1 + ih rest)
    remCont bs

/-- Exact wire-length bounds for `encodeLeb128Aux`: always at least `1` byte
and at most `remCont + 1` bytes. -/
theorem encodeLeb128Aux_length_bounds :
    ∀ (remCont n : Nat),
      1 ≤ (encodeLeb128Aux remCont n).length ∧
      (encodeLeb128Aux remCont n).length ≤ remCont + 1
  | 0, _ => ⟨Nat.le_refl 1, Nat.le_refl 1⟩
  | k + 1, n => by
    rw [encodeLeb128Aux_succ]
    cases Nat.blt n 128 with
    | true =>
      exact ⟨Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le (k + 1))⟩
    | false =>
      have ih := encodeLeb128Aux_length_bounds k (Nat.div n 128)
      refine ⟨Nat.succ_le_succ (Nat.zero_le _), ?_⟩
      change (encodeLeb128Aux k (Nat.div n 128)).length + 1 ≤ k + 1 + 1
      exact Nat.succ_le_succ ih.2

theorem encodeLeb128Aux_ne_nil (remCont n : Nat) :
    encodeLeb128Aux remCont n ≠ [] := by
  intro hNil
  have hPos := (encodeLeb128Aux_length_bounds remCont n).1
  rw [hNil] at hPos
  nomatch hPos

/-- Worst-case byte-inspection step count of `decodeLeb128Aux` is at most
`remCont + 1` and at most `bs.length`. -/
theorem decodeLeb128StepsAux_le :
    ∀ (remCont : Nat) (bs : List UInt8),
      decodeLeb128StepsAux remCont bs ≤ remCont + 1 ∧
      decodeLeb128StepsAux remCont bs ≤ bs.length
  | 0, [] => ⟨Nat.zero_le 1, Nat.le_refl 0⟩
  | 0, _ :: _ => ⟨Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le _)⟩
  | k + 1, [] => ⟨Nat.zero_le (k + 2), Nat.le_refl 0⟩
  | k + 1, b :: rest => by
    change (match Nat.blt b.toNat 128 with
      | true => 1
      | false => 1 + decodeLeb128StepsAux k rest) ≤ k + 1 + 1 ∧
      (match Nat.blt b.toNat 128 with
      | true => 1
      | false => 1 + decodeLeb128StepsAux k rest) ≤ rest.length + 1
    cases Nat.blt b.toNat 128 with
    | true =>
      exact ⟨Nat.succ_le_succ (Nat.zero_le (k + 1)),
        Nat.succ_le_succ (Nat.zero_le rest.length)⟩
    | false =>
      have ih := decodeLeb128StepsAux_le k rest
      rw [Nat.add_comm 1 (decodeLeb128StepsAux k rest)]
      exact ⟨Nat.succ_le_succ ih.1, Nat.succ_le_succ ih.2⟩

/-- Generic `PrefixDecEnc` theorem for `decodeLeb128Aux` / `encodeLeb128Aux`. -/
theorem decodeLeb128Aux_encode :
    ∀ (remCont lastLim : Nat) (req : Bool) (n : Nat) (rest : List UInt8),
      lastLim ≤ 128 →
      n < Nat.pow 128 remCont * lastLim →
      (req = true → 0 < n) →
      decodeLeb128Aux remCont lastLim req (encodeLeb128Aux remCont n ++ rest) =
        some (n, rest)
  | 0, lastLim, req, n, rest, hLim, hBound, hNz => by
    rw [nat_pow_zero, Nat.one_mul] at hBound
    have hLt256 : n < Nat.pow 2 8 :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hBound hLim) (by decide)
    have hToNat : (UInt8.ofNat n).toNat = n := u8_toNat_ofNat_of_lt hLt256
    rw [encodeLeb128Aux_zero, List.cons_append, List.nil_append]
    change (match Nat.blt (UInt8.ofNat n).toNat lastLim &&
        okNonZero req (UInt8.ofNat n).toNat with
      | true => some ((UInt8.ofNat n).toNat, rest)
      | false => none) = some (n, rest)
    rw [hToNat, (nat_blt_iff n lastLim).mpr hBound]
    cases req with
    | false => rfl
    | true =>
      dsimp only [okNonZero]
      rw [(nat_blt_iff 0 n).mpr (hNz rfl)]
      rfl
  | k + 1, lastLim, req, n, rest, hLim, hBound, hNz => by
    rw [encodeLeb128Aux_succ]
    cases h128 : Nat.blt n 128 with
    | true =>
      have hLt128 : n < 128 := (nat_blt_iff n 128).mp h128
      have hToNat : (UInt8.ofNat n).toNat = n :=
        u8_toNat_ofNat_of_lt (Nat.lt_trans hLt128 (by decide))
      rw [List.cons_append, List.nil_append]
      change (match Nat.blt (UInt8.ofNat n).toNat 128 with
        | true =>
          match okNonZero req (UInt8.ofNat n).toNat with
          | true => some ((UInt8.ofNat n).toNat, rest)
          | false => none
        | false =>
          match decodeLeb128Aux k lastLim true rest with
          | none => none
          | some r =>
            some (((UInt8.ofNat n).toNat - 128) + 128 * r.1, r.2)) =
        some (n, rest)
      rw [hToNat, h128]
      cases req with
      | false => rfl
      | true =>
        dsimp only [okNonZero]
        rw [(nat_blt_iff 0 n).mpr (hNz rfl)]
    | false =>
      have hGe128 : 128 ≤ n := (nat_blt_false_iff n 128).mp h128
      have hModLt : Nat.mod n 128 < 128 := nat_mod_lt n (by decide)
      have hByteLt : 128 + Nat.mod n 128 < Nat.pow 2 8 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hModLt 128) (by decide)
      have hByteToNat : (UInt8.ofNat (128 + Nat.mod n 128)).toNat =
          128 + Nat.mod n 128 := u8_toNat_ofNat_of_lt hByteLt
      have hByteGe : Nat.blt (128 + Nat.mod n 128) 128 = false :=
        (nat_blt_false_iff _ 128).mpr (Nat.le_add_right 128 (Nat.mod n 128))
      have hDivBound : Nat.div n 128 < Nat.pow 128 k * lastLim := by
        apply nat_div_lt_of_lt_mul
        have hMul : 128 * (Nat.pow 128 k * lastLim) =
            Nat.pow 128 (k + 1) * lastLim := by
          rw [nat_pow_succ, Nat.mul_comm (Nat.pow 128 k) 128, Nat.mul_assoc]
        rw [hMul]
        exact hBound
      have hDivPos : 0 < Nat.div n 128 := div_128_pos_of_ge hGe128
      have ih := decodeLeb128Aux_encode k lastLim true (Nat.div n 128) rest
        hLim hDivBound (fun _ => hDivPos)
      rw [List.cons_append]
      change (match Nat.blt (UInt8.ofNat (128 + Nat.mod n 128)).toNat 128 with
        | true =>
          match okNonZero req (UInt8.ofNat (128 + Nat.mod n 128)).toNat with
          | true =>
            some ((UInt8.ofNat (128 + Nat.mod n 128)).toNat,
              encodeLeb128Aux k (Nat.div n 128) ++ rest)
          | false => none
        | false =>
          match decodeLeb128Aux k lastLim true
              (encodeLeb128Aux k (Nat.div n 128) ++ rest) with
          | none => none
          | some r =>
            some (((UInt8.ofNat (128 + Nat.mod n 128)).toNat - 128) +
              128 * r.1, r.2)) = some (n, rest)
      rw [hByteToNat, hByteGe, ih]
      dsimp only
      rw [nat_add_sub_cancel_left 128 (Nat.mod n 128),
        Nat.add_comm (Nat.mod n 128) (128 * Nat.div n 128),
        nat_div_add_mod n 128]

/-- Generic `PrefixEncDec` and value-bound soundness theorem for
`decodeLeb128Aux`: every accepted wire prefix decodes to an in-range value
whose canonical encoding equals the consumed prefix. -/
theorem decodeLeb128Aux_sound :
    ∀ (remCont lastLim : Nat) (req : Bool) (bs : List UInt8)
      (n : Nat) (rest : List UInt8),
      0 < lastLim →
      lastLim ≤ 128 →
      decodeLeb128Aux remCont lastLim req bs = some (n, rest) →
      n < Nat.pow 128 remCont * lastLim ∧
      (req = true → 0 < n) ∧
      encodeLeb128Aux remCont n ++ rest = bs
  | 0, lastLim, req, [], n, rest, _, _, hDec => by
    nomatch hDec
  | 0, lastLim, req, b :: tl, n, rest, _, _, hDec => by
    change (match Nat.blt b.toNat lastLim && okNonZero req b.toNat with
      | true => some (b.toNat, tl)
      | false => none) = some (n, rest) at hDec
    cases hCond : (Nat.blt b.toNat lastLim && okNonZero req b.toNat) with
    | false =>
      rw [hCond] at hDec
      nomatch hDec
    | true =>
      rw [hCond] at hDec
      injection hDec with hPair
      injection hPair with hN hRest
      subst hN
      subst hRest
      have hLt : b.toNat < lastLim :=
        (nat_blt_iff b.toNat lastLim).mp (bool_and_left hCond)
      have hNz : req = true → 0 < b.toNat := by
        intro hReq
        have hRight := bool_and_right hCond
        rw [hReq] at hRight
        exact (nat_blt_iff 0 b.toNat).mp hRight
      refine ⟨?_, hNz, ?_⟩
      · rw [nat_pow_zero, Nat.one_mul]
        exact hLt
      · rw [encodeLeb128Aux_zero, List.cons_append, List.nil_append,
          u8_ofNat_toNat]
  | k + 1, lastLim, req, [], n, rest, _, _, hDec => by
    nomatch hDec
  | k + 1, lastLim, req, b :: tl, n, rest, hPosLim, hLim, hDec => by
    change (match Nat.blt b.toNat 128 with
      | true =>
        match okNonZero req b.toNat with
        | true => some (b.toNat, tl)
        | false => none
      | false =>
        match decodeLeb128Aux k lastLim true tl with
        | none => none
        | some r => some ((b.toNat - 128) + 128 * r.1, r.2)) =
      some (n, rest) at hDec
    cases h128 : Nat.blt b.toNat 128 with
    | true =>
      rw [h128] at hDec
      have hLt128 : b.toNat < 128 := (nat_blt_iff b.toNat 128).mp h128
      cases hOk : okNonZero req b.toNat with
      | false =>
        rw [hOk] at hDec
        nomatch hDec
      | true =>
        rw [hOk] at hDec
        injection hDec with hPair
        injection hPair with hN hRest
        subst hN
        subst hRest
        have hNz : req = true → 0 < b.toNat := by
          intro hReq
          rw [hReq] at hOk
          exact (nat_blt_iff 0 b.toNat).mp hOk
        have hBound : b.toNat < Nat.pow 128 (k + 1) * lastLim := by
          have hGe1 : 1 ≤ Nat.pow 128 k * lastLim :=
            Nat.mul_le_mul (pow128_pos k) hPosLim
          have h128Le : 128 ≤ Nat.pow 128 (k + 1) * lastLim := by
            rw [nat_pow_succ, Nat.mul_comm (Nat.pow 128 k) 128, Nat.mul_assoc]
            have hMul := Nat.mul_le_mul_left 128 hGe1
            rw [Nat.mul_one] at hMul
            exact hMul
          exact Nat.lt_of_lt_of_le hLt128 h128Le
        refine ⟨hBound, hNz, ?_⟩
        rw [encodeLeb128Aux_succ, h128, List.cons_append, List.nil_append,
          u8_ofNat_toNat]
    | false =>
      rw [h128] at hDec
      have hGe128 : 128 ≤ b.toNat := (nat_blt_false_iff b.toNat 128).mp h128
      cases hSub : decodeLeb128Aux k lastLim true tl with
      | none =>
        rw [hSub] at hDec
        nomatch hDec
      | some r =>
        rw [hSub] at hDec
        injection hDec with hPair
        injection hPair with hN hRest
        subst hN
        subst hRest
        have ih := decodeLeb128Aux_sound k lastLim true tl r.1 r.2
          hPosLim hLim hSub
        have hLoLt : b.toNat - 128 < 128 := by
          have hLt256 : b.toNat < 128 + 128 := u8_toNat_lt b
          have hAdd : (b.toNat - 128) + 128 < 128 + 128 := by
            rw [nat_sub_add_cancel hGe128]
            exact hLt256
          exact nat_lt_of_add_lt_add_right hAdd
        have hHiPos : 0 < r.1 := ih.2.1 rfl
        have hNGe128 : 128 ≤ (b.toNat - 128) + 128 * r.1 := by
          have h1 : 128 ≤ 128 * r.1 := by
            have hM := Nat.mul_le_mul_left 128 hHiPos
            rw [Nat.mul_one] at hM
            exact hM
          exact Nat.le_trans h1 (Nat.le_add_left (128 * r.1) (b.toNat - 128))
        have hNBound :
            (b.toNat - 128) + 128 * r.1 < Nat.pow 128 (k + 1) * lastLim := by
          have hMul : 128 * (Nat.pow 128 k * lastLim) =
              Nat.pow 128 (k + 1) * lastLim := by
            rw [nat_pow_succ, Nat.mul_comm (Nat.pow 128 k) 128, Nat.mul_assoc]
          rw [← hMul]
          exact nat_lt_mul_of_div_lt hLoLt ih.1
        have hNPos : 0 < (b.toNat - 128) + 128 * r.1 :=
          Nat.lt_of_lt_of_le (by decide : 0 < 128) hNGe128
        refine ⟨hNBound, (fun _ => hNPos), ?_⟩
        rw [encodeLeb128Aux_succ, (nat_blt_false_iff _ 128).mpr hNGe128]
        dsimp only
        rw [nat_mod_add_mul_128 hLoLt, nat_div_add_mul_128 hLoLt,
          Nat.add_comm 128 (b.toNat - 128), nat_sub_add_cancel hGe128,
          u8_ofNat_toNat, List.cons_append, ih.2.2]

/-! ## Part III: Unsigned 32-bit and 64-bit Varints -/

/-- Canonical unsigned 32-bit LEB128 encoder (`1 ≤ len ≤ 5`). -/
@[expose] def encodeVarint32 (v : UInt32) : List UInt8 :=
  encodeLeb128Aux 4 v.toNat

/-- Canonical unsigned 32-bit LEB128 prefix decoder (rejects overlong
encodings, truncated streams, and 5th-byte overflow `b₄ ≥ 16`). -/
@[expose] def decodeVarint32 (bs : List UInt8) : Option (UInt32 × List UInt8) :=
  (decodeLeb128Aux 4 16 false bs).map (fun r => (UInt32.ofNat r.1, r.2))

/-- Step count (bytes inspected) of `decodeVarint32` (`≤ 5`). -/
@[expose] def decodeVarint32Steps (bs : List UInt8) : Nat :=
  decodeLeb128StepsAux 4 bs

/-- Canonical prefix codec for unsigned 32-bit LEB128 varints. -/
@[expose] def Varint32 : PrefixCodec UInt32 UInt8 where
  enc := encodeVarint32
  dec := decodeVarint32

theorem encodeVarint32_length_bounds (v : UInt32) :
    1 ≤ (encodeVarint32 v).length ∧ (encodeVarint32 v).length ≤ 5 :=
  encodeLeb128Aux_length_bounds 4 v.toNat

theorem decodeVarint32Steps_le (bs : List UInt8) :
    decodeVarint32Steps bs ≤ 5 :=
  (decodeLeb128StepsAux_le 4 bs).1

theorem varint32_nonEmptyEnc : NonEmptyEnc Varint32 :=
  fun v => encodeLeb128Aux_ne_nil 4 v.toNat

theorem varint32_prefixDecEnc : PrefixDecEnc Varint32 := by
  intro v rest
  dsimp only [Varint32, encodeVarint32, decodeVarint32]
  have hBound : v.toNat < Nat.pow 128 4 * 16 := by
    rw [pow128_4_mul_16]
    exact u32_toNat_lt v
  rw [decodeLeb128Aux_encode 4 16 false v.toNat rest (by decide) hBound
    (fun h => nomatch h), Option.map_some]
  dsimp only
  rw [u32_ofNat_toNat]

theorem varint32_prefixEncDec : PrefixEncDec Varint32 := by
  intro bs v rest hDec
  dsimp only [Varint32, decodeVarint32] at hDec
  dsimp only [Varint32, encodeVarint32]
  cases hRaw : decodeLeb128Aux 4 16 false bs with
  | none =>
    rw [hRaw] at hDec
    nomatch hDec
  | some r =>
    rw [hRaw, Option.map_some] at hDec
    injection hDec with hPair
    injection hPair with hV hRest
    have hSound := decodeLeb128Aux_sound 4 16 false bs r.1 r.2
      (by decide) (by decide) hRaw
    have hLt32 : r.1 < Nat.pow 2 32 := by
      rw [← pow128_4_mul_16]
      exact hSound.1
    rw [← hV, ← hRest, u32_toNat_ofNat_of_lt hLt32]
    exact hSound.2.2

theorem varint32_prefixFree : PrefixFree Varint32 :=
  prefixFree_of_prefixDecEnc varint32_prefixDecEnc

theorem varint32_whole_lawful : Lawful Varint32.whole :=
  ⟨PrefixCodec.whole_decEnc varint32_prefixDecEnc,
   PrefixCodec.whole_encDec varint32_prefixEncDec⟩

/-- Canonical unsigned 64-bit LEB128 encoder (`1 ≤ len ≤ 10`). -/
@[expose] def encodeVarint64 (v : UInt64) : List UInt8 :=
  encodeLeb128Aux 9 v.toNat

/-- Canonical unsigned 64-bit LEB128 prefix decoder (rejects overlong
encodings, truncated streams, and 10th-byte overflow `b₉ ≥ 2`). -/
@[expose] def decodeVarint64 (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  (decodeLeb128Aux 9 2 false bs).map (fun r => (UInt64.ofNat r.1, r.2))

/-- Step count (bytes inspected) of `decodeVarint64` (`≤ 10`). -/
@[expose] def decodeVarint64Steps (bs : List UInt8) : Nat :=
  decodeLeb128StepsAux 9 bs

/-- Canonical prefix codec for unsigned 64-bit LEB128 varints. -/
@[expose] def Varint64 : PrefixCodec UInt64 UInt8 where
  enc := encodeVarint64
  dec := decodeVarint64

theorem encodeVarint64_length_bounds (v : UInt64) :
    1 ≤ (encodeVarint64 v).length ∧ (encodeVarint64 v).length ≤ 10 :=
  encodeLeb128Aux_length_bounds 9 v.toNat

theorem decodeVarint64Steps_le (bs : List UInt8) :
    decodeVarint64Steps bs ≤ 10 :=
  (decodeLeb128StepsAux_le 9 bs).1

theorem varint64_nonEmptyEnc : NonEmptyEnc Varint64 :=
  fun v => encodeLeb128Aux_ne_nil 9 v.toNat

theorem varint64_prefixDecEnc : PrefixDecEnc Varint64 := by
  intro v rest
  dsimp only [Varint64, encodeVarint64, decodeVarint64]
  have hBound : v.toNat < Nat.pow 128 9 * 2 := by
    rw [pow128_9_mul_2]
    exact u64_toNat_lt v
  rw [decodeLeb128Aux_encode 9 2 false v.toNat rest (by decide) hBound
    (fun h => nomatch h), Option.map_some]
  dsimp only
  rw [u64_ofNat_toNat]

theorem varint64_prefixEncDec : PrefixEncDec Varint64 := by
  intro bs v rest hDec
  dsimp only [Varint64, decodeVarint64] at hDec
  dsimp only [Varint64, encodeVarint64]
  cases hRaw : decodeLeb128Aux 9 2 false bs with
  | none =>
    rw [hRaw] at hDec
    nomatch hDec
  | some r =>
    rw [hRaw, Option.map_some] at hDec
    injection hDec with hPair
    injection hPair with hV hRest
    have hSound := decodeLeb128Aux_sound 9 2 false bs r.1 r.2
      (by decide) (by decide) hRaw
    have hLt64 : r.1 < Nat.pow 2 64 := by
      rw [← pow128_9_mul_2]
      exact hSound.1
    rw [← hV, ← hRest, u64_toNat_ofNat_of_lt hLt64]
    exact hSound.2.2

theorem varint64_prefixFree : PrefixFree Varint64 :=
  prefixFree_of_prefixDecEnc varint64_prefixDecEnc

theorem varint64_whole_lawful : Lawful Varint64.whole :=
  ⟨PrefixCodec.whole_decEnc varint64_prefixDecEnc,
   PrefixCodec.whole_encDec varint64_prefixEncDec⟩

/-! ## Part IV: Non-Negative Signed 32-bit Varint (`n < 2^31`) -/

/-- Non-negative 32-bit signed integer value (`0 ≤ val < 2^31`). -/
structure NonNegInt32 where
  val : Nat
  lt : val < Nat.pow 2 31

theorem NonNegInt32.ext {a b : NonNegInt32} (h : a.val = b.val) : a = b := by
  cases a with
  | mk va ha =>
    cases b with
    | mk vb hb =>
      cases h
      rfl

/-- Checked constructor for `NonNegInt32` from a raw `Nat`. -/
@[expose] def mkNonNegInt32Opt (n : Nat) : Option NonNegInt32 :=
  if h : n < Nat.pow 2 31 then some ⟨n, h⟩ else none

theorem mkNonNegInt32Opt_of_lt {n : Nat} (h : n < Nat.pow 2 31) :
    mkNonNegInt32Opt n = some ⟨n, h⟩ :=
  dite_true_of h

/-- Canonical encoder for non-negative signed 32-bit varints (`1 ≤ len ≤ 5`). -/
@[expose] def encodeVarint32NonNegative (v : NonNegInt32) : List UInt8 :=
  encodeLeb128Aux 4 v.val

/-- Canonical decoder for non-negative signed 32-bit varints (5th byte `< 8`).
-/
@[expose] def decodeVarint32NonNegative (bs : List UInt8) :
    Option (NonNegInt32 × List UInt8) :=
  (decodeLeb128Aux 4 8 false bs).bind (fun r =>
    (mkNonNegInt32Opt r.1).map (fun v => (v, r.2)))

/-- Canonical prefix codec for non-negative 32-bit varints (`n < 2^31`). -/
@[expose] def Varint32NonNegative : PrefixCodec NonNegInt32 UInt8 where
  enc := encodeVarint32NonNegative
  dec := decodeVarint32NonNegative

theorem encodeVarint32NonNegative_length_bounds (v : NonNegInt32) :
    1 ≤ (encodeVarint32NonNegative v).length ∧
    (encodeVarint32NonNegative v).length ≤ 5 :=
  encodeLeb128Aux_length_bounds 4 v.val

theorem varint32NonNegative_nonEmptyEnc : NonEmptyEnc Varint32NonNegative :=
  fun v => encodeLeb128Aux_ne_nil 4 v.val

theorem varint32NonNegative_prefixDecEnc : PrefixDecEnc Varint32NonNegative := by
  intro v rest
  dsimp only [Varint32NonNegative, encodeVarint32NonNegative,
    decodeVarint32NonNegative]
  have hBound : v.val < Nat.pow 128 4 * 8 := by
    rw [pow128_4_mul_8]
    exact v.lt
  rw [decodeLeb128Aux_encode 4 8 false v.val rest (by decide) hBound
    (fun h => nomatch h), Option.bind_some]
  dsimp only
  rw [mkNonNegInt32Opt_of_lt v.lt, Option.map_some]

theorem varint32NonNegative_prefixEncDec : PrefixEncDec Varint32NonNegative := by
  intro bs v rest hDec
  dsimp only [Varint32NonNegative, decodeVarint32NonNegative] at hDec
  dsimp only [Varint32NonNegative, encodeVarint32NonNegative]
  cases hRaw : decodeLeb128Aux 4 8 false bs with
  | none =>
    rw [hRaw] at hDec
    nomatch hDec
  | some r =>
    rw [hRaw, Option.bind_some] at hDec
    have hSound := decodeLeb128Aux_sound 4 8 false bs r.1 r.2
      (by decide) (by decide) hRaw
    have hLt31 : r.1 < Nat.pow 2 31 := by
      rw [← pow128_4_mul_8]
      exact hSound.1
    rw [mkNonNegInt32Opt_of_lt hLt31, Option.map_some] at hDec
    injection hDec with hPair
    injection hPair with hV hRest
    have hValEq : v.val = r.1 := (congrArg NonNegInt32.val hV).symm
    rw [hValEq, ← hRest]
    exact hSound.2.2

theorem varint32NonNegative_prefixFree : PrefixFree Varint32NonNegative :=
  prefixFree_of_prefixDecEnc varint32NonNegative_prefixDecEnc

theorem varint32NonNegative_whole_lawful : Lawful Varint32NonNegative.whole :=
  ⟨PrefixCodec.whole_decEnc varint32NonNegative_prefixDecEnc,
   PrefixCodec.whole_encDec varint32NonNegative_prefixEncDec⟩

/-! ## Part V: ZigZag Bijections and Signed LEB128 (`VarintS32`, `VarintS64`) -/

/-- Signed integer range predicate `[-half, half - 1]` for `0 < half`. -/
@[expose] def InSignedRange (half : Nat) (x : Int) : Prop :=
  Int.negSucc (half - 1) ≤ x ∧ x < Int.ofNat half

/-- Signed 32-bit integer in `[-2^31, 2^31 - 1]`. -/
structure SInt32 where
  val : Int
  inRange : InSignedRange (Nat.pow 2 31) val

theorem SInt32.ext {a b : SInt32} (h : a.val = b.val) : a = b := by
  cases a with
  | mk va ha =>
    cases b with
    | mk vb hb =>
      cases h
      rfl

/-- Signed 64-bit integer in `[-2^63, 2^63 - 1]`. -/
structure SInt64 where
  val : Int
  inRange : InSignedRange (Nat.pow 2 63) val

theorem SInt64.ext {a b : SInt64} (h : a.val = b.val) : a = b := by
  cases a with
  | mk va ha =>
    cases b with
    | mk vb hb =>
      cases h
      rfl

/-- Integer-level ZigZag encoding: `0 ↦ 0`, `-1 ↦ 1`, `1 ↦ 2`, `-2 ↦ 3`, … -/
@[expose] def zigzagEncodeInt : Int → Nat
  | .ofNat k => 2 * k
  | .negSucc k => 2 * k + 1

/-- Integer-level ZigZag decoding: even `2k ↦ k`, odd `2k + 1 ↦ -(k + 1)`. -/
@[expose] def zigzagDecodeNat (u : Nat) : Int :=
  match Nat.mod u 2 with
  | 0 => Int.ofNat (Nat.div u 2)
  | _ => Int.negSucc (Nat.div u 2)

theorem zigzagDecodeNat_encodeInt :
    ∀ x : Int, zigzagDecodeNat (zigzagEncodeInt x) = x
  | .ofNat k => by
    dsimp only [zigzagEncodeInt, zigzagDecodeNat]
    rw [nat_mul_mod_right 2 k, nat_mul_div_cancel_left k (by decide : 0 < 2)]
    rfl
  | .negSucc k => by
    dsimp only [zigzagEncodeInt, zigzagDecodeNat]
    rw [nat_mul_add_mod_self_left 2 k 1]
    have hMod1 : Nat.mod 1 2 = 1 := rfl
    rw [hMod1]
    have hDiv : Nat.div (2 * k + 1) 2 = k := by
      rw [Nat.add_comm (2 * k) 1,
        nat_add_mul_div_left 1 k (by decide : 0 < 2)]
      exact Nat.zero_add k
    rw [hDiv]
    rfl

theorem zigzagEncodeInt_decodeNat (u : Nat) :
    zigzagEncodeInt (zigzagDecodeNat u) = u := by
  dsimp only [zigzagDecodeNat]
  have hModLt : Nat.mod u 2 < 2 := nat_mod_lt u (by decide)
  cases hM : Nat.mod u 2 with
  | zero =>
    dsimp only [zigzagEncodeInt]
    have hEq := nat_div_add_mod u 2
    rw [hM, Nat.add_zero] at hEq
    exact hEq
  | succ m =>
    cases m with
    | zero =>
      dsimp only [zigzagEncodeInt]
      have hEq := nat_div_add_mod u 2
      rw [hM] at hEq
      exact hEq
    | succ m' =>
      rw [hM] at hModLt
      exact False.elim (Nat.not_lt_zero m'
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hModLt)))

private theorem zigzagEncodeInt_lt_two_mul {half : Nat} (hPos : 0 < half)
    {x : Int} (hR : InSignedRange half x) :
    zigzagEncodeInt x < 2 * half := by
  cases x with
  | ofNat k =>
    have hk : k < half := (int_ofNat_lt_iff k half).mp hR.2
    dsimp only [zigzagEncodeInt]
    have h1 : 2 * k < 2 * (k + 1) := by
      rw [Nat.mul_succ]
      exact Nat.lt_add_of_pos_right (by decide : 0 < 2)
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left 2 hk)
  | negSucc k =>
    have hkLe : k ≤ half - 1 :=
      (int_negSucc_le_negSucc_iff (half - 1) k).mp hR.1
    have hk : k < half := by
      have hSub : (half - 1) + 1 = half := Nat.sub_add_cancel hPos
      rw [← hSub]
      exact Nat.succ_le_succ hkLe
    dsimp only [zigzagEncodeInt]
    have h1 : 2 * k + 1 < 2 * (k + 1) := by
      rw [Nat.mul_succ]
      exact Nat.add_lt_add_left (by decide : 1 < 2) (2 * k)
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left 2 hk)

theorem zigzagDecodeNat_inRange {half : Nat} (hPos : 0 < half)
    {u : Nat} (hu : u < 2 * half) :
    InSignedRange half (zigzagDecodeNat u) := by
  have hDivLt : Nat.div u 2 < half := nat_div_lt_of_lt_mul hu
  dsimp only [zigzagDecodeNat]
  cases Nat.mod u 2 with
  | zero =>
    exact ⟨int_negSucc_le_ofNat (half - 1) (Nat.div u 2),
      (int_ofNat_lt_iff (Nat.div u 2) half).mpr hDivLt⟩
  | succ _ =>
    have hLeSub : Nat.div u 2 ≤ half - 1 := by
      have hSub : (half - 1) + 1 = half := Nat.sub_add_cancel hPos
      rw [← hSub] at hDivLt
      exact Nat.le_of_succ_le_succ hDivLt
    exact ⟨(int_negSucc_le_negSucc_iff (half - 1) (Nat.div u 2)).mpr hLeSub,
      int_negSucc_lt_ofNat (Nat.div u 2) half⟩

theorem two_mul_pow31 : 2 * Nat.pow 2 31 = Nat.pow 2 32 := by
  rw [Nat.mul_comm, ← nat_pow_succ]

theorem two_mul_pow63 : 2 * Nat.pow 2 63 = Nat.pow 2 64 := by
  rw [Nat.mul_comm, ← nat_pow_succ]

/-- 32-bit ZigZag encoder (`SInt32 → UInt32`). -/
@[expose] def zigzagEncode32 (x : SInt32) : UInt32 :=
  UInt32.ofNat (zigzagEncodeInt x.val)

/-- 32-bit ZigZag decoder (`UInt32 → SInt32`). -/
@[expose] def zigzagDecode32 (u : UInt32) : SInt32 :=
  ⟨zigzagDecodeNat u.toNat,
    zigzagDecodeNat_inRange (nat_two_pow_pos 31)
      (by rw [two_mul_pow31]; exact u32_toNat_lt u)⟩

theorem zigzagEncode32_toNat (x : SInt32) :
    (zigzagEncode32 x).toNat = zigzagEncodeInt x.val := by
  dsimp only [zigzagEncode32]
  apply u32_toNat_ofNat_of_lt
  rw [← two_mul_pow31]
  exact zigzagEncodeInt_lt_two_mul (nat_two_pow_pos 31) x.inRange

theorem zigzagDecode32_encode32 (x : SInt32) :
    zigzagDecode32 (zigzagEncode32 x) = x := by
  apply SInt32.ext
  dsimp only [zigzagDecode32]
  rw [zigzagEncode32_toNat, zigzagDecodeNat_encodeInt]

theorem zigzagEncode32_decode32 (u : UInt32) :
    zigzagEncode32 (zigzagDecode32 u) = u := by
  apply u32_eq_of_toNat_eq
  rw [zigzagEncode32_toNat]
  dsimp only [zigzagDecode32]
  exact zigzagEncodeInt_decodeNat u.toNat

/-- 64-bit ZigZag encoder (`SInt64 → UInt64`). -/
@[expose] def zigzagEncode64 (x : SInt64) : UInt64 :=
  UInt64.ofNat (zigzagEncodeInt x.val)

/-- 64-bit ZigZag decoder (`UInt64 → SInt64`). -/
@[expose] def zigzagDecode64 (u : UInt64) : SInt64 :=
  ⟨zigzagDecodeNat u.toNat,
    zigzagDecodeNat_inRange (nat_two_pow_pos 63)
      (by rw [two_mul_pow63]; exact u64_toNat_lt u)⟩

theorem zigzagEncode64_toNat (x : SInt64) :
    (zigzagEncode64 x).toNat = zigzagEncodeInt x.val := by
  dsimp only [zigzagEncode64]
  apply u64_toNat_ofNat_of_lt
  rw [← two_mul_pow63]
  exact zigzagEncodeInt_lt_two_mul (nat_two_pow_pos 63) x.inRange

theorem zigzagDecode64_encode64 (x : SInt64) :
    zigzagDecode64 (zigzagEncode64 x) = x := by
  apply SInt64.ext
  dsimp only [zigzagDecode64]
  rw [zigzagEncode64_toNat, zigzagDecodeNat_encodeInt]

theorem zigzagEncode64_decode64 (u : UInt64) :
    zigzagEncode64 (zigzagDecode64 u) = u := by
  apply u64_eq_of_toNat_eq
  rw [zigzagEncode64_toNat]
  dsimp only [zigzagDecode64]
  exact zigzagEncodeInt_decodeNat u.toNat

/-- Canonical ZigZag-encoded signed 32-bit LEB128 prefix codec
(`1 ≤ len ≤ 5`). -/
@[expose] def VarintS32 : PrefixCodec SInt32 UInt8 :=
  mapPrefixCodecBijection Varint32 zigzagEncode32 zigzagDecode32

/-- Canonical ZigZag-encoded signed 64-bit LEB128 prefix codec
(`1 ≤ len ≤ 10`). -/
@[expose] def VarintS64 : PrefixCodec SInt64 UInt8 :=
  mapPrefixCodecBijection Varint64 zigzagEncode64 zigzagDecode64

theorem varintS32_length_bounds (x : SInt32) :
    1 ≤ (VarintS32.enc x).length ∧ (VarintS32.enc x).length ≤ 5 :=
  encodeVarint32_length_bounds (zigzagEncode32 x)

theorem varintS32_nonEmptyEnc : NonEmptyEnc VarintS32 :=
  mapPrefixCodecBijection_nonEmptyEnc varint32_nonEmptyEnc

theorem varintS32_prefixDecEnc : PrefixDecEnc VarintS32 :=
  mapPrefixCodecBijection_prefixDecEnc varint32_prefixDecEnc
    zigzagDecode32_encode32

theorem varintS32_prefixEncDec : PrefixEncDec VarintS32 :=
  mapPrefixCodecBijection_prefixEncDec varint32_prefixEncDec
    zigzagEncode32_decode32

theorem varintS32_prefixFree : PrefixFree VarintS32 :=
  prefixFree_of_prefixDecEnc varintS32_prefixDecEnc

theorem varintS32_whole_lawful : Lawful VarintS32.whole :=
  ⟨PrefixCodec.whole_decEnc varintS32_prefixDecEnc,
   PrefixCodec.whole_encDec varintS32_prefixEncDec⟩

theorem varintS64_length_bounds (x : SInt64) :
    1 ≤ (VarintS64.enc x).length ∧ (VarintS64.enc x).length ≤ 10 :=
  encodeVarint64_length_bounds (zigzagEncode64 x)

theorem varintS64_nonEmptyEnc : NonEmptyEnc VarintS64 :=
  mapPrefixCodecBijection_nonEmptyEnc varint64_nonEmptyEnc

theorem varintS64_prefixDecEnc : PrefixDecEnc VarintS64 :=
  mapPrefixCodecBijection_prefixDecEnc varint64_prefixDecEnc
    zigzagDecode64_encode64

theorem varintS64_prefixEncDec : PrefixEncDec VarintS64 :=
  mapPrefixCodecBijection_prefixEncDec varint64_prefixEncDec
    zigzagEncode64_decode64

theorem varintS64_prefixFree : PrefixFree VarintS64 :=
  prefixFree_of_prefixDecEnc varintS64_prefixDecEnc

theorem varintS64_whole_lawful : Lawful VarintS64.whole :=
  ⟨PrefixCodec.whole_decEnc varintS64_prefixDecEnc,
   PrefixCodec.whole_encDec varintS64_prefixEncDec⟩

end Anneal.Codec.Varint

end
