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
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Anneal.InitLemmas
public import Anneal.LinearArith
public import Anneal.Float.SoftFloat
public import Anneal.Float.IeeeCast
public import Anneal.Float.IeeeArith
public import Anneal.Float.ExactInt

public section

/-!
# Low-Precision ML Float Formats, Polarized `NaN` Guards, & SWAR Scales

Zero-TCB, Pass-1-pure (`prelude` + locked `Init.*` only, `0` `._unsafe_rec`,
`0` `sorryAx`, `0` `Classical.choice`, `0` `Quot.sound`, axioms `⊆ [propext]`)
mechanization of low-precision ML interchange and microscaling formats,
polarized `NaN` comparison guards, and saturating `FloatToInt` conversion laws:

1. **IEEE-754 & OCP MX Format Family (`MlFormat`, `MlDecoded`, `mlDecode`):**
   `f32`, `bf16`, `f16`, `fp8E4M3Fn` (OCP finite-only, `NaN` at `0x7F`/`0xFF`,
   max `448`), `fp8E5M2`, and `e8m0Fnu` (unsigned 8-bit biased exponent scale
   `2^-127..2^127` with no zero or infinity and `NaN` at `0xFF`), locked to
   `SoftFloat.decodeBits .binary32`.
2. **Casts, Arithmetic, & SWAR Bit-Level Semantics:**
   Non-saturating (`mlCastRne`) and OCP `SATFINITE` (`mlCastSatRne`) RNE casts,
   `mlAddRne`/`mlMulRne`/`mlAbs`, `bf16 -> f32` 16-bit SWAR shift, and `0x7F00`
   `bf16 -> e8m0` SWAR power-of-two reciprocal scaling (`swarPow2Scale16` vs
   universal clamped `swarPow2Scale16Clamped_universal`).
3. **Polarized `NaN` Guards & Fractional/Saturating `FloatToInt` Laws:**
   Negated disjunctive guards `!(x < lo || x > hi)` and `!(x < 0)` admit quiet
   `NaN`s, whereas conjunctive `x >= lo && x <= hi` implies finiteness and
   UB-free `evalFloatToIntChecked` / `evalFloatToIntSaturating` agreement across
   arbitrary fractional, subnormal, and zero bit patterns.
-/

namespace Anneal.Float

open Anneal.LinearArith

/-! ## Part I: Format Descriptors, Encodings, & Exact Rational Decoding -/

/-- IEEE-754 and Open Compute Project (OCP) ML float and scale formats. -/
inductive MlFormat : Type where
  | f32 : MlFormat | bf16 : MlFormat | f16 : MlFormat
  | fp8E4M3Fn : MlFormat | fp8E5M2 : MlFormat | e8m0Fnu : MlFormat

namespace MlFormat

@[expose] def beq : MlFormat → MlFormat → Bool
  | .f32, .f32 => true | .bf16, .bf16 => true | .f16, .f16 => true
  | .fp8E4M3Fn, .fp8E4M3Fn => true | .fp8E5M2, .fp8E5M2 => true
  | .e8m0Fnu, .e8m0Fnu => true | _, _ => false

@[expose] def width : MlFormat → Nat
  | .f32 => 32 | .bf16 => 16 | .f16 => 16
  | .fp8E4M3Fn => 8 | .fp8E5M2 => 8 | .e8m0Fnu => 8

@[expose] def exponentBits : MlFormat → Nat
  | .f32 => 8 | .bf16 => 8 | .f16 => 5
  | .fp8E4M3Fn => 4 | .fp8E5M2 => 5 | .e8m0Fnu => 8

@[expose] def fractionBits : MlFormat → Nat
  | .f32 => 23 | .bf16 => 7 | .f16 => 10
  | .fp8E4M3Fn => 3 | .fp8E5M2 => 2 | .e8m0Fnu => 0

@[expose] def bias : MlFormat → Nat
  | .f32 => 127 | .bf16 => 127 | .f16 => 15
  | .fp8E4M3Fn => 7 | .fp8E5M2 => 15 | .e8m0Fnu => 127

@[expose] def hasSign : MlFormat → Bool | .e8m0Fnu => false | _ => true

@[expose] def hasZero : MlFormat → Bool | .e8m0Fnu => false | _ => true

@[expose] def hasInf : MlFormat → Bool
  | .fp8E4M3Fn => false | .e8m0Fnu => false | _ => true

@[expose] def allOnesExp (f : MlFormat) : Nat := pow2 f.exponentBits - 1

@[expose] def minExponent : MlFormat → Int
  | .f32 => Int.neg (Int.ofNat 126) | .bf16 => Int.neg (Int.ofNat 126)
  | .f16 => Int.neg (Int.ofNat 14) | .fp8E4M3Fn => Int.neg (Int.ofNat 6)
  | .fp8E5M2 => Int.neg (Int.ofNat 14) | .e8m0Fnu => Int.neg (Int.ofNat 127)

@[expose] def maxExponent : MlFormat → Int
  | .f32 => Int.ofNat 127 | .bf16 => Int.ofNat 127 | .f16 => Int.ofNat 15
  | .fp8E4M3Fn => Int.ofNat 8 | .fp8E5M2 => Int.ofNat 15 | .e8m0Fnu => Int.ofNat 127

/-- Canonical zero encoding when `f.hasZero = true`; `0xFF` (`NaN`) for
`e8m0Fnu`, which has no zero encoding (`0x00` decodes to `2^-127`). -/
@[expose] def zeroBits (f : MlFormat) (neg : Bool) : Nat :=
  match f with | .e8m0Fnu => 255 | _ => if neg then pow2 (f.width - 1) else 0

@[expose] def encodeBits (f : MlFormat) (neg : Bool) (expField fracField : Nat) : Nat :=
  match f with
  | .e8m0Fnu => Nat.mod expField 256
  | _ => (if neg then pow2 (f.width - 1) else 0) + expField * pow2 f.fractionBits + fracField

@[expose] def infBits (f : MlFormat) (neg : Bool) : Nat :=
  match f with
  | .fp8E4M3Fn => encodeBits .fp8E4M3Fn neg 15 7 | .e8m0Fnu => 255
  | _ => encodeBits f neg f.allOnesExp 0

@[expose] def maxFiniteBits (f : MlFormat) (neg : Bool) : Nat :=
  match f with
  | .fp8E4M3Fn => encodeBits .fp8E4M3Fn neg 15 6
  | .e8m0Fnu => if neg then 255 else 254
  | _ => encodeBits f neg (f.allOnesExp - 1) (pow2 f.fractionBits - 1)

@[expose] def preferredNaNBits : MlFormat → Nat
  | .f32 => 0x7FC00000 | .bf16 => 0x7FC0 | .f16 => 0x7E00
  | .fp8E4M3Fn => 0x7F | .fp8E5M2 => 0x7E | .e8m0Fnu => 0xFF

@[expose] def overflowBits (satFinite : Bool) (f : MlFormat) (neg : Bool) : Nat :=
  if satFinite then f.maxFiniteBits neg else f.infBits neg

@[expose] def overflowNonSatBits (f : MlFormat) (neg : Bool) : Nat := f.overflowBits false neg

end MlFormat

/-- Exact mathematical classification of an `MlFormat` bit pattern. -/
inductive MlDecoded : Type where
  | zero (neg : Bool) : MlDecoded
  | finite (neg : Bool) (num den : Nat) : MlDecoded
  | inf (neg : Bool) : MlDecoded
  | nan (neg : Bool) (payload : Nat) : MlDecoded

@[expose] def floatKindToMlDecoded : FloatKind → MlDecoded
  | .zero neg => .zero neg | .finite neg n d => .finite neg n d
  | .inf neg => .inf neg | .nan neg _ payload => .nan neg payload

/-- Bit-exact rational decoder for all six `MlFormat`s (`0` `._unsafe_rec`). -/
@[expose] def mlDecode (f : MlFormat) (bits : Nat) : MlDecoded :=
  match f with
  | .e8m0Fnu =>
    let b := Nat.mod bits 256
    match Nat.beq b 255 with
    | true => .nan false 0
    | false =>
      let nd := powScale 1 1 (Int.sub (Int.ofNat b) (Int.ofNat 127))
      .finite false nd.1 nd.2
  | .fp8E4M3Fn =>
    let b := Nat.mod bits 256
    let neg := Nat.beq (Nat.div b 128) 1
    let exp := Nat.mod (Nat.div b 8) 16; let frac := Nat.mod b 8
    match Nat.beq exp 15 && Nat.beq frac 7 with
    | true => .nan neg frac
    | false =>
      match Nat.beq exp 0 with
      | true =>
        match Nat.beq frac 0 with
        | true => .zero neg
        | false =>
          let nd := powScale frac 1 (Int.sub (Int.neg (Int.ofNat 6)) (Int.ofNat 3))
          .finite neg nd.1 nd.2
      | false =>
        let nd := powScale (8 + frac) 1 (Int.sub (Int.sub (Int.ofNat exp) (Int.ofNat 7)) (Int.ofNat 3))
        .finite neg nd.1 nd.2
  | _ =>
    let w := f.width; let fb := f.fractionBits; let eb := f.exponentBits
    let b := Nat.mod bits (pow2 w)
    let neg := Nat.beq (Nat.div b (pow2 (w - 1))) 1
    let exp := Nat.mod (Nat.div b (pow2 fb)) (pow2 eb); let frac := Nat.mod b (pow2 fb)
    match Nat.beq exp f.allOnesExp with
    | true => match Nat.beq frac 0 with | true => .inf neg | false => .nan neg frac
    | false =>
      match Nat.beq exp 0 with
      | true =>
        match Nat.beq frac 0 with
        | true => .zero neg
        | false =>
          let nd := powScale frac 1 (Int.sub f.minExponent (Int.ofNat fb))
          .finite neg nd.1 nd.2
      | false =>
        let nd := powScale (pow2 fb + frac) 1
          (Int.sub (Int.sub (Int.ofNat exp) (Int.ofNat f.bias)) (Int.ofNat fb))
        .finite neg nd.1 nd.2

@[expose] def mlIsNaN (f : MlFormat) (bits : Nat) : Bool :=
  match mlDecode f bits with | .nan _ _ => true | _ => false
@[expose] def mlIsZero (f : MlFormat) (bits : Nat) : Bool :=
  match mlDecode f bits with | .zero _ => true | _ => false
@[expose] def mlIsFinite (f : MlFormat) (bits : Nat) : Bool :=
  match mlDecode f bits with | .zero _ => true | .finite _ _ _ => true | _ => false
@[expose] def mlIsInfinite (f : MlFormat) (bits : Nat) : Bool :=
  match mlDecode f bits with | .inf _ => true | _ => false
@[expose] def mlIsNonNegative (f : MlFormat) (bits : Nat) : Bool :=
  match mlDecode f bits with
  | .zero _ => true | .finite neg _ _ => !neg | .inf neg => !neg | .nan _ _ => false

/-- `mlDecode .f32` agrees identically with `SoftFloat.decodeBits .binary32`. -/
theorem mlDecode_f32_eq_softFloat (bits : Nat) :
    mlDecode .f32 bits = floatKindToMlDecoded (decodeBits .binary32 (Nat.mod bits (pow2 32))) := by
  have hbLt : Nat.mod bits (pow2 32) < pow2 32 := Nat.mod_lt bits (pow2_pos 32)
  have hDivLt2 : Nat.div (Nat.mod bits (pow2 32)) (pow2 31) < 2 := by
    apply (Nat.div_lt_iff_lt_mul (pow2_pos 31)).mpr; rw [Nat.mul_comm, ← pow2_succ 31]; exact hbLt
  have hSign : Nat.beq (Nat.div (Nat.mod bits (pow2 32)) (pow2 (32 - 1))) 1 =
      Nat.beq (Nat.mod (Nat.div (Nat.mod bits (pow2 32)) (pow2 (32 - 1))) 2) 1 := by
    cases hD : Nat.div (Nat.mod bits (pow2 32)) (pow2 31) with
    | zero => rfl
    | succ k =>
      rw [hD] at hDivLt2
      have hk0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hDivLt2))
      subst hk0; rfl
  dsimp only [mlDecode, decodeBits, unpackBits, MlFormat.width, MlFormat.fractionBits,
    MlFormat.exponentBits, MlFormat.bias, MlFormat.minExponent, IeeeFormat.width,
    IeeeFormat.fractionBits, IeeeFormat.exponentBits]
  have hAll1 : MlFormat.allOnesExp .f32 = IeeeFormat.allOnesExp .binary32 := rfl
  rw [hSign, hAll1]
  cases Nat.beq (Nat.mod (Nat.div (Nat.mod bits (pow2 32)) (pow2 23)) (pow2 8))
      (IeeeFormat.allOnesExp .binary32) with
  | true => cases Nat.beq (Nat.mod (Nat.mod bits (pow2 32)) (pow2 23)) 0 <;> rfl
  | false =>
    cases Nat.beq (Nat.mod (Nat.div (Nat.mod bits (pow2 32)) (pow2 23)) (pow2 8)) 0 with
    | true => cases Nat.beq (Nat.mod (Nat.mod bits (pow2 32)) (pow2 23)) 0 <;> rfl
    | false => rfl

theorem mlIsNaN_f32_eq_softFloat (bits : Nat) :
    mlIsNaN .f32 bits = isNaNBits .binary32 (Nat.mod bits (pow2 32)) := by
  dsimp only [mlIsNaN, isNaNBits]; rw [mlDecode_f32_eq_softFloat]
  cases decodeBits .binary32 (Nat.mod bits (pow2 32)) <;> rfl

/-- `@Nat.rec` range checker and `16 × 16` byte grid (`0` `._unsafe_rec`). -/
@[expose] def checkByteRangeAux (p : Nat → Bool) (base count : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun j acc => p (base + j) && acc) count

theorem checkByteRangeAux_sound (p : Nat → Bool) (base count : Nat) :
    ∀ {j : Nat}, checkByteRangeAux p base count = true → j < count → p (base + j) = true := by
  induction count with
  | zero => intro _ _ hj; exact absurd hj (Nat.not_lt_zero _)
  | succ _ ih =>
    intro j hAll hj; dsimp only [checkByteRangeAux] at hAll
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with
    | inr hLt => exact ih (Anneal.InitLemmas.bool_and_right hAll) hLt
    | inl hEq => rw [hEq]; exact Anneal.InitLemmas.bool_and_left hAll

@[expose] def checkAllBytes256 (p : Nat → Bool) : Bool :=
  checkByteRangeAux (fun hi => checkByteRangeAux p (hi * 16) 16) 0 16

theorem checkAllBytes256_sound {p : Nat → Bool} (h : checkAllBytes256 p = true)
    {b : Nat} (hb : b < 256) : p b = true := by
  have h16 : 0 < 16 := (Anneal.InitLemmas.nat_blt_iff 0 16).mp rfl
  let hi := Nat.div b 16; let lo := Nat.mod b 16
  have hHi : hi < 16 := (Nat.div_lt_iff_lt_mul h16).mpr hb
  have hLo : lo < 16 := Nat.mod_lt b h16
  have hRow := checkByteRangeAux_sound (fun i => checkByteRangeAux p (i * 16) 16) 0 16 h hHi
  rw [Nat.zero_add] at hRow
  have hCell := checkByteRangeAux_sound p (hi * 16) 16 hRow hLo
  have hDecomp : hi * 16 + lo = b := by rw [Nat.mul_comm hi 16]; exact Nat.div_add_mod b 16
  rw [hDecomp] at hCell; exact hCell

/-- OCP `fp8E4M3Fn` has no infinities and encodes `NaN` iff
`b % 256 ∈ {0x7F, 0xFF}`. -/
theorem fp8E4M3Fn_nan_and_no_inf (bits : Nat) :
    mlIsInfinite .fp8E4M3Fn bits = false ∧
    mlIsNaN .fp8E4M3Fn bits = (Nat.beq (Nat.mod bits 256) 0x7F || Nat.beq (Nat.mod bits 256) 0xFF) := by
  let b := Nat.mod bits 256
  have hb : b < 256 := Nat.mod_lt bits ((Anneal.InitLemmas.nat_blt_iff 0 256).mp rfl)
  have hMod : mlDecode .fp8E4M3Fn bits = mlDecode .fp8E4M3Fn b := by
    dsimp only [mlDecode]; rw [Anneal.InitLemmas.nat_mod_mod]
  have hB := checkAllBytes256_sound (p := fun k =>
    !mlIsInfinite .fp8E4M3Fn k && !bne (mlIsNaN .fp8E4M3Fn k) (Nat.beq k 0x7F || Nat.beq k 0xFF)) rfl hb
  have hL := Anneal.InitLemmas.bool_and_left hB; have hR := Anneal.InitLemmas.bool_and_right hB
  dsimp only [mlIsInfinite] at hL; dsimp only [mlIsNaN] at hR
  dsimp only [mlIsInfinite, mlIsNaN]; rw [hMod]
  refine ⟨?_, ?_⟩
  · cases hI : mlDecode .fp8E4M3Fn b <;> rw [hI] at hL <;> first | rfl | nomatch hL
  · cases hI : mlDecode .fp8E4M3Fn b <;> rw [hI] at hR <;>
      cases hC : (Nat.beq b 0x7F || Nat.beq b 0xFF) <;> rw [hC] at hR <;> first | rfl | nomatch hR

/-- OCP MX `e8m0Fnu` encodes `NaN` iff the byte is `0xFF`. -/
theorem e8m0Fnu_nan_and_finite_iff (bits : Nat) :
    mlIsNaN .e8m0Fnu bits = Nat.beq (Nat.mod bits 256) 0xFF ∧
    mlIsFinite .e8m0Fnu bits = !Nat.beq (Nat.mod bits 256) 0xFF := by
  dsimp only [mlIsNaN, mlIsFinite, mlDecode]; cases Nat.beq (Nat.mod bits 256) 255 <;> exact ⟨rfl, rfl⟩

/-- OCP MX `e8m0Fnu` has no zero encoding (`mlIsZero` is identically `false`),
and byte `0x00` decodes to the minimum positive scale `+2^-127`. -/
theorem e8m0Fnu_no_zero_and_zeroByte_decode (bits : Nat) :
    mlIsZero .e8m0Fnu bits = false ∧
    mlDecode .e8m0Fnu 0x00 = .finite false 1 (pow2 127) := by
  refine ⟨?_, rfl⟩
  dsimp only [mlIsZero, mlDecode]
  cases Nat.beq (Nat.mod bits 256) 255 <;> rfl

/-! ## Part II: RNE Casts, Arithmetic, & SWAR Bit-Level Semantics -/

/-- Round `(-1)^neg * (n / d)` to nearest-ties-to-even in `f`. For `e8m0Fnu`
(strictly positive scales `2^-127..2^127`, `0x00 = 2^-127`, `0xFF = NaN`), all
non-positive inputs (`neg = true` or `n = 0`) map to `0xFF`, positive ratios
`< 2^-127` clamp to `0x00`, and positive overflow maps to `0xFE` when
`satFinite = true` and `0xFF` otherwise. -/
@[expose] def mlRoundRatioRneCore (satFinite : Bool) (f : MlFormat) (neg : Bool) (n d : Nat) : Nat :=
  match Nat.beq d 0 with
  | true => f.preferredNaNBits
  | false =>
    match f with
    | .e8m0Fnu =>
      if neg || Nat.beq n 0 then 255
      else
        let e := ratioExponent n d
        if intLtB e f.minExponent then 0
        else if intLtB f.maxExponent e then f.overflowBits satFinite false
        else
          let scaled := powScale n d (Int.neg e)
          let q := roundQuotientTiesToEven scaled.1 scaled.2
          let e' := if Nat.ble 2 q then Int.add e (Int.ofNat 1) else e
          if intLtB f.maxExponent e' then f.overflowBits satFinite false
          else Int.toNat (Int.add e' (Int.ofNat 127))
    | _ =>
      match Nat.beq n 0 with
      | true => f.zeroBits neg
      | false =>
        let exponent := intMax (ratioExponent n d) f.minExponent
        match intLtB f.maxExponent exponent with
        | true => f.overflowBits satFinite neg
        | false =>
          let fb := f.fractionBits
          let scaled := powScale n d (Int.sub (Int.ofNat fb) exponent)
          let significand := roundQuotientTiesToEven scaled.1 scaled.2
          let carry := Nat.ble (pow2 (fb + 1)) significand
          let significand' := if carry then Nat.div significand 2 else significand
          let exponent' := if carry then Int.add exponent (Int.ofNat 1) else exponent
          match intLtB f.maxExponent exponent' with
          | true => f.overflowBits satFinite neg
          | false =>
            match Nat.blt significand' (pow2 fb) with
            | true =>
              if intEqB exponent' f.minExponent then f.encodeBits neg 0 significand'
              else f.preferredNaNBits
            | false =>
              let expField := Int.toNat (Int.add exponent' (Int.ofNat f.bias))
              let fracField := significand' - pow2 fb
              match f with
              | .fp8E4M3Fn =>
                if Nat.beq expField 15 && Nat.beq fracField 7 then f.overflowBits satFinite neg
                else f.encodeBits neg expField fracField
              | _ => f.encodeBits neg expField fracField

@[expose] def mlRoundRatioRne (f : MlFormat) (neg : Bool) (n d : Nat) : Nat :=
  mlRoundRatioRneCore false f neg n d
@[expose] def mlRoundRatioSatRne (f : MlFormat) (neg : Bool) (n d : Nat) : Nat :=
  mlRoundRatioRneCore true f neg n d

@[expose] def mlCastRne (src dst : MlFormat) (bits : Nat) : Nat :=
  match mlDecode src bits with
  | .zero neg => dst.zeroBits neg | .finite neg n d => mlRoundRatioRne dst neg n d
  | .inf neg => dst.overflowBits false neg | .nan _ _ => dst.preferredNaNBits

@[expose] def mlCastSatRne (src dst : MlFormat) (bits : Nat) : Nat :=
  match mlDecode src bits with
  | .zero neg => dst.zeroBits neg | .finite neg n d => mlRoundRatioSatRne dst neg n d
  | .inf neg => dst.overflowBits true neg | .nan _ _ => dst.preferredNaNBits

/-- Uniform `e8m0Fnu` conversion law for unrepresentable non-positive and `NaN`
inputs: every source zero (`±0.0`), negative finite value (`< 0`), `-Inf`, or
`NaN` in any `src : MlFormat` maps to `0xFF` (`NaN`) under both `mlCastRne` and
`mlCastSatRne`, agreeing with `mlRoundRatioRneCore` on zero or negative
ratios. -/
theorem e8m0Fnu_nonpositive_or_nan_cast_eq_nan (src : MlFormat) (bits : Nat)
    (h : mlIsZero src bits = true ∨ mlIsNonNegative src bits = false) :
    mlCastRne src .e8m0Fnu bits = 0xFF ∧
    mlCastSatRne src .e8m0Fnu bits = 0xFF := by
  dsimp only [mlCastRne, mlCastSatRne, mlRoundRatioRne, mlRoundRatioSatRne]
  dsimp only [mlIsZero, mlIsNonNegative] at h
  cases hD : mlDecode src bits with
  | zero _ => exact ⟨rfl, rfl⟩
  | nan _ _ => exact ⟨rfl, rfl⟩
  | finite neg n d =>
    rw [hD] at h
    cases neg with
    | true =>
      dsimp only [mlRoundRatioRneCore]
      cases Nat.beq d 0 <;> exact ⟨rfl, rfl⟩
    | false =>
      cases h with
      | inl hZ => nomatch hZ
      | inr hN => nomatch hN
  | inf neg =>
    rw [hD] at h
    cases neg with
    | true => exact ⟨rfl, rfl⟩
    | false =>
      cases h with
      | inl hZ => nomatch hZ
      | inr hN => nomatch hN

private theorem e8m0Fnu_biased_le_254 {e' : Int}
    (hNotGt : intLtB (Int.ofNat 127) e' = false) :
    Int.toNat (Int.add e' (Int.ofNat 127)) ≤ 254 := by
  cases e' with
  | ofNat k =>
    have hk : k ≤ 127 :=
      Nat.le_of_lt_succ ((Anneal.InitLemmas.nat_ble_false_iff 128 k).mp hNotGt)
    exact Nat.add_le_add_right hk 127
  | negSucc u =>
    change Int.toNat (Int.subNatNat 127 (u + 1)) ≤ 254
    dsimp only [Int.subNatNat]
    cases (u + 1) - 127 with
    | zero =>
      exact Nat.le_trans (Nat.sub_le 127 (u + 1))
        ((Anneal.InitLemmas.nat_ble_iff 127 254).mp rfl)
    | succ _ => exact Nat.zero_le 254

private theorem e8m0Fnu_finite_of_le_254 {r : Nat} (hr : r ≤ 254) :
    r ≤ 0xFE ∧ mlIsFinite .e8m0Fnu r = true := by
  have hLt256 : r < 256 :=
    Nat.lt_of_le_of_lt hr ((Anneal.InitLemmas.nat_blt_iff 254 256).mp rfl)
  refine ⟨hr, ?_⟩
  dsimp only [mlIsFinite, mlDecode]
  rw [Anneal.InitLemmas.nat_mod_eq_of_lt hLt256]
  cases h255 : Nat.beq r 255 with
  | false => rfl
  | true =>
    rw [Anneal.InitLemmas.nat_eq_of_beq h255] at hr
    exact absurd hr (Nat.not_le_of_gt ((Anneal.InitLemmas.nat_blt_iff 254 255).mp rfl))

private theorem bool_ite_cases {α : Type} (b : Bool) (t f : α) {P : α → Prop}
    (ht : b = true → P t) (hf : b = false → P f) :
    P (if b then t else f) := by
  cases b with
  | true => exact ht rfl
  | false => exact hf rfl

/-- Conversely, every strictly positive rational `n / d` (`0 < n`, `0 < d`)
maps under `mlRoundRatioSatRne .e8m0Fnu false n d` to a finite `e8m0Fnu` scale
in `[0x00, 0xFE]`, whereas `neg = true` or `n = 0` maps to `0xFF` (`NaN`) under
both `mlRoundRatioRne` and `mlRoundRatioSatRne`. -/
theorem e8m0Fnu_roundRatio_domain (satFinite neg : Bool) (n d : Nat)
    (hd : 0 < d) :
    ((neg = true ∨ n = 0) →
      mlRoundRatioRneCore satFinite .e8m0Fnu neg n d = 0xFF) ∧
    (0 < n →
      mlRoundRatioSatRne .e8m0Fnu false n d ≤ 0xFE ∧
      mlIsFinite .e8m0Fnu (mlRoundRatioSatRne .e8m0Fnu false n d) = true) := by
  have hd0 : Nat.beq d 0 = false := by
    cases d with | zero => nomatch hd | succ _ => rfl
  refine ⟨fun hNonPos => ?_, fun hn => ?_⟩
  · dsimp only [mlRoundRatioRneCore]
    rw [hd0]
    cases hNonPos with
    | inl hNeg => rw [hNeg]; rfl
    | inr hnZ => rw [hnZ]; cases neg <;> rfl
  · have hn0 : Nat.beq n 0 = false := by
      cases n with | zero => nomatch hn | succ _ => rfl
    have hr : mlRoundRatioSatRne .e8m0Fnu false n d ≤ 254 := by
      dsimp only [mlRoundRatioSatRne, mlRoundRatioRneCore, MlFormat.maxExponent,
        MlFormat.overflowBits, MlFormat.maxFiniteBits]
      rw [hd0, hn0]
      dsimp only
      refine bool_ite_cases (P := (· ≤ 254)) _ _ _ (fun hF => Bool.noConfusion hF) (fun _ => ?_)
      refine bool_ite_cases (P := (· ≤ 254)) _ _ _ (fun _ => Nat.zero_le 254) (fun _ => ?_)
      refine bool_ite_cases (P := (· ≤ 254)) _ _ _ (fun _ => Nat.le_refl 254) (fun _ => ?_)
      exact bool_ite_cases (P := (· ≤ 254)) _ _ _ (fun _ => Nat.le_refl 254)
        (fun hOv => e8m0Fnu_biased_le_254 hOv)
    exact e8m0Fnu_finite_of_le_254 hr

@[expose] def mlAddRne (fmt : MlFormat) (aBits bBits : Nat) : Nat :=
  match mlDecode fmt aBits, mlDecode fmt bBits with
  | .nan _ _, _ => fmt.preferredNaNBits | _, .nan _ _ => fmt.preferredNaNBits
  | .inf na, .inf nb => if bne na nb then fmt.preferredNaNBits else fmt.infBits na
  | .inf na, _ => fmt.infBits na | _, .inf nb => fmt.infBits nb
  | .zero na, .zero nb => fmt.zeroBits (na && nb)
  | .zero _, .finite nb nbN nbD => mlRoundRatioRne fmt nb nbN nbD
  | .finite na naN naD, .zero _ => mlRoundRatioRne fmt na naN naD
  | .finite na naN naD, .finite nb nbN nbD =>
    let lhs := naN * nbD; let rhs := nbN * naD; let den := naD * nbD
    if !bne na nb then mlRoundRatioRne fmt na (lhs + rhs) den
    else if Nat.beq lhs rhs then fmt.zeroBits false
    else if Nat.blt rhs lhs then mlRoundRatioRne fmt na (lhs - rhs) den
    else mlRoundRatioRne fmt nb (rhs - lhs) den

@[expose] def mlMulRne (fmt : MlFormat) (aBits bBits : Nat) : Nat :=
  match mlDecode fmt aBits, mlDecode fmt bBits with
  | .nan _ _, _ => fmt.preferredNaNBits | _, .nan _ _ => fmt.preferredNaNBits
  | .inf _, .zero _ => fmt.preferredNaNBits | .zero _, .inf _ => fmt.preferredNaNBits
  | .inf na, .inf nb => fmt.infBits (bne na nb)
  | .inf na, .finite nb _ _ => fmt.infBits (bne na nb)
  | .finite na _ _, .inf nb => fmt.infBits (bne na nb)
  | .zero na, .zero nb => fmt.zeroBits (bne na nb)
  | .zero na, .finite nb _ _ => fmt.zeroBits (bne na nb)
  | .finite na _ _, .zero nb => fmt.zeroBits (bne na nb)
  | .finite na naN naD, .finite nb nbN nbD => mlRoundRatioRne fmt (bne na nb) (naN * nbN) (naD * nbD)

@[expose] def mlAbs (fmt : MlFormat) (bits : Nat) : Nat :=
  match fmt with | .e8m0Fnu => Nat.mod bits 256 | _ => Nat.mod bits (pow2 (fmt.width - 1))

/-- SWAR 16-bit left-shift widening `bf16 -> f32` (`(b & 0xFFFF) << 16`). -/
@[expose] def bf16ToF32Swar (bits : Nat) : Nat := Nat.mod bits (pow2 16) * pow2 16

private theorem swar_shift_fields_abstract (b k p7 p15 p16 p23 p31 p32 : Nat)
    (hk : 0 < k) (hp7 : 0 < p7) (hbLt : b < p16)
    (h32 : p32 = p16 * k) (h31 : p31 = p15 * k) (h23 : p23 = p7 * k) :
    Nat.mod (b * k) p32 = b * k ∧
    Nat.div (b * k) p31 = Nat.div b p15 ∧
    Nat.div (b * k) p23 = Nat.div b p7 ∧
    Nat.mod (b * k) p23 = Nat.mod b p7 * k ∧
    Nat.beq (Nat.mod b p7 * k) 0 = Nat.beq (Nat.mod b p7) 0 := by
  have hMod32 : Nat.mod (b * k) p32 = b * k := by
    rw [h32]; exact Anneal.InitLemmas.nat_mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hbLt hk)
  have hSign : Nat.div (b * k) p31 = Nat.div b p15 := by
    rw [h31]; exact Nat.mul_div_mul_right b p15 hk
  have hExp : Nat.div (b * k) p23 = Nat.div b p7 := by
    rw [h23]; exact Nat.mul_div_mul_right b p7 hk
  have hFrac : Nat.mod (b * k) p23 = Nat.mod b p7 * k := by
    have hSplit : b * k = Nat.mod b p7 * k + p23 * Nat.div b p7 := by
      have hD := congrArg (· * k) (Anneal.InitLemmas.nat_div_add_mod b p7).symm
      change b * k = (p7 * Nat.div b p7 + Nat.mod b p7) * k at hD
      have hMul23 : p7 * Nat.div b p7 * k = p23 * Nat.div b p7 := by
        rw [Nat.mul_assoc, Nat.mul_comm (Nat.div b p7) k, ← Nat.mul_assoc, ← h23]
      rw [Nat.add_mul, hMul23, Nat.add_comm] at hD; exact hD
    have hRemLt : Nat.mod b p7 * k < p23 := by
      rw [h23]; exact Nat.mul_lt_mul_of_pos_right (Anneal.InitLemmas.nat_mod_lt b hp7) hk
    rw [hSplit, Anneal.InitLemmas.nat_add_mul_mod_self_left,
        Anneal.InitLemmas.nat_mod_eq_of_lt hRemLt]
  have hFrac0 : Nat.beq (Nat.mod b p7 * k) 0 = Nat.beq (Nat.mod b p7) 0 := by
    cases Nat.mod b p7 with
    | zero => rw [Nat.zero_mul]
    | succ m =>
      cases hP : (m + 1) * k with
      | zero => exact absurd (hP ▸ Nat.mul_pos (Nat.zero_lt_succ m) hk) (Nat.lt_irrefl 0)
      | succ _ => rfl
  exact ⟨hMod32, hSign, hExp, hFrac, hFrac0⟩

private theorem mlDecode_f32_shift_classes (bits k : Nat)
    (hk16 : pow2 MlFormat.bf16.width = k)
    (hFields :
      let b := Nat.mod bits k
      Nat.mod (b * k) (pow2 MlFormat.f32.width) = b * k ∧
      Nat.div (b * k) (pow2 (MlFormat.f32.width - 1)) = Nat.div b (pow2 (MlFormat.bf16.width - 1)) ∧
      Nat.div (b * k) (pow2 MlFormat.f32.fractionBits) = Nat.div b (pow2 MlFormat.bf16.fractionBits) ∧
      Nat.mod (b * k) (pow2 MlFormat.f32.fractionBits) = Nat.mod b (pow2 MlFormat.bf16.fractionBits) * k ∧
      Nat.beq (Nat.mod b (pow2 MlFormat.bf16.fractionBits) * k) 0 =
        Nat.beq (Nat.mod b (pow2 MlFormat.bf16.fractionBits)) 0) :
    mlIsNaN .f32 (Nat.mod bits k * k) = mlIsNaN .bf16 bits ∧
    mlIsFinite .f32 (Nat.mod bits k * k) = mlIsFinite .bf16 bits ∧
    mlIsZero .f32 (Nat.mod bits k * k) = mlIsZero .bf16 bits := by
  let ⟨hMod32, hSign, hExp, hFrac, hFrac0⟩ := hFields
  have hAll1 : MlFormat.allOnesExp .f32 = MlFormat.allOnesExp .bf16 := rfl
  have hEb : MlFormat.exponentBits .f32 = MlFormat.exponentBits .bf16 := rfl
  dsimp only [mlIsNaN, mlIsFinite, mlIsZero, mlDecode]
  rw [hk16, hMod32, hSign, hExp, hFrac, hFrac0, hAll1, hEb]
  cases Nat.beq (Nat.mod (Nat.div (Nat.mod bits k) (pow2 MlFormat.bf16.fractionBits))
      (pow2 MlFormat.bf16.exponentBits)) (MlFormat.allOnesExp .bf16) <;>
    cases Nat.beq (Nat.mod (Nat.mod bits k) (pow2 MlFormat.bf16.fractionBits)) 0 <;>
    cases Nat.beq (Nat.mod (Nat.div (Nat.mod bits k) (pow2 MlFormat.bf16.fractionBits))
      (pow2 MlFormat.bf16.exponentBits)) 0 <;> exact ⟨rfl, rfl, rfl⟩

theorem bf16ToF32Swar_preserves_classes (bits : Nat) :
    mlIsNaN .f32 (bf16ToF32Swar bits) = mlIsNaN .bf16 bits ∧
    mlIsFinite .f32 (bf16ToF32Swar bits) = mlIsFinite .bf16 bits ∧
    mlIsZero .f32 (bf16ToF32Swar bits) = mlIsZero .bf16 bits :=
  mlDecode_f32_shift_classes bits (pow2 16) rfl
    (swar_shift_fields_abstract (Nat.mod bits (pow2 16)) (pow2 16)
      (pow2 MlFormat.bf16.fractionBits) (pow2 (MlFormat.bf16.width - 1)) (pow2 16)
      (pow2 MlFormat.f32.fractionBits) (pow2 (MlFormat.f32.width - 1)) (pow2 MlFormat.f32.width)
      (pow2_pos 16) (pow2_pos 7) (Anneal.InitLemmas.nat_mod_lt bits (pow2_pos 16))
      (pow2_add 16 16) (pow2_add 15 16) (pow2_add 7 16))

/-- Exact `bf16` encoding of `2 / 448 = 1 / 224` (`0x3B92`). -/
@[expose] def mxE4M3MaxInvScaleBf16 : Nat := 0x3B92

theorem mxE4M3MaxInvScaleBf16_exact : mlRoundRatioRne .bf16 false 2 448 = mxE4M3MaxInvScaleBf16 := rfl

/-- Unguarded `0x7F00` SWAR power-of-two `bf16` to
`(scaleBf16, invScaleBf16, e8m0)`. -/
@[expose] def swarPow2Scale16 (mBf16 : Nat) : Nat × Nat × Nat :=
  let sExp := Nat.mod (Nat.div (mlMulRne .bf16 mBf16 mxE4M3MaxInvScaleBf16) 128) 256
  let sInt16 := sExp * 128
  (sInt16, Nat.mod (0x7F00 + 65536 - sInt16) 65536, sExp)

/-- Clamp an 8-bit biased exponent into `[1, 253]`. -/
@[expose] def clampPow2Exp (rawExp : Nat) : Nat :=
  match Nat.beq rawExp 0 with
  | true => 1
  | false => match Nat.ble 254 rawExp with | true => 253 | false => rawExp

/-- Clamped `NaN`-free repair of `swarPow2Scale16`. -/
@[expose] def swarPow2Scale16Clamped (mBf16 : Nat) : Nat × Nat × Nat :=
  let sExp := clampPow2Exp (Nat.mod (Nat.div (mlMulRne .bf16 mBf16 mxE4M3MaxInvScaleBf16) 128) 256)
  (sExp * 128, (254 - sExp) * 128, sExp)

theorem clampPow2Exp_bounds (rawExp : Nat) :
    1 ≤ clampPow2Exp rawExp ∧ clampPow2Exp rawExp ≤ 253 := by
  dsimp only [clampPow2Exp]
  cases h0 : Nat.beq rawExp 0 with
  | true => exact ⟨Nat.le_refl 1, (Anneal.InitLemmas.nat_ble_iff 1 253).mp rfl⟩
  | false =>
    cases h254 : Nat.ble 254 rawExp with
    | true => exact ⟨(Anneal.InitLemmas.nat_ble_iff 1 253).mp rfl, Nat.le_refl 253⟩
    | false =>
      have hGe1 : 1 ≤ rawExp := by
        cases hR : rawExp with | zero => rw [hR] at h0; nomatch h0 | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
      exact ⟨hGe1, Nat.le_of_lt_succ ((Anneal.InitLemmas.nat_ble_false_iff 254 rawExp).mp h254)⟩

private def checkSwarSafeBucket (rawExp : Nat) : Bool :=
  let e := clampPow2Exp rawExp; let s := e * 128; let invS := (254 - e) * 128
  !Nat.beq e 0xFF && !mlIsNaN .e8m0Fnu e && mlIsFinite .bf16 s &&
    mlIsFinite .bf16 invS && Nat.beq (mlMulRne .bf16 s invS) 0x3F80

/-- Universal safety & exact reciprocal theorem for `swarPow2Scale16Clamped`. -/
theorem swarPow2Scale16Clamped_universal (mBf16 : Nat) :
    let res := swarPow2Scale16Clamped mBf16
    let s := res.1; let invS := res.2.1; let e8m0 := res.2.2
    1 ≤ e8m0 ∧ e8m0 ≤ 253 ∧ Nat.beq e8m0 0xFF = false ∧
    mlIsNaN .e8m0Fnu e8m0 = false ∧
    mlIsFinite .bf16 s = true ∧ mlIsFinite .bf16 invS = true ∧
    e8m0 + (254 - e8m0) = 254 ∧ mlMulRne .bf16 s invS = 0x3F80 := by
  let rawExp := Nat.mod (Nat.div (mlMulRne .bf16 mBf16 mxE4M3MaxInvScaleBf16) 128) 256
  have hB := clampPow2Exp_bounds rawExp
  have hSum : clampPow2Exp rawExp + (254 - clampPow2Exp rawExp) = 254 :=
    Nat.add_sub_of_le (Nat.le_trans hB.2 ((Anneal.InitLemmas.nat_ble_iff 253 254).mp rfl))
  have hRawLt : rawExp < 256 :=
    Anneal.InitLemmas.nat_mod_lt _ ((Anneal.InitLemmas.nat_blt_iff 0 256).mp rfl)
  have hBkt := checkAllBytes256_sound (p := checkSwarSafeBucket) rfl hRawLt
  dsimp only [checkSwarSafeBucket] at hBkt
  have hMul := Anneal.InitLemmas.nat_eq_of_beq (Anneal.InitLemmas.bool_and_right hBkt)
  have h1 := Anneal.InitLemmas.bool_and_left hBkt
  have h2 := Anneal.InitLemmas.bool_and_left h1
  have h3 := Anneal.InitLemmas.bool_and_left h2
  exact ⟨hB.1, hB.2,
    Anneal.InitLemmas.bool_not_true_eq_false (Anneal.InitLemmas.bool_and_left h3),
    Anneal.InitLemmas.bool_not_true_eq_false (Anneal.InitLemmas.bool_and_right h3),
    Anneal.InitLemmas.bool_and_right h2, Anneal.InitLemmas.bool_and_right h1, hSum, hMul⟩

/-! ## Part III: Polarized `NaN` Comparison Guards & `FloatToInt` Laws -/

@[expose] def mlPartialCompare (f : MlFormat) (lhsBits rhsBits : Nat) : Option FloatOrd :=
  match mlDecode f lhsBits, mlDecode f rhsBits with
  | .nan _ _, _ => none | _, .nan _ _ => none
  | .inf ln, .inf rn =>
    some (match ln, rn with | true, true => .eq | false, false => .eq | true, false => .lt | false, true => .gt)
  | .inf ln, _ => some (if ln then .lt else .gt)
  | _, .inf rn => some (if rn then .gt else .lt)
  | .zero _, .zero _ => some .eq
  | .zero _, .finite rn rnum _ => some (if Nat.beq rnum 0 then .eq else if rn then .gt else .lt)
  | .finite ln lnum _, .zero _ => some (if Nat.beq lnum 0 then .eq else if ln then .lt else .gt)
  | .finite ln lnum lden, .finite rn rnum rden =>
    let lv := Int.mul (signedNum ln lnum) (Int.ofNat rden)
    let rv := Int.mul (signedNum rn rnum) (Int.ofNat lden)
    some (if intLtB lv rv then .lt else if intEqB lv rv then .eq else .gt)

@[expose] def mlCmp (op : FloatCmpOp) (f : MlFormat) (lhsBits rhsBits : Nat) : Bool :=
  match op, mlPartialCompare f lhsBits rhsBits with
  | .eq, some .eq => true | .ne, some .eq => false | .ne, _ => true
  | .lt, some .lt => true | .le, some .lt => true | .le, some .eq => true
  | .gt, some .gt => true | .ge, some .gt => true | .ge, some .eq => true
  | _, _ => false

@[expose] def mlNegatedDisjunctiveGuard (f : MlFormat) (x lo hi : Nat) : Bool :=
  !(mlCmp .lt f x lo || mlCmp .gt f x hi)
@[expose] def mlConjunctiveGuard (f : MlFormat) (x lo hi : Nat) : Bool :=
  mlCmp .ge f x lo && mlCmp .le f x hi

/-- Polarized `NaN` trap on `MlFormat`: `!(x < lo || x > hi)` and `!(x < 0)`
admit `NaN`, whereas `mlIsNonNegative` rejects `NaN`. -/
theorem mlNegatedDisjunctiveGuard_admits_nan (f : MlFormat) (lo hi : Nat)
    {nanBits : Nat} (hNaN : mlIsNaN f nanBits = true) :
    mlNegatedDisjunctiveGuard f nanBits lo hi = true ∧
    (!mlCmp .lt f nanBits 0) = true ∧
    (!mlCmp .lt f nanBits (f.zeroBits false)) = true ∧
    mlIsNonNegative f nanBits = false := by
  dsimp only [mlNegatedDisjunctiveGuard, mlCmp, mlPartialCompare, mlIsNonNegative]
  dsimp only [mlIsNaN] at hNaN
  cases hD : mlDecode f nanBits with
  | nan _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | zero _ | finite _ _ _ | inf _ => rw [hD] at hNaN; nomatch hNaN

/-- Conjunctive guard `x >= lo && x <= hi` with finite `lo, hi` implies `x` is
finite (rejecting both `NaN` and `±Inf`) and ordered in `[lo, hi]`. -/
theorem mlConjunctiveGuard_implies_finite_and_in_range (f : MlFormat)
    {x lo hi : Nat} (hLoFin : mlIsFinite f lo = true) (hHiFin : mlIsFinite f hi = true)
    (hGuard : mlConjunctiveGuard f x lo hi = true) :
    mlIsFinite f x = true ∧ mlIsNaN f x = false ∧
    mlCmp .ge f x lo = true ∧ mlCmp .le f x hi = true := by
  have hGe0 := Anneal.InitLemmas.bool_and_left hGuard
  have hLe0 := Anneal.InitLemmas.bool_and_right hGuard
  have hGe := hGe0; have hLe := hLe0
  dsimp only [mlIsFinite] at hLoFin; dsimp only [mlIsFinite] at hHiFin
  dsimp only [mlCmp, mlPartialCompare] at hGe; dsimp only [mlCmp, mlPartialCompare] at hLe
  dsimp only [mlIsFinite, mlIsNaN]
  cases hDx : mlDecode f x with
  | zero _ | finite _ _ _ => exact ⟨rfl, rfl, hGe0, hLe0⟩
  | nan _ _ => rw [hDx] at hGe; nomatch hGe
  | inf xn =>
    cases xn with
    | true =>
      rw [hDx] at hGe
      cases hDl : mlDecode f lo with
      | zero _ | finite _ _ _ => rw [hDl] at hGe; nomatch hGe
      | inf _ | nan _ _ => rw [hDl] at hLoFin; nomatch hLoFin
    | false =>
      rw [hDx] at hLe
      cases hDh : mlDecode f hi with
      | zero _ | finite _ _ _ => rw [hDh] at hLe; nomatch hLe
      | inf _ | nan _ _ => rw [hDh] at hHiFin; nomatch hHiFin

private theorem ieee_abs_fields_eq (w1 fb eb x : Nat) (hSplit : pow2 w1 = pow2 fb * pow2 eb) :
    let b0 := Nat.mod x (pow2 w1 * 2); let lo := Nat.mod x (pow2 w1)
    Nat.mod lo (pow2 w1 * 2) = lo ∧ Nat.div lo (pow2 w1) = 0 ∧
    Nat.mod (Nat.div b0 (pow2 fb)) (pow2 eb) = Nat.mod (Nat.div lo (pow2 fb)) (pow2 eb) ∧
    Nat.mod b0 (pow2 fb) = Nat.mod lo (pow2 fb) := by
  let b0 := Nat.mod x (pow2 w1 * 2); let lo := Nat.mod x (pow2 w1)
  have hLoLtW1 : lo < pow2 w1 := Anneal.InitLemmas.nat_mod_lt x (pow2_pos w1)
  have hLoLtW : lo < pow2 w1 * 2 := by
    rw [Nat.mul_two]; exact Nat.lt_of_lt_of_le hLoLtW1 (Nat.le_add_right _ _)
  have hDecomp : b0 = lo + pow2 w1 * Nat.div b0 (pow2 w1) := by
    have hD := Anneal.InitLemmas.nat_div_add_mod b0 (pow2 w1)
    rw [Anneal.InitLemmas.nat_mod_mod_mul_left x (pow2 w1) 2, Nat.add_comm] at hD; exact hD.symm
  have hM : pow2 w1 * Nat.div b0 (pow2 w1) = pow2 fb * (pow2 eb * Nat.div b0 (pow2 w1)) := by
    rw [hSplit, Nat.mul_assoc]
  have hFrac : Nat.mod b0 (pow2 fb) = Nat.mod lo (pow2 fb) := by
    rw [hDecomp, hM, Anneal.InitLemmas.nat_add_mul_mod_self_left]
  have hExp : Nat.mod (Nat.div b0 (pow2 fb)) (pow2 eb) = Nat.mod (Nat.div lo (pow2 fb)) (pow2 eb) := by
    rw [hDecomp, hM, Anneal.InitLemmas.nat_add_mul_div_left lo _ (pow2_pos fb),
        Anneal.InitLemmas.nat_add_mul_mod_self_left]
  exact ⟨Anneal.InitLemmas.nat_mod_eq_of_lt hLoLtW,
         Anneal.InitLemmas.nat_div_eq_of_lt hLoLtW1, hExp, hFrac⟩

/-- Universal `mlAbs` non-negativity:
`mlIsNonNegative f (mlAbs f x) = !mlIsNaN f x`. -/
theorem mlIsNonNegative_mlAbs_eq_not_isNaN (f : MlFormat) (x : Nat) :
    mlIsNonNegative f (mlAbs f x) = !mlIsNaN f x := by
  have h256 : 0 < 256 := (Anneal.InitLemmas.nat_blt_iff 0 256).mp rfl
  cases f with
  | e8m0Fnu =>
    dsimp only [mlAbs, mlIsNonNegative, mlIsNaN, mlDecode]
    rw [Anneal.InitLemmas.nat_mod_mod]; cases Nat.beq (Nat.mod x 256) 255 <;> rfl
  | fp8E4M3Fn =>
    let b := Nat.mod x 256
    have hB := checkAllBytes256_sound (p := fun k =>
      !bne (mlIsNonNegative .fp8E4M3Fn (mlAbs .fp8E4M3Fn k)) (!mlIsNaN .fp8E4M3Fn k))
      rfl (Anneal.InitLemmas.nat_mod_lt x h256)
    have hAbsMod : mlAbs .fp8E4M3Fn x = mlAbs .fp8E4M3Fn b :=
      (Anneal.InitLemmas.nat_mod_mod_mul_left x 128 2).symm
    have hDecMod : mlIsNaN .fp8E4M3Fn x = mlIsNaN .fp8E4M3Fn b := by
      dsimp only [mlIsNaN, mlDecode]; rw [Anneal.InitLemmas.nat_mod_mod]
    rw [hAbsMod, hDecMod]
    cases hL : mlIsNonNegative .fp8E4M3Fn (mlAbs .fp8E4M3Fn b) <;>
      cases hR : mlIsNaN .fp8E4M3Fn b <;> rw [hL, hR] at hB <;> first | rfl | nomatch hB
  | fp8E5M2 =>
    let b := Nat.mod x 256
    have hB := checkAllBytes256_sound (p := fun k =>
      !bne (mlIsNonNegative .fp8E5M2 (mlAbs .fp8E5M2 k)) (!mlIsNaN .fp8E5M2 k))
      rfl (Anneal.InitLemmas.nat_mod_lt x h256)
    have hAbsMod : mlAbs .fp8E5M2 x = mlAbs .fp8E5M2 b :=
      (Anneal.InitLemmas.nat_mod_mod_mul_left x 128 2).symm
    have hDecMod : mlIsNaN .fp8E5M2 x = mlIsNaN .fp8E5M2 b := by
      have h8 : pow2 8 = 256 := rfl
      dsimp only [mlIsNaN, mlDecode, MlFormat.width]; rw [h8, Anneal.InitLemmas.nat_mod_mod]
    rw [hAbsMod, hDecMod]
    cases hL : mlIsNonNegative .fp8E5M2 (mlAbs .fp8E5M2 b) <;>
      cases hR : mlIsNaN .fp8E5M2 b <;> rw [hL, hR] at hB <;> first | rfl | nomatch hB
  | f32 =>
    have ⟨hM, hD, hE, hF⟩ := ieee_abs_fields_eq 31 23 8 x rfl
    dsimp only [mlAbs, mlIsNonNegative, mlIsNaN, mlDecode, MlFormat.width,
      MlFormat.fractionBits, MlFormat.exponentBits]
    rw [pow2_succ 31, hM, hD, hE, hF]
    cases Nat.beq (Nat.mod (Nat.div (Nat.mod x (pow2 31)) (pow2 23)) (pow2 8)) _ <;>
      cases Nat.beq (Nat.mod (Nat.mod x (pow2 31)) (pow2 23)) 0 <;>
      cases Nat.beq (Nat.mod (Nat.div (Nat.mod x (pow2 31)) (pow2 23)) (pow2 8)) 0 <;> rfl
  | bf16 =>
    have ⟨hM, hD, hE, hF⟩ := ieee_abs_fields_eq 15 7 8 x rfl
    dsimp only [mlAbs, mlIsNonNegative, mlIsNaN, mlDecode, MlFormat.width,
      MlFormat.fractionBits, MlFormat.exponentBits]
    rw [pow2_succ 15, hM, hD, hE, hF]
    cases Nat.beq (Nat.mod (Nat.div (Nat.mod x (pow2 15)) (pow2 7)) (pow2 8)) _ <;>
      cases Nat.beq (Nat.mod (Nat.mod x (pow2 15)) (pow2 7)) 0 <;>
      cases Nat.beq (Nat.mod (Nat.div (Nat.mod x (pow2 15)) (pow2 7)) (pow2 8)) 0 <;> rfl
  | f16 =>
    have ⟨hM, hD, hE, hF⟩ := ieee_abs_fields_eq 15 10 5 x rfl
    dsimp only [mlAbs, mlIsNonNegative, mlIsNaN, mlDecode, MlFormat.width,
      MlFormat.fractionBits, MlFormat.exponentBits]
    rw [pow2_succ 15, hM, hD, hE, hF]
    cases Nat.beq (Nat.mod (Nat.div (Nat.mod x (pow2 15)) (pow2 10)) (pow2 5)) _ <;>
      cases Nat.beq (Nat.mod (Nat.mod x (pow2 15)) (pow2 10)) 0 <;>
      cases Nat.beq (Nat.mod (Nat.div (Nat.mod x (pow2 15)) (pow2 10)) (pow2 5)) 0 <;> rfl

/-- Saturating `MlFormat -> FloatScalarInt` conversion (`NaN ↦ 0`). -/
@[expose] def mlFloatToIntSaturating (src : MlFormat) (bits : Nat)
    (target : FloatIntTarget) (pw : FloatPtrWidth) : FloatScalarInt :=
  let lo := target.minValue pw; let hi := target.maxValue pw
  let val :=
    match mlDecode src bits with
    | .nan _ _ => Int.ofNat 0 | .inf neg => if neg then lo else hi
    | .zero _ => Int.ofNat 0 | .finite neg n d => clampInt lo hi (truncRatio neg n d)
  ⟨encodeTwosComplement (target.bitWidth pw) val, target.byteWidth pw⟩

theorem mlFloatToIntSaturating_of_isNaN (src : MlFormat) {bits : Nat}
    (target : FloatIntTarget) (pw : FloatPtrWidth) (hNaN : mlIsNaN src bits = true) :
    (mlFloatToIntSaturating src bits target pw).bits = 0 := by
  dsimp only [mlFloatToIntSaturating]; dsimp only [mlIsNaN] at hNaN
  cases hD : mlDecode src bits with
  | nan _ _ => exact Nat.zero_mod _
  | zero _ | finite _ _ _ | inf _ => rw [hD] at hNaN; nomatch hNaN

/-- Computable exact-integer witness for an `IeeeFormat` bound
(`rfl` on literals). -/
@[expose] def representsExactInt (f : IeeeFormat) (bits : Nat) (z : Int) : Bool :=
  match decodeBits f (Nat.mod bits (pow2 f.width)) with
  | .zero _ => intEqB z (Int.ofNat 0)
  | .finite neg n d => !Nat.beq d 0 && intEqB (signedNum neg n) (Int.mul z (Int.ofNat d))
  | _ => false

/-- Bridge from `Anneal.Float.ExactInt`: every in-range `encInt f z` satisfies
`representsExactInt f (encInt f z) z = true`. -/
theorem representsExactInt_encInt {f : IeeeFormat} {z : Int} (h : inExactIntRange f z = true) :
    representsExactInt f (encInt f z) z = true := by
  dsimp only [representsExactInt]; rw [Anneal.InitLemmas.nat_mod_eq_of_lt (encInt_lt_width f z)]
  cases isFiniteOrZero_encInt h with
  | inl hZ => rw [hZ.2, hZ.1]; rfl
  | inr hF =>
    let ⟨_, _, d, hDec, hPos, _, _, hVal⟩ := hF.2
    rw [hDec]; dsimp only; rw [hVal]
    have hd0 : (!Nat.beq d 0) = true := by cases d with | zero => nomatch hPos | succ _ => rfl
    have hRefl : ∀ a : Int, intEqB a a = true := fun a => by
      cases a <;> exact Anneal.InitLemmas.nat_beq_refl _
    rw [hd0, hRefl]; rfl

/-- Mathematical integer produced by
`evalFloatToIntSaturating f bits target pw`. -/
@[expose] def ieeeFloatToIntVal (f : IeeeFormat) (bits : Nat)
    (target : FloatIntTarget) (pw : FloatPtrWidth) : Int :=
  floatToIntValue (decodeBits f (Nat.mod bits (pow2 f.width))) (target.minValue pw) (target.maxValue pw)

private theorem int_ofNat_mul_ml (a b : Nat) : Int.mul (Int.ofNat a) (Int.ofNat b) = Int.ofNat (a * b) := rfl
private theorem int_zero_mul_nat (k : Nat) : Int.mul (Int.ofNat 0) (Int.ofNat k) = Int.ofNat 0 := by
  change Int.ofNat (0 * k) = Int.ofNat 0; rw [Nat.zero_mul]
private theorem intEq_of_intEqB {a b : Int} (h : intEqB a b = true) : a = b := by
  cases a <;> cases b <;> first
    | exact congrArg Int.ofNat (Anneal.InitLemmas.nat_eq_of_beq h)
    | exact congrArg Int.negSucc (Anneal.InitLemmas.nat_eq_of_beq h)
    | nomatch h
private theorem int_mul_comm_ml (a b : Int) : Int.mul a b = Int.mul b a :=
  intBalance_eq_of_eq (intBalance_mul (intBalance_self a) (intBalance_self b))
    (intBalance_of_add_eq (intBalance_mul (intBalance_self b) (intBalance_self a))
      (by rw [Nat.mul_comm (intPos b) (intPos a), Nat.mul_comm (intNeg b) (intNeg a),
              Nat.mul_comm (intPos b) (intNeg a), Nat.mul_comm (intNeg b) (intPos a),
              Nat.add_comm (intNeg a * intPos b) (intPos a * intNeg b)]))
private theorem int_neg_mul_left_ml (a b : Int) : Int.mul (Int.neg a) b = Int.neg (Int.mul a b) :=
  intBalance_eq_of_eq (intBalance_mul (intBalance_neg (intBalance_self a)) (intBalance_self b))
    (intBalance_of_add_eq (intBalance_neg (intBalance_mul (intBalance_self a) (intBalance_self b)))
      (by rw [Nat.add_comm (intPos a * intNeg b), Nat.add_comm (intPos a * intPos b)]))
private theorem int_mul_ofNat_assoc_ml (x : Int) (k1 k2 : Nat) :
    Int.mul (Int.mul x (Int.ofNat k1)) (Int.ofNat k2) = Int.mul x (Int.ofNat (k1 * k2)) := by
  cases x with
  | ofNat m => exact congrArg Int.ofNat (Nat.mul_assoc m k1 k2)
  | negSucc _ =>
    rw [int_mul_negSucc_left, int_neg_mul_left_ml, int_mul_negSucc_left,
        int_ofNat_mul_ml, int_ofNat_mul_ml, int_ofNat_mul_ml, Nat.mul_assoc]
private theorem int_le_cancel_pos_right {a b : Int} {k : Nat} (hk : 0 < k)
    (h : Int.mul a (Int.ofNat k) ≤ Int.mul b (Int.ofNat k)) : a ≤ b := by
  have ha := intBalance_self a; have hb := intBalance_self b
  rw [int_mul_comm_ml a, int_mul_comm_ml b,
      intBalance_le (intBalance_mul_nat k ha) (intBalance_mul_nat k hb),
      ← Nat.mul_add, ← Nat.mul_add] at h
  exact (intBalance_le ha hb).mpr (Nat.le_of_mul_le_mul_left h hk)

private theorem decodeBits_finite_den_pos (f : IeeeFormat) (b : Nat)
    {neg : Bool} {n d : Nat} (h : decodeBits f b = .finite neg n d) : 0 < d := by
  have hPS : ∀ (m : Nat) (s : Int), 0 < (powScale m 1 s).2 := fun _ s => by
    cases s with | ofNat _ => exact Nat.zero_lt_succ 0 | negSucc u => dsimp only [powScale]; rw [Nat.one_mul]; exact pow2_pos (u + 1)
  dsimp only [decodeBits] at h
  cases h1 : Nat.beq (unpackBits f b).exponent f.allOnesExp with
  | true => rw [h1] at h; cases hF : Nat.beq (unpackBits f b).fraction 0 <;> rw [hF] at h <;> nomatch h
  | false =>
    rw [h1] at h
    cases h0 : Nat.beq (unpackBits f b).exponent 0 with
    | true =>
      rw [h0] at h
      cases hF : Nat.beq (unpackBits f b).fraction 0 with
      | true => rw [hF] at h; nomatch h
      | false => rw [hF] at h; injection h with _ _ hd; rw [← hd]; exact hPS _ _
    | false => rw [h0] at h; injection h with _ _ hd; rw [← hd]; exact hPS _ _

private theorem truncRatio_le_of_scaled_le (neg : Bool) (n : Nat) {d : Nat}
    (hd : 0 < d) (B : Int) (hLe : signedNum neg n ≤ Int.mul B (Int.ofNat d)) :
    truncRatio neg n d ≤ B := by
  cases neg with
  | false =>
    cases B with
    | ofNat m =>
      have hLt : n < (m + 1) * d := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.lt_of_le_of_lt ((Anneal.InitLemmas.int_ofNat_le_iff n (m * d)).mp hLe) (Nat.lt_add_of_pos_right hd)
      exact (Anneal.InitLemmas.int_ofNat_le_iff _ m).mpr (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr hLt))
    | negSucc m =>
      rw [int_mul_negSucc_left, int_ofNat_mul_ml] at hLe
      cases hP : (m + 1) * d with
      | zero => exact False.elim (Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_succ m) hd) hP)
      | succ u => rw [hP] at hLe; exact False.elim (Anneal.InitLemmas.int_not_ofNat_le_negSucc n u hLe)
  | true =>
    cases B with
    | ofNat m =>
      dsimp only [truncRatio]
      cases Nat.div n d with
      | zero => exact Anneal.InitLemmas.int_ofNat_zero_le m
      | succ q => exact Anneal.InitLemmas.int_negSucc_le_ofNat q m
    | negSucc m =>
      rw [int_mul_negSucc_left, int_ofNat_mul_ml] at hLe
      change Int.neg (Int.ofNat n) ≤ Int.neg (Int.ofNat ((m + 1) * d)) at hLe
      have hMulLe : (m + 1) * d ≤ n := by
        have hB := (intBalance_le (intBalance_neg (intBalance_ofNat n))
          (intBalance_neg (intBalance_ofNat ((m + 1) * d)))).mp hLe
        change 0 + (m + 1) * d ≤ 0 + n at hB; rw [Nat.zero_add, Nat.zero_add] at hB; exact hB
      have hDivGe : m + 1 ≤ Nat.div n d := (Nat.le_div_iff_mul_le hd).mpr hMulLe
      change Int.neg (Int.ofNat (Nat.div n d)) ≤ Int.negSucc m
      exact (intBalance_le (intBalance_neg (intBalance_ofNat (Nat.div n d)))
        (intBalance_self (Int.negSucc m))).mpr
        (by change 0 + (m + 1) ≤ 0 + Nat.div n d; rw [Nat.zero_add, Nat.zero_add]; exact hDivGe)

private theorem le_truncRatio_of_scaled_le (neg : Bool) (n : Nat) {d : Nat}
    (hd : 0 < d) (A : Int) (hGe : Int.mul A (Int.ofNat d) ≤ signedNum neg n) :
    A ≤ truncRatio neg n d := by
  cases neg with
  | false =>
    cases A with
    | ofNat m =>
      exact (Anneal.InitLemmas.int_ofNat_le_iff m _).mpr
        ((Nat.le_div_iff_mul_le hd).mpr ((Anneal.InitLemmas.int_ofNat_le_iff (m * d) n).mp hGe))
    | negSucc m => exact Anneal.InitLemmas.int_negSucc_le_ofNat m _
  | true =>
    cases A with
    | ofNat m =>
      change Int.ofNat (m * d) ≤ Int.neg (Int.ofNat n) at hGe
      cases m with
      | zero =>
        cases n with
        | zero =>
          dsimp only [truncRatio]; rw [Anneal.InitLemmas.nat_div_eq_of_lt hd]
          exact Anneal.InitLemmas.int_le_refl (Int.ofNat 0)
        | succ k => exact False.elim (Anneal.InitLemmas.int_not_ofNat_le_negSucc (0 * d) k hGe)
      | succ m' =>
        cases n with
        | zero =>
          exact False.elim (Nat.not_lt_of_ge ((Anneal.InitLemmas.int_ofNat_le_iff _ 0).mp hGe)
            (Nat.mul_pos (Nat.zero_lt_succ m') hd))
        | succ k => exact False.elim (Anneal.InitLemmas.int_not_ofNat_le_negSucc ((m' + 1) * d) k hGe)
    | negSucc m =>
      rw [int_mul_negSucc_left, int_ofNat_mul_ml] at hGe
      change Int.neg (Int.ofNat ((m + 1) * d)) ≤ Int.neg (Int.ofNat n) at hGe
      have hNat : n ≤ (m + 1) * d := by
        have hB := (intBalance_le (intBalance_neg (intBalance_ofNat ((m + 1) * d)))
          (intBalance_neg (intBalance_ofNat n))).mp hGe
        change 0 + n ≤ 0 + (m + 1) * d at hB; rw [Nat.zero_add, Nat.zero_add] at hB; exact hB
      have hLt : n < (m + 2) * d := by
        have hStep : (m + 2) * d = (m + 1) * d + d := by
          change ((m + 1) + 1) * d = _; rw [Nat.add_mul, Nat.one_mul]
        rw [hStep]; exact Nat.lt_of_le_of_lt hNat (Nat.lt_add_of_pos_right hd)
      have hDivLe : Nat.div n d ≤ m + 1 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr hLt)
      change Int.negSucc m ≤ Int.neg (Int.ofNat (Nat.div n d))
      exact (intBalance_le (intBalance_self (Int.negSucc m))
        (intBalance_neg (intBalance_ofNat (Nat.div n d)))).mpr
        (by change 0 + Nat.div n d ≤ 0 + (m + 1); rw [Nat.zero_add, Nat.zero_add]; exact hDivLe)

private theorem int_rv_le_lv_of_not_lt {lv rv : Int} (hNotLt : intLtB lv rv = false) : rv ≤ lv := by
  dsimp only [intLtB] at hNotLt
  have hL := intBalance_self lv; have hR := intBalance_self rv
  cases Nat.lt_or_ge (intPos lv + intNeg rv) (intPos rv + intNeg lv) with
  | inr hGe => exact (intBalance_le hR hL).mpr hGe
  | inl hLt =>
    have hStep : Int.add lv (Int.ofNat 1) ≤ rv :=
      (intBalance_le (intBalance_add hL (intBalance_ofNat 1)) hR).mpr
        (by change (intPos lv + 1) + intNeg rv ≤ intPos rv + (intNeg lv + 0)
            rw [Nat.add_zero, Nat.add_right_comm]; exact hLt)
    rw [(intLeB_iff_le _ _).mpr hStep] at hNotLt; nomatch hNotLt

private theorem int_lv_le_rv_of_le_ord {lv rv : Int}
    (h : (match some (if intLtB lv rv then FloatOrd.lt else if intEqB lv rv then .eq else .gt) with
          | some .lt => true | some .eq => true | _ => false) = true) : lv ≤ rv := by
  cases hLt : intLtB lv rv with
  | true =>
    have h0 : lv ≤ Int.add lv (Int.ofNat 1) :=
      (intBalance_le (intBalance_self lv) (intBalance_add (intBalance_self lv) (intBalance_ofNat 1))).mpr
        (by change intPos lv + (intNeg lv + 0) ≤ (intPos lv + 1) + intNeg lv
            rw [Nat.add_zero, Nat.add_right_comm (intPos lv) 1]; exact Nat.le_succ _)
    exact Anneal.InitLemmas.int_le_trans h0 ((intLeB_iff_le _ _).mp hLt)
  | false =>
    rw [hLt] at h
    cases hEq : intEqB lv rv with
    | true => rw [intEq_of_intEqB hEq]; exact Anneal.InitLemmas.int_le_refl rv
    | false => rw [hEq] at h; nomatch h

private theorem cmp_ge_exactInt_scaled {f : IeeeFormat} {x loBits : Nat} {loInt : Int}
    (hRep : representsExactInt f loBits loInt = true) (hGe : evalFloatCmp .ge f x loBits = true) :
    (∃ s, decodeBits f (Nat.mod x (pow2 f.width)) = .zero s ∧ loInt ≤ Int.ofNat 0) ∨
    (∃ xn xnum xden, decodeBits f (Nat.mod x (pow2 f.width)) = .finite xn xnum xden ∧
      0 < xden ∧ Int.mul loInt (Int.ofNat xden) ≤ signedNum xn xnum) ∨
    decodeBits f (Nat.mod x (pow2 f.width)) = .inf false := by
  dsimp only [representsExactInt] at hRep
  dsimp only [evalFloatCmp, evalFloatPartialCompare] at hGe
  cases hDx : decodeBits f (Nat.mod x (pow2 f.width)) with
  | nan _ _ _ => rw [hDx] at hGe; nomatch hGe
  | inf xn =>
    cases xn with
    | false => exact Or.inr (Or.inr rfl)
    | true =>
      rw [hDx] at hGe
      cases hDl : decodeBits f (Nat.mod loBits (pow2 f.width)) with
      | zero _ | finite _ _ _ => rw [hDl] at hGe; nomatch hGe
      | inf _ | nan _ _ _ => rw [hDl] at hRep; nomatch hRep
  | zero xs =>
    rw [hDx] at hGe; refine Or.inl ⟨xs, rfl, ?_⟩
    cases hDl : decodeBits f (Nat.mod loBits (pow2 f.width)) with
    | nan _ _ _ | inf _ => rw [hDl] at hRep; nomatch hRep
    | zero _ => rw [hDl] at hRep; rw [intEq_of_intEqB hRep]; exact Anneal.InitLemmas.int_le_refl _
    | finite ln lnum lden =>
      rw [hDl] at hRep hGe; dsimp only at hGe
      have hdPos := decodeBits_finite_den_pos f _ hDl
      have hEq := intEq_of_intEqB (Anneal.InitLemmas.bool_and_right hRep)
      have hSgnLe0 : signedNum ln lnum ≤ Int.ofNat 0 := by
        cases hZ : Nat.beq lnum 0 with
        | true => rw [Anneal.InitLemmas.nat_eq_of_beq hZ]; cases ln <;> exact Anneal.InitLemmas.int_le_refl _
        | false =>
          rw [hZ] at hGe
          cases ln with
          | false => nomatch hGe
          | true => exact (intBalance_le (intBalance_neg (intBalance_ofNat lnum)) (intBalance_ofNat 0)).mpr (Nat.zero_le _)
      exact int_le_cancel_pos_right hdPos (by rw [← hEq, int_zero_mul_nat]; exact hSgnLe0)
  | finite xn xnum xden =>
    have hxPos := decodeBits_finite_den_pos f _ hDx
    rw [hDx] at hGe; refine Or.inr (Or.inl ⟨xn, xnum, xden, rfl, hxPos, ?_⟩)
    cases hDl : decodeBits f (Nat.mod loBits (pow2 f.width)) with
    | nan _ _ _ | inf _ => rw [hDl] at hRep; nomatch hRep
    | zero _ =>
      rw [hDl] at hRep hGe; dsimp only at hGe; rw [intEq_of_intEqB hRep, int_zero_mul_nat]
      cases hZ : Nat.beq xnum 0 with
      | true => rw [Anneal.InitLemmas.nat_eq_of_beq hZ]; cases xn <;> exact Anneal.InitLemmas.int_le_refl _
      | false =>
        rw [hZ] at hGe
        cases xn with | true => nomatch hGe | false => exact Anneal.InitLemmas.int_ofNat_zero_le xnum
    | finite ln lnum lden =>
      rw [hDl] at hRep hGe; dsimp only at hGe
      have hlPos := decodeBits_finite_den_pos f _ hDl
      have hEq := intEq_of_intEqB (Anneal.InitLemmas.bool_and_right hRep)
      let lv := Int.mul (signedNum xn xnum) (Int.ofNat lden)
      let rv := Int.mul (signedNum ln lnum) (Int.ofNat xden)
      have hNotLt : intLtB lv rv = false := by
        cases hLt : intLtB lv rv with
        | false => rfl
        | true =>
          have hGe' : (match some (if intLtB lv rv then FloatOrd.lt else if intEqB lv rv then .eq else .gt) with
              | some .gt => true | some .eq => true | _ => false) = true := hGe
          rw [hLt] at hGe'; nomatch hGe'
      have hCross : rv ≤ lv := int_rv_le_lv_of_not_lt hNotLt
      dsimp only [lv, rv] at hCross
      rw [hEq, int_mul_ofNat_assoc_ml loInt lden xden, Nat.mul_comm lden xden,
          ← int_mul_ofNat_assoc_ml loInt xden lden] at hCross
      exact int_le_cancel_pos_right hlPos hCross

private theorem cmp_le_exactInt_scaled {f : IeeeFormat} {x hiBits : Nat} {hiInt : Int}
    (hRep : representsExactInt f hiBits hiInt = true) (hLe : evalFloatCmp .le f x hiBits = true) :
    (∃ s, decodeBits f (Nat.mod x (pow2 f.width)) = .zero s ∧ Int.ofNat 0 ≤ hiInt) ∨
    (∃ xn xnum xden, decodeBits f (Nat.mod x (pow2 f.width)) = .finite xn xnum xden ∧
      0 < xden ∧ signedNum xn xnum ≤ Int.mul hiInt (Int.ofNat xden)) ∨
    decodeBits f (Nat.mod x (pow2 f.width)) = .inf true := by
  dsimp only [representsExactInt] at hRep
  dsimp only [evalFloatCmp, evalFloatPartialCompare] at hLe
  cases hDx : decodeBits f (Nat.mod x (pow2 f.width)) with
  | nan _ _ _ => rw [hDx] at hLe; nomatch hLe
  | inf xn =>
    cases xn with
    | true => exact Or.inr (Or.inr rfl)
    | false =>
      rw [hDx] at hLe
      cases hDh : decodeBits f (Nat.mod hiBits (pow2 f.width)) with
      | zero _ | finite _ _ _ => rw [hDh] at hLe; nomatch hLe
      | inf _ | nan _ _ _ => rw [hDh] at hRep; nomatch hRep
  | zero xs =>
    rw [hDx] at hLe; refine Or.inl ⟨xs, rfl, ?_⟩
    cases hDh : decodeBits f (Nat.mod hiBits (pow2 f.width)) with
    | nan _ _ _ | inf _ => rw [hDh] at hRep; nomatch hRep
    | zero _ => rw [hDh] at hRep; rw [intEq_of_intEqB hRep]; exact Anneal.InitLemmas.int_le_refl _
    | finite hn hnum hden =>
      rw [hDh] at hRep hLe; dsimp only at hLe
      have hdPos := decodeBits_finite_den_pos f _ hDh
      have hEq := intEq_of_intEqB (Anneal.InitLemmas.bool_and_right hRep)
      have h0LeSgn : Int.ofNat 0 ≤ signedNum hn hnum := by
        cases hZ : Nat.beq hnum 0 with
        | true => rw [Anneal.InitLemmas.nat_eq_of_beq hZ]; cases hn <;> exact Anneal.InitLemmas.int_le_refl _
        | false =>
          rw [hZ] at hLe
          cases hn with | true => nomatch hLe | false => exact Anneal.InitLemmas.int_ofNat_zero_le hnum
      exact int_le_cancel_pos_right hdPos (by rw [← hEq, int_zero_mul_nat]; exact h0LeSgn)
  | finite xn xnum xden =>
    have hxPos := decodeBits_finite_den_pos f _ hDx
    rw [hDx] at hLe; refine Or.inr (Or.inl ⟨xn, xnum, xden, rfl, hxPos, ?_⟩)
    cases hDh : decodeBits f (Nat.mod hiBits (pow2 f.width)) with
    | nan _ _ _ | inf _ => rw [hDh] at hRep; nomatch hRep
    | zero _ =>
      rw [hDh] at hRep hLe; dsimp only at hLe; rw [intEq_of_intEqB hRep, int_zero_mul_nat]
      cases hZ : Nat.beq xnum 0 with
      | true => rw [Anneal.InitLemmas.nat_eq_of_beq hZ]; cases xn <;> exact Anneal.InitLemmas.int_le_refl _
      | false =>
        rw [hZ] at hLe
        cases xn with
        | false => nomatch hLe
        | true => exact (intBalance_le (intBalance_neg (intBalance_ofNat xnum)) (intBalance_ofNat 0)).mpr (Nat.zero_le _)
    | finite hn hnum hden =>
      rw [hDh] at hRep hLe; dsimp only at hLe
      have hhPos := decodeBits_finite_den_pos f _ hDh
      have hEq := intEq_of_intEqB (Anneal.InitLemmas.bool_and_right hRep)
      have hCross := int_lv_le_rv_of_le_ord hLe
      rw [hEq, int_mul_ofNat_assoc_ml hiInt hden xden, Nat.mul_comm hden xden,
          ← int_mul_ofNat_assoc_ml hiInt xden hden] at hCross
      exact int_le_cancel_pos_right hhPos hCross

@[expose] def ieeeNegatedDisjunctiveGuard (f : IeeeFormat) (x lo hi : Nat) : Bool :=
  !(evalFloatCmp .lt f x lo || evalFloatCmp .gt f x hi)
@[expose] def ieeeConjunctiveGuard (f : IeeeFormat) (x lo hi : Nat) : Bool :=
  evalFloatCmp .ge f x lo && evalFloatCmp .le f x hi

/-- Quiet `NaN` (`preferredNaNBits f`) passes `!(x < lo || x > hi)` while
failing `x >= lo && x <= hi`, causing `evalFloatToIntChecked` to return `none`
and `evalFloatToIntSaturating` to emit `0`. -/
theorem ieeeNegatedDisjunctiveGuard_preferredNaN (f : IeeeFormat)
    (lo hi : Nat) (target : FloatIntTarget) (pw : FloatPtrWidth) :
    let qnan := preferredNaNBits f
    isQuietNaNBits f qnan = true ∧ ieeeNegatedDisjunctiveGuard f qnan lo hi = true ∧
    ieeeConjunctiveGuard f qnan lo hi = false ∧
    evalFloatToIntChecked f qnan target pw = none ∧
    (evalFloatToIntSaturating f qnan target pw).bits = 0 := by
  have hMod : Nat.mod (preferredNaNBits f) (pow2 f.width) = preferredNaNBits f :=
    Anneal.InitLemmas.nat_mod_eq_of_lt (preferredNaNBits_lt f)
  refine ⟨isQuietNaNBits_preferredNaNBits f, ?_, ?_, ?_, ?_⟩
  · dsimp only [ieeeNegatedDisjunctiveGuard, evalFloatCmp, evalFloatPartialCompare]; rw [hMod]; cases f <;> rfl
  · dsimp only [ieeeConjunctiveGuard, evalFloatCmp, evalFloatPartialCompare]; rw [hMod]; cases f <;> rfl
  · dsimp only [evalFloatToIntChecked]; rw [hMod]; cases f <;> rfl
  · exact evalFloatToIntSaturating_of_isNaN f target pw (by rw [hMod]; exact isNaNBits_preferredNaNBits f)

private theorem isFiniteBits_of_decode_zero_or_finite (f : IeeeFormat) (b : Nat)
    (h : (∃ s, decodeBits f b = .zero s) ∨ (∃ n a d, decodeBits f b = .finite n a d)) :
    isFiniteBits f b = true := by
  dsimp only [isFiniteBits]; dsimp only [decodeBits] at h
  cases hE : Nat.beq (unpackBits f b).exponent f.allOnesExp with
  | false => rfl
  | true =>
    rw [hE] at h
    cases h with
    | inl hz => let ⟨_, hs⟩ := hz; cases hF : Nat.beq (unpackBits f b).fraction 0 <;> rw [hF] at hs <;> nomatch hs
    | inr hf => let ⟨_, _, _, hfEq⟩ := hf; cases hF : Nat.beq (unpackBits f b).fraction 0 <;> rw [hF] at hfEq <;> nomatch hfEq

private theorem maxValue_nonneg (target : FloatIntTarget) (pw : FloatPtrWidth) :
    Int.ofNat 0 ≤ target.maxValue pw := by
  cases target with | mk w s => cases s <;> cases w <;> cases pw <;> decide
private theorem minValue_nonpos (target : FloatIntTarget) (pw : FloatPtrWidth) :
    target.minValue pw ≤ Int.ofNat 0 := by
  cases target with | mk w s => cases s <;> cases w <;> cases pw <;> decide
private theorem minValue_le_maxValue (target : FloatIntTarget) (pw : FloatPtrWidth) :
    target.minValue pw ≤ target.maxValue pw := by
  cases target with | mk w s => cases s <;> cases w <;> cases pw <;> decide

/-- Universal fractional `FloatToInt` guard theorem: for ANY `x : Nat`, if
`x >= loBits && x <= hiBits` holds against integral bounds
`[loInt, hiInt] ⊆ [MIN, MAX]`, then `x` is finite, `evalFloatToIntChecked`
returns `some (ieeeFloatToIntVal f x target pw)` in `[loInt, hiInt]` (`0` UB),
and `evalFloatToIntSaturating` agrees identically. -/
theorem ieeeConjunctiveGuard_floatToInt_in_range (f : IeeeFormat)
    {x loBits hiBits : Nat} {loInt hiInt : Int}
    (target : FloatIntTarget) (pw : FloatPtrWidth)
    (hLoRep : representsExactInt f loBits loInt = true)
    (hHiRep : representsExactInt f hiBits hiInt = true)
    (hMin : target.minValue pw ≤ loInt) (hMax : hiInt ≤ target.maxValue pw)
    (hGuard : ieeeConjunctiveGuard f x loBits hiBits = true) :
    let v := ieeeFloatToIntVal f x target pw
    isFiniteBits f (Nat.mod x (pow2 f.width)) = true ∧ loInt ≤ v ∧ v ≤ hiInt ∧
    evalFloatToIntChecked f x target pw = some v ∧
    evalFloatToIntSaturating f x target pw =
      ⟨encodeTwosComplement (target.bitWidth pw) v, target.byteWidth pw⟩ := by
  have hGe := cmp_ge_exactInt_scaled hLoRep (Anneal.InitLemmas.bool_and_left hGuard)
  have hLe := cmp_le_exactInt_scaled hHiRep (Anneal.InitLemmas.bool_and_right hGuard)
  cases hGe with
  | inl hZLo =>
    let ⟨s, hs1, hs2⟩ := hZLo
    have h0Hi : Int.ofNat 0 ≤ hiInt := by
      cases hLe with
      | inl hZHi => let ⟨_, hh⟩ := hZHi; exact hh.2
      | inr hRest =>
        cases hRest with
        | inl hFHi => let ⟨_, _, _, hh⟩ := hFHi; rw [hs1] at hh; nomatch hh.1
        | inr hInf => rw [hs1] at hInf; nomatch hInf
    have hV0 : ieeeFloatToIntVal f x target pw = Int.ofNat 0 := by
      dsimp only [ieeeFloatToIntVal, floatToIntValue]; rw [hs1]
    have hChk : evalFloatToIntChecked f x target pw = some (Int.ofNat 0) := by
      dsimp only [evalFloatToIntChecked]; rw [hs1]
    dsimp only; rw [hV0]
    exact ⟨isFiniteBits_of_decode_zero_or_finite f _ (Or.inl ⟨s, hs1⟩), hs2, h0Hi, hChk,
      evalFloatToIntChecked_some_agrees_saturating f x target pw hChk⟩
  | inr hGeRest =>
    cases hGeRest with
    | inr hPosInf =>
      cases hLe with
      | inl hZHi => let ⟨_, hh⟩ := hZHi; rw [hPosInf] at hh; nomatch hh.1
      | inr hRest =>
        cases hRest with
        | inl hFHi => let ⟨_, _, _, hh⟩ := hFHi; rw [hPosInf] at hh; nomatch hh.1
        | inr hNegInf => rw [hPosInf] at hNegInf; nomatch hNegInf
    | inl hFLo =>
      let ⟨xn, xnum, xden, hDx, hxPos, hLoSc⟩ := hFLo
      have hLoTr := le_truncRatio_of_scaled_le xn xnum hxPos loInt hLoSc
      have hHiTr : truncRatio xn xnum xden ≤ hiInt := by
        cases hLe with
        | inl hZHi => let ⟨_, hh⟩ := hZHi; rw [hDx] at hh; nomatch hh.1
        | inr hRest =>
          cases hRest with
          | inr hNegInf => rw [hDx] at hNegInf; nomatch hNegInf
          | inl hFHi =>
            let ⟨_, _, _, hh1, _, hh2⟩ := hFHi
            rw [hDx] at hh1; injection hh1 with e1 e2 e3; subst e1; subst e2; subst e3
            exact truncRatio_le_of_scaled_le xn xnum hxPos hiInt hh2
      let tr := truncRatio xn xnum xden
      have hMinB := (intLeB_iff_le _ _).mpr (Anneal.InitLemmas.int_le_trans hMin hLoTr)
      have hMaxB := (intLeB_iff_le _ _).mpr (Anneal.InitLemmas.int_le_trans hHiTr hMax)
      have hVTr : ieeeFloatToIntVal f x target pw = tr := by
        dsimp only [ieeeFloatToIntVal, floatToIntValue, clampInt, intMax, intMin]
        rw [hDx]; dsimp only
        cases hHiEq : intLeB (target.maxValue pw) tr with
        | false => dsimp only; rw [hMinB]
        | true =>
          dsimp only
          have hEqMax := Anneal.InitLemmas.int_le_antisymm
            (Anneal.InitLemmas.int_le_trans hHiTr hMax) ((intLeB_iff_le _ _).mp hHiEq)
          rw [(intLeB_iff_le _ _).mpr (minValue_le_maxValue target pw)]; exact hEqMax.symm
      have hChk : evalFloatToIntChecked f x target pw = some tr := by
        dsimp only [evalFloatToIntChecked]; rw [hDx]; dsimp only; rw [hMinB, hMaxB]; rfl
      dsimp only; rw [hVTr]
      exact ⟨isFiniteBits_of_decode_zero_or_finite f _ (Or.inr ⟨xn, xnum, xden, hDx⟩),
        hLoTr, hHiTr, hChk, evalFloatToIntChecked_some_agrees_saturating f x target pw hChk⟩

/-- Upper saturation law: whenever `x >= maxBits`, `evalFloatToIntSaturating`
clamps to `MAX`. -/
theorem evalFloatToIntSaturating_of_cmp_ge_max (f : IeeeFormat)
    {x maxBits : Nat} (target : FloatIntTarget) (pw : FloatPtrWidth)
    (hRep : representsExactInt f maxBits (target.maxValue pw) = true)
    (hGe : evalFloatCmp .ge f x maxBits = true) :
    (evalFloatToIntSaturating f x target pw).bits =
      encodeTwosComplement (target.bitWidth pw) (target.maxValue pw) := by
  dsimp only [evalFloatToIntSaturating, floatToIntValue]
  have hLoLeHiB := (intLeB_iff_le _ _).mpr (minValue_le_maxValue target pw)
  cases cmp_ge_exactInt_scaled hRep hGe with
  | inr hRest =>
    cases hRest with
    | inr hInf => rw [hInf]; rfl
    | inl hFin =>
      let ⟨xn, xnum, xden, hDx, hxPos, hSc⟩ := hFin
      rw [hDx]; dsimp only [clampInt, intMax, intMin]
      rw [(intLeB_iff_le _ _).mpr (le_truncRatio_of_scaled_le xn xnum hxPos _ hSc), hLoLeHiB]
  | inl hZ =>
    let ⟨_, hs1, hs2⟩ := hZ
    rw [hs1, Anneal.InitLemmas.int_le_antisymm hs2 (maxValue_nonneg target pw)]

/-- Lower saturation law: whenever `x <= minBits`, `evalFloatToIntSaturating`
clamps to `MIN`. -/
theorem evalFloatToIntSaturating_of_cmp_le_min (f : IeeeFormat)
    {x minBits : Nat} (target : FloatIntTarget) (pw : FloatPtrWidth)
    (hRep : representsExactInt f minBits (target.minValue pw) = true)
    (hLe : evalFloatCmp .le f x minBits = true) :
    (evalFloatToIntSaturating f x target pw).bits =
      encodeTwosComplement (target.bitWidth pw) (target.minValue pw) := by
  dsimp only [evalFloatToIntSaturating, floatToIntValue]
  have hLoHi := minValue_le_maxValue target pw
  cases cmp_le_exactInt_scaled hRep hLe with
  | inr hRest =>
    cases hRest with
    | inr hInf => rw [hInf]; rfl
    | inl hFin =>
      let ⟨xn, xnum, xden, hDx, hxPos, hSc⟩ := hFin
      rw [hDx]
      have hLeMin := truncRatio_le_of_scaled_le xn xnum hxPos (target.minValue pw) hSc
      dsimp only [clampInt, intMax, intMin]
      cases hHiB : intLeB (target.maxValue pw) (truncRatio xn xnum xden) with
      | false =>
        cases hLoB : intLeB (target.minValue pw) (truncRatio xn xnum xden) with
        | false => rfl
        | true => rw [Anneal.InitLemmas.int_le_antisymm hLeMin ((intLeB_iff_le _ _).mp hLoB)]
      | true =>
        have hEq := Anneal.InitLemmas.int_le_antisymm hLoHi
          (Anneal.InitLemmas.int_le_trans ((intLeB_iff_le _ _).mp hHiB) hLeMin)
        rw [← hEq, (intLeB_iff_le _ _).mpr (Anneal.InitLemmas.int_le_refl _)]
  | inl hZ =>
    let ⟨_, hs1, hs2⟩ := hZ
    rw [hs1, Anneal.InitLemmas.int_le_antisymm (minValue_nonpos target pw) hs2]

end Anneal.Float

end
