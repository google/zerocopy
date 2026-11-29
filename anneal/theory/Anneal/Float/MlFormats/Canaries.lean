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
public import Init.Data.Int.Basic
public import Init.Data.BitVec.BasicAux
public import Init.Data.List.Basic
public import Anneal.InitLemmas
public import Anneal.LeBytes
public import Anneal.Float.ExactInt
public import Anneal.Float.MlFormats

public section

/-!
# ML Float Formats, Polarized `NaN`, SWAR, & `zerocopy` Canaries

Positive and negative kernel-checked canaries (`0` `._unsafe_rec`, `0`
`sorryAx`, axioms `⊆ [propext]`) exercising `Anneal.Float.MlFormats` and its
first-customer connection to `zerocopy`'s `f32` and `f64` byte-conversion
traits (`zerocopy/src/impls.rs:81-82`).
-/

namespace Anneal.Float.MlFormats.Canaries

open Anneal.Float Anneal.LeBytes

/-- Canary 1a (`IsNonNegative(qNaN)` polarized comparison counterexample):
`mlAbs` and `x * x` preserve quiet `NaN`, so `mlIsNonNegative` is `false`
across `f32`, `bf16`, `f16`, `fp8E4M3Fn`, `fp8E5M2`, and `e8m0Fnu`, whereas
negated `< 0` (`!mlCmp .lt f qNaN 0`) falsely evaluates to `true`. -/
theorem canary_isNonNegative_qnan_counterexample :
    mlIsNaN .f32 (mlAbs .f32 0x7FC00000) = true ∧
    mlIsNonNegative .f32 (mlAbs .f32 0x7FC00000) = false ∧
    mlIsNonNegative .f32 (mlMulRne .f32 0x7FC00000 0x7FC00000) = false ∧
    (!mlCmp .lt .f32 (mlAbs .f32 0x7FC00000) 0) = true ∧
    mlIsNonNegative .bf16 (mlAbs .bf16 0x7FC0) = false ∧
    mlIsNonNegative .f16 (mlAbs .f16 0x7E00) = false ∧
    mlIsNonNegative .fp8E4M3Fn (mlAbs .fp8E4M3Fn 0xFF) = false ∧
    mlIsNonNegative .fp8E5M2 (mlAbs .fp8E5M2 0xFE) = false ∧
    mlIsNonNegative .e8m0Fnu (mlAbs .e8m0Fnu 0xFF) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Canary 1b (Guarded `IsNonNegative(abs(x))` fix theorem): for every
`f : MlFormat` and `x : Nat`, any input passing a finite conjunctive range
guard `mlConjunctiveGuard f x lo hi` is non-`NaN` and therefore satisfies
`mlIsNonNegative f (mlAbs f x) = true`. -/
theorem canary_isNonNegative_mlAbs_guarded_fix (f : MlFormat) {x lo hi : Nat}
    (hLo : mlIsFinite f lo = true) (hHi : mlIsFinite f hi = true)
    (hGuard : mlConjunctiveGuard f x lo hi = true) :
    mlIsFinite f x = true ∧ mlIsNonNegative f (mlAbs f x) = true := by
  have hFin := mlConjunctiveGuard_implies_finite_and_in_range f hLo hHi hGuard
  rw [mlIsNonNegative_mlAbs_eq_not_isNaN, hFin.2.1]; exact ⟨hFin.1, rfl⟩

/-- Canary 2a (`f32 -> fp8_e4m3fn -> f16` narrowing overflow, saturation, &
precision quantization):
- Non-saturating (`mlCastRne`): `1000.0_f32` (`0x447A0000`) overflows
  `fp8E4M3Fn`'s `448.0` limit to `0x7F` (`NaN`), yielding `0x7E00` (`f16` `NaN`)
  whereas direct `f32 -> f16` yields `0x63D0` (`1000.0_f16`, finite).
- Saturating (`mlCastSatRne`): `±1000.0_f32` clamp to `0x7E`/`0xFE` (`±448.0`)
  and widen to `0x5F00`/`0xDF00` (`±448.0_f16`), while `qNaN` stays `NaN`.
- Precision quantization: `1.0625_f32` (`0x3F880000`) rounds ties-to-even in
  `fp8E4M3Fn` to `1.0` (`0x38` -> `0x3C00` in `f16`) vs `0x3C40` (`1.0625_f16`)
  under direct `f32 -> f16`. -/
theorem canary_f32_fp8_e4m3fn_f16_narrowing_and_saturation :
    mlCastRne .f32 .fp8E4M3Fn 0x447A0000 = 0x7F ∧
    mlCastRne .fp8E4M3Fn .f16 (mlCastRne .f32 .fp8E4M3Fn 0x447A0000) = 0x7E00 ∧
    mlIsNaN .f16 0x7E00 = true ∧ mlCastRne .f32 .f16 0x447A0000 = 0x63D0 ∧
    mlIsFinite .f16 0x63D0 = true ∧ mlCastSatRne .f32 .fp8E4M3Fn 0x447A0000 = 0x7E ∧
    mlCastRne .fp8E4M3Fn .f16 (mlCastSatRne .f32 .fp8E4M3Fn 0x447A0000) = 0x5F00 ∧
    mlCastSatRne .f32 .fp8E4M3Fn 0xC47A0000 = 0xFE ∧
    mlCastRne .fp8E4M3Fn .f16 (mlCastSatRne .f32 .fp8E4M3Fn 0xC47A0000) = 0xDF00 ∧
    mlCastSatRne .f32 .fp8E4M3Fn 0x7FC00000 = 0x7F ∧
    mlCastRne .fp8E4M3Fn .f16 (mlCastRne .f32 .fp8E4M3Fn 0x3F880000) = 0x3C00 ∧
    mlCastRne .f32 .f16 0x3F880000 = 0x3C40 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Canary 2b (`bf16` non-associativity & lossless 8-bit -> `f16`/`f32`
round-trip): `(1.0 + 2^-8) + 2^-8 = 1.0` (`0x3F80`) vs
`1.0 + (2^-8 + 2^-8) = 1.0078125` (`0x3F81`) in `bf16`, while widening
`fp8E4M3Fn -> f16 -> fp8E4M3Fn` and `e8m0Fnu -> f32 -> e8m0Fnu` round-trip
every non-`NaN` 8-bit pattern. -/
theorem canary_bf16_nonassoc_and_fp8_e8m0_lossless_widen :
    mlAddRne .bf16 (mlAddRne .bf16 0x3F80 0x3B80) 0x3B80 = 0x3F80 ∧
    mlAddRne .bf16 0x3F80 (mlAddRne .bf16 0x3B80 0x3B80) = 0x3F81 ∧
    checkAllBytes256 (fun b =>
      mlIsNaN .fp8E4M3Fn b || Nat.beq (mlCastRne .f16 .fp8E4M3Fn (mlCastRne .fp8E4M3Fn .f16 b)) b) = true ∧
    checkAllBytes256 (fun b => Nat.beq (mlCastRne .f32 .e8m0Fnu (mlCastRne .e8m0Fnu .f32 b)) b) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Canary 2c (OCP MX `e8m0Fnu` zero & negative domain exclusion vs positive
scale clamping):
- Zero-free scale domain: no `e8m0Fnu` byte decodes to `.zero` (`0x00` decodes
  to `+2^-127`, widening to `0x00400000_f32` rather than `0x00000000_f32`).
- Negative/zero exclusion: `±0.0` (`0x00000000_f32`, `0x80000000_f32`,
  `0x0000_bf16`, `0x8000_bf16`, `0x80_fp8E4M3Fn`), `-2^-149_f32`
  (`0x80000001`), `-1.0_f32` (`0xBF800000`), `-Inf_f32` (`0xFF800000`), and
  zero/negative ratios in `mlRoundRatioRneCore` uniformly map to `0xFF` (`NaN`)
  under both `mlCastRne` and `mlCastSatRne`.
- Positive scales: `+2^-149_f32` (`0x00000001`) and `+2^-127_f32` (`0x00400000`)
  map to `0x00` (`+2^-127`), `1.5 * 2^-127_f32` (`0x00600000`) rounds RNE to
  `0x01` (`+2^-126`), `+Inf_f32` (`0x7F800000`) maps to `0xFF` non-saturating vs
  `0xFE` (`+2^127`) under `mlCastSatRne`, and every `n, d > 0` rounds in
  `mlRoundRatioSatRne` to a finite byte `≤ 0xFE`. -/
theorem canary_e8m0_zero_and_negative_domain_exclusion
    (src : MlFormat) (bits n d : Nat) (hn : 0 < n) (hd : 0 < d)
    (hNonPos : mlIsZero src bits = true ∨ mlIsNonNegative src bits = false) :
    checkAllBytes256 (fun b => !mlIsZero .e8m0Fnu b) = true ∧
    mlDecode .e8m0Fnu 0x00 = .finite false 1 (pow2 127) ∧
    mlCastRne .e8m0Fnu .f32 0x00 = 0x00400000 ∧
    mlCastRne .f32 .e8m0Fnu 0x00000000 = 0xFF ∧
    mlCastSatRne .f32 .e8m0Fnu 0x00000000 = 0xFF ∧
    mlCastRne .f32 .e8m0Fnu 0x80000000 = 0xFF ∧
    mlCastSatRne .f32 .e8m0Fnu 0x80000000 = 0xFF ∧
    mlRoundRatioRne .e8m0Fnu false 0 1 = 0xFF ∧
    mlRoundRatioSatRne .e8m0Fnu true 0 1 = 0xFF ∧
    mlCastRne .f32 .e8m0Fnu 0x80000001 = 0xFF ∧
    mlCastSatRne .f32 .e8m0Fnu 0x80000001 = 0xFF ∧
    mlCastRne .f32 .e8m0Fnu 0xBF800000 = 0xFF ∧
    mlCastSatRne .f32 .e8m0Fnu 0xFF800000 = 0xFF ∧
    mlCastRne .bf16 .e8m0Fnu 0x0000 = 0xFF ∧
    mlCastSatRne .bf16 .e8m0Fnu 0x8000 = 0xFF ∧
    mlCastSatRne .fp8E4M3Fn .e8m0Fnu 0x80 = 0xFF ∧
    mlCastRne .f32 .e8m0Fnu 0x00000001 = 0x00 ∧
    mlCastSatRne .f32 .e8m0Fnu 0x00000001 = 0x00 ∧
    mlCastRne .f32 .e8m0Fnu 0x00400000 = 0x00 ∧
    mlCastRne .f32 .e8m0Fnu 0x00600000 = 0x01 ∧
    mlCastRne .f32 .e8m0Fnu 0x7F800000 = 0xFF ∧
    mlCastSatRne .f32 .e8m0Fnu 0x7F800000 = 0xFE ∧
    mlCastRne src .e8m0Fnu bits = 0xFF ∧
    mlCastSatRne src .e8m0Fnu bits = 0xFF ∧
    mlRoundRatioSatRne .e8m0Fnu false n d ≤ 0xFE ∧
    mlIsFinite .e8m0Fnu (mlRoundRatioSatRne .e8m0Fnu false n d) = true := by
  have hNP := e8m0Fnu_nonpositive_or_nan_cast_eq_nan src bits hNonPos
  have hDom := (e8m0Fnu_roundRatio_domain true false n d hd).2 hn
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hNP.1, hNP.2, hDom.1, hDom.2⟩

/-- Canary 3 (`e8m0 = 0xFF` / `0x7F00` SWAR exponent wraparound counterexample
& universal clamped fix): unguarded `swarPow2Scale16` wraps on `+0.0`
(`0x0000`), max subnormal (`0x007F`), and `+Inf` (`0x7F80 -> invScale = 0xFF80`,
`e8m0 = 0xFF = NaN`), whereas `swarPow2Scale16Clamped` guarantees normal
finite `bf16` reciprocals and non-`NaN` `e8m0 ∈ [1, 253]` for ALL `m : Nat`. -/
theorem canary_e8m0_swar_wraparound_and_guarded_fix (m : Nat) :
    swarPow2Scale16 0x0000 = (0x0000, 0x7F00, 0x00) ∧
    swarPow2Scale16 0x007F = (0x0000, 0x7F00, 0x00) ∧
    swarPow2Scale16 0x7F80 = (0x7F80, 0xFF80, 0xFF) ∧
    mlIsNaN .e8m0Fnu 0xFF = true ∧ mlIsFinite .bf16 0xFF80 = false ∧
    let safe := swarPow2Scale16Clamped m
    1 ≤ safe.2.2 ∧ safe.2.2 ≤ 253 ∧ mlIsNaN .e8m0Fnu safe.2.2 = false ∧
    mlMulRne .bf16 safe.1 safe.2.1 = 0x3F80 := by
  have hU := swarPow2Scale16Clamped_universal m
  exact ⟨rfl, rfl, rfl, rfl, rfl, hU.1, hU.2.1, hU.2.2.2.1, hU.2.2.2.2.2.2.2⟩

/-- Canary 4 (`zerocopy/src/impls.rs:81-82` `f32`/`f64` `FromZeros`,
`FromBytes`, & `IntoBytes` bit-pattern round-trip): every 4-byte `f32` and
8-byte `f64` little-endian slice decodes in lockstep with `miriDecode` and
round-trips byte-for-byte (preserving `NaN` payloads and `-0.0`). -/
theorem canary_zerocopy_f32_f64_fromBytes_intoBytes_roundtrip
    (bs32 bs64 : List (BitVec 8)) (h32 : bs32.length = 4) (h64 : bs64.length = 8)
    (x32 : F32Bits) (x64 : F64Bits) :
    mlDecode .f32 (fromLeBytes bs32) = floatKindToMlDecoded (decodeBits .binary32 (fromLeBytes bs32)) ∧
    miriDecode .binary32 (fromLeBytes bs32) =
      some (floatKindToMiri .binary32 (decodeBits .binary32 (fromLeBytes bs32))) ∧
    miriDecode .binary64 (fromLeBytes bs64) =
      some (floatKindToMiri .binary64 (decodeBits .binary64 (fromLeBytes bs64))) ∧
    toLeBytesAux 4 (fromLeBytes bs32) = bs32 ∧ toLeBytesAux 8 (fromLeBytes bs64) = bs64 ∧
    fromLeBytes (toLeBytes 4 x32) = x32.toNat ∧ fromLeBytes (toLeBytes 8 x64) = x64.toNat ∧
    fromLeBytes (List.replicate 4 (0 : BitVec 8)) = zeroBits .binary32 false ∧
    fromLeBytes (List.replicate 8 (0 : BitVec 8)) = zeroBits .binary64 false := by
  have hLt32 : fromLeBytes bs32 < pow2 (IeeeFormat.width .binary32) := by
    have hR := fromLeBytes_lt bs32; rw [h32] at hR
    dsimp only [IeeeFormat.width]; rw [pow2_eq_natPow 32]; exact hR
  have hLt64 : fromLeBytes bs64 < pow2 (IeeeFormat.width .binary64) := by
    have hR := fromLeBytes_lt bs64; rw [h64] at hR
    dsimp only [IeeeFormat.width]; rw [pow2_eq_natPow 64]; exact hR
  have hLt32Raw : fromLeBytes bs32 < pow2 32 := hLt32
  have hEq32 := mlDecode_f32_eq_softFloat (fromLeBytes bs32)
  rw [Anneal.InitLemmas.nat_mod_eq_of_lt hLt32Raw] at hEq32
  exact ⟨hEq32, decodeBits_eq_miriDecode .binary32 hLt32,
    decodeBits_eq_miriDecode .binary64 hLt64,
    (congrArg (fun k => toLeBytesAux k (fromLeBytes bs32)) h32.symm).trans (toLeBytesAux_fromLeBytes bs32),
    (congrArg (fun k => toLeBytesAux k (fromLeBytes bs64)) h64.symm).trans (toLeBytesAux_fromLeBytes bs64),
    fromLeBytes_toLeBytes 4 x32, fromLeBytes_toLeBytes 8 x64, rfl, rfl⟩

/-- Canary 5 (Polarized wire `NaN` guard & saturating `FloatToInt` on `zerocopy`
`FromBytes` `f32` slices): wire `qNaN` `[0x00, 0x00, 0xC0, 0x7F]` slips past
`!(x < 0.0 || x > 255.0)` and triggers `evalFloatToIntChecked = none` (UB) while
saturating `as u8` maps it to `0`; conversely, ANY 4-byte `zerocopy` `FromBytes`
`f32` slice `bs` passing conjunctive `x >= 0.0 && x <= 255.0` is proven finite
and UB-free under `evalFloatToIntChecked` into `u8` (including fractional floats
such as `42.75_f32` = `0x422B0000 -> 42` and saturating `300.0_f32 -> 255`). -/
theorem canary_zerocopy_wire_f32_polarized_guard_and_floatToInt (bs : List (BitVec 8))
    (hGuard : ieeeConjunctiveGuard .binary32 (fromLeBytes bs)
      (encInt .binary32 (Int.ofNat 0)) (encInt .binary32 (Int.ofNat 255)) = true) :
    let qnanBytes := [BitVec.ofNat 8 0x00, BitVec.ofNat 8 0x00, BitVec.ofNat 8 0xC0, BitVec.ofNat 8 0x7F]
    let v := ieeeFloatToIntVal .binary32 (fromLeBytes bs) ⟨.i8, false⟩ .bits64
    ieeeNegatedDisjunctiveGuard .binary32 (fromLeBytes qnanBytes) 0x00000000 0x437F0000 = true ∧
    evalFloatToIntChecked .binary32 (fromLeBytes qnanBytes) ⟨.i8, false⟩ .bits64 = none ∧
    (evalFloatToIntSaturating .binary32 (fromLeBytes qnanBytes) ⟨.i8, false⟩ .bits64).bits = 0 ∧
    evalFloatToIntChecked .binary32 0x422B0000 ⟨.i8, false⟩ .bits64 = some (Int.ofNat 42) ∧
    (evalFloatToIntSaturating .binary32 0x43960000 ⟨.i8, false⟩ .bits64).bits = 255 ∧
    isFiniteBits .binary32 (Nat.mod (fromLeBytes bs) (pow2 32)) = true ∧
    Int.ofNat 0 ≤ v ∧ v ≤ Int.ofNat 255 ∧
    evalFloatToIntChecked .binary32 (fromLeBytes bs) ⟨.i8, false⟩ .bits64 = some v ∧
    evalFloatToIntSaturating .binary32 (fromLeBytes bs) ⟨.i8, false⟩ .bits64 =
      ⟨encodeTwosComplement 8 v, 1⟩ := by
  have hSafe := ieeeConjunctiveGuard_floatToInt_in_range .binary32 ⟨.i8, false⟩ .bits64
    (representsExactInt_encInt (rfl : inExactIntRange .binary32 (Int.ofNat 0) = true))
    (representsExactInt_encInt (rfl : inExactIntRange .binary32 (Int.ofNat 255) = true))
    (by decide) (by decide) hGuard
  exact ⟨rfl, rfl, rfl, rfl, rfl, hSafe.1, hSafe.2.1, hSafe.2.2.1, hSafe.2.2.2.1, hSafe.2.2.2.2⟩

end Anneal.Float.MlFormats.Canaries

end
