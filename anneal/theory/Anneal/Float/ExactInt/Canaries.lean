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
public import Anneal.LinearArith
public import Anneal.LeBytes
public import Anneal.Float.ExactInt

public section

/-!
# First-Customer `zerocopy` & Exact-Integer Float Canaries (`ExactInt.Canaries`)

Positive and negative kernel-checked canaries (`0` `._unsafe_rec`, `0`
`sorryAx`, axioms `⊆ [propext]`) exercising `Anneal.Float.ExactInt` and its
first-customer connection to `zerocopy`'s `f32` and `f64` marker-trait
implementations (`zerocopy/src/impls.rs:81-82`: `FromZeros`, `FromBytes`,
`IntoBytes`).
-/

namespace Anneal.Float.ExactInt.Canaries

open Anneal.Float Anneal.LeBytes Anneal.LinearArith

/-- `zerocopy/src/impls.rs:81`: every 4-byte little-endian `f32` slice decodes
to an in-width bit pattern accepted by `miriDecode .binary32` (`FromBytes`). -/
theorem zerocopy_f32_fromLeBytes_miriDecode (bs : List (BitVec 8)) (hLen : bs.length = 4) :
    miriDecode .binary32 (fromLeBytes bs) =
      some (floatKindToMiri .binary32 (decodeBits .binary32 (fromLeBytes bs))) := by
  have hRaw := fromLeBytes_lt bs; rw [hLen] at hRaw
  exact decodeBits_eq_miriDecode .binary32 (by dsimp only [IeeeFormat.width]; rw [pow2_eq_natPow 32]; exact hRaw)

/-- `zerocopy/src/impls.rs:82`: every 8-byte little-endian `f64` slice decodes
to an in-width bit pattern accepted by `miriDecode .binary64` (`FromBytes`). -/
theorem zerocopy_f64_fromLeBytes_miriDecode (bs : List (BitVec 8)) (hLen : bs.length = 8) :
    miriDecode .binary64 (fromLeBytes bs) =
      some (floatKindToMiri .binary64 (decodeBits .binary64 (fromLeBytes bs))) := by
  have hRaw := fromLeBytes_lt bs; rw [hLen] at hRaw
  exact decodeBits_eq_miriDecode .binary64 (by dsimp only [IeeeFormat.width]; rw [pow2_eq_natPow 64]; exact hRaw)

/-- `zerocopy` `FromZeros` & `IntoBytes` round-trip for `f32`/`f64` exact
integers: 4/8 zero bytes decode to `encInt f 0` (`+0.0`), and `toLeBytesAux`
round-trips `encInt f z` across arbitrary `z : Int`. -/
theorem zerocopy_float_fromZeros_and_le_roundtrip (z : Int) :
    fromLeBytes (List.replicate 4 (0 : BitVec 8)) = encInt .binary32 0 ∧
    fromLeBytes (List.replicate 8 (0 : BitVec 8)) = encInt .binary64 0 ∧
    fromLeBytes (toLeBytesAux 4 (encInt .binary32 z)) = encInt .binary32 z ∧
    fromLeBytes (toLeBytesAux 8 (encInt .binary64 z)) = encInt .binary64 z := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [fromLeBytes_toLeBytesAux]; have hLt := encInt_lt_width .binary32 z
    dsimp only [IeeeFormat.width] at hLt; rw [pow2_eq_natPow 32] at hLt; exact Nat.mod_eq_of_lt hLt
  · rw [fromLeBytes_toLeBytesAux]; have hLt := encInt_lt_width .binary64 z
    dsimp only [IeeeFormat.width] at hLt; rw [pow2_eq_natPow 64] at hLt; exact Nat.mod_eq_of_lt hLt

/-- Wire-validation canary on `zerocopy` `f32` bytes `[0x01, 0x00, 0x80, 0x7f]`
(signaling `NaN` `0x7f80_0001`): `!(x < 0 || x > 100)` admits `NaN`, whereas
`x >= 0 && x <= 100` rejects `NaN`. -/
theorem canary_zerocopy_wire_nan_guard_polarity :
    let x := fromLeBytes [BitVec.ofNat 8 0x01, BitVec.ofNat 8 0x00, BitVec.ofNat 8 0x80, BitVec.ofNat 8 0x7f]
    let lo := encInt .binary32 (Int.ofNat 0); let hi := encInt .binary32 (Int.ofNat 100)
    isSignalingNaNBits .binary32 x = true ∧
    (!(evalFloatCmp .lt .binary32 x lo || evalFloatCmp .gt .binary32 x hi)) = true ∧
    (evalFloatCmp .ge .binary32 x lo && evalFloatCmp .le .binary32 x hi) = false :=
  ⟨rfl, rfl, rfl⟩

/-- `IntCutGoal` proving `0 ≤ a ≤ 100 ∧ 0 ≤ b ≤ 50 → a + b ≤ 150`. -/
@[expose] def sumBoundGoal : IntCutGoal :=
  let a := IntLinExpr.var 0; let b := IntLinExpr.var 1
  { hyps := [⟨.cst SInt.zero, a⟩, ⟨a, .cst ⟨false, 100⟩⟩, ⟨.cst SInt.zero, b⟩, ⟨b, .cst ⟨false, 50⟩⟩]
    concl := ⟨.add a b, .cst ⟨false, 150⟩⟩ }

/-- Farkas combination certificate discharging `sumBoundGoal`. -/
@[expose] def sumBoundCert : List CutStep := [.hyp 1, .hyp 3, .comb 0 1 1 1, .hyp 4, .comb 2 1 3 1]

/-- End-to-end symbolic canary bridging `evalFloatCmp` + `evalFloatArithBase` on
`binary64` exact integers into `Anneal.LinearArith`: conjunctive float guards
`0.0 <= a <= 100.0` and `0.0 <= b <= 50.0` imply `(a + b) <= 150.0`. -/
theorem canary_exactInt_linearArith_bridge {a b : Int}
    (ha : inExactIntRange .binary64 a = true) (hb : inExactIntRange .binary64 b = true)
    (hSumExact : inExactIntRange .binary64 (Int.add a b) = true)
    (haGuard : (evalFloatCmp .ge .binary64 (encInt .binary64 a) (encInt .binary64 (Int.ofNat 0)) &&
      evalFloatCmp .le .binary64 (encInt .binary64 a) (encInt .binary64 (Int.ofNat 100))) = true)
    (hbGuard : (evalFloatCmp .ge .binary64 (encInt .binary64 b) (encInt .binary64 (Int.ofNat 0)) &&
      evalFloatCmp .le .binary64 (encInt .binary64 b) (encInt .binary64 (Int.ofNat 50))) = true) :
    evalFloatCmp .le .binary64 (evalFloatArithBase .add .binary64 (encInt .binary64 a) (encInt .binary64 b))
      (encInt .binary64 (Int.ofNat 150)) = true := by
  rw [evalFloatCmp_encInt .ge .binary64 ha (rfl : inExactIntRange .binary64 (Int.ofNat 0) = true),
    evalFloatCmp_encInt .le .binary64 ha (rfl : inExactIntRange .binary64 (Int.ofNat 100) = true)] at haGuard
  rw [evalFloatCmp_encInt .ge .binary64 hb (rfl : inExactIntRange .binary64 (Int.ofNat 0) = true),
    evalFloatCmp_encInt .le .binary64 hb (rfl : inExactIntRange .binary64 (Int.ofNat 50) = true)] at hbGuard
  rw [evalFloatArithBase_add_encInt .binary64 ha hb,
    evalFloatCmp_encInt .le .binary64 hSumExact (rfl : inExactIntRange .binary64 (Int.ofNat 150) = true)]
  exact (intLeB_iff_le _ _).mpr (checkIntCutGoal_sound sumBoundGoal sumBoundCert rfl [a, b]
    ((intLeB_iff_le _ _).mp (Anneal.InitLemmas.bool_and_left haGuard))
    ((intLeB_iff_le _ _).mp (Anneal.InitLemmas.bool_and_right haGuard))
    ((intLeB_iff_le _ _).mp (Anneal.InitLemmas.bool_and_left hbGuard))
    ((intLeB_iff_le _ _).mp (Anneal.InitLemmas.bool_and_right hbGuard)))

/-- Concrete boundary canaries at `±maxExactInt`, negative × zero signed `-0.0`
preservation, saturating `i32` cast recovery, and `2^24` / `2^53` cliffs. -/
theorem canary_exactInt_boundaries_signed_zero_and_cliffs :
    inExactIntRange .binary32 (Int.ofNat 16777215) = true ∧
    inExactIntRange .binary32 (Int.ofNat 16777216) = false ∧
    inExactIntRange .binary64 (Int.ofNat 9007199254740991) = true ∧
    inExactIntRange .binary64 (Int.ofNat 9007199254740992) = false ∧
    encInt .binary32 (Int.ofNat 16777215) ≠ encInt .binary32 (Int.ofNat 16777216) ∧
    encInt .binary32 (Int.ofNat 16777216) = encInt .binary32 (Int.ofNat 16777217) ∧
    encInt .binary64 (Int.ofNat 9007199254740991) ≠ encInt .binary64 (Int.ofNat 9007199254740992) ∧
    encInt .binary64 (Int.ofNat 9007199254740992) = encInt .binary64 (Int.ofNat 9007199254740993) ∧
    evalFloatArithBase .mul .binary32 (encInt .binary32 (Int.negSucc 0)) (encInt .binary32 0) =
      zeroBits .binary32 true ∧
    evalFloatCmp .eq .binary32
      (evalFloatArithBase .mul .binary32 (encInt .binary32 (Int.negSucc 0)) (encInt .binary32 0))
      (encInt .binary32 0) = true ∧
    (evalFloatToIntSaturating .binary64 (encInt .binary64 (Int.neg 123456)) ⟨.i32, true⟩ .bits64).bits =
      encodeTwosComplement 32 (Int.neg 123456) := by
  refine ⟨rfl, rfl, rfl, rfl, by decide, encInt_binary32_cliff, by decide,
    encInt_binary64_cliff, rfl, rfl, rfl⟩

end Anneal.Float.ExactInt.Canaries

end
