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
      (Spec.nonzeroMarkerIdentities.take 10) = true := rfl

private theorem all_chunk_1 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 10).take 10)
      ((Spec.nonzeroMarkerIdentities.drop 10).take 10) = true := rfl

private theorem all_chunk_2 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 20).take 10)
      ((Spec.nonzeroMarkerIdentities.drop 20).take 10) = true := rfl

private theorem all_chunk_3 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 30).take 10)
      ((Spec.nonzeroMarkerIdentities.drop 30).take 10) = true := rfl

private theorem all_chunk_4 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 40).take 10)
      ((Spec.nonzeroMarkerIdentities.drop 40).take 10) = true := rfl

private theorem all_chunk_5 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 50).take 10)
      ((Spec.nonzeroMarkerIdentities.drop 50).take 10) = true := rfl

private theorem all_chunk_6 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 60).take 10)
      ((Spec.nonzeroMarkerIdentities.drop 60).take 10) = true := rfl

private theorem all_chunk_7 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 70).take 10)
      ((Spec.nonzeroMarkerIdentities.drop 70).take 10) = true := rfl

private theorem all_chunk_8 :
    allCanonicalUnitMarkers (Captured.program.bodies.drop 80)
      (Spec.nonzeroMarkerIdentities.drop 80) = true := rfl

private theorem all_canonical_markers :
    allCanonicalUnitMarkers Captured.program.bodies Spec.nonzeroMarkerIdentities = true :=
  all_canonical_split 10 all_chunk_0 <|
  all_canonical_split_drop 10 10 all_chunk_1 <|
  all_canonical_split_drop 20 10 all_chunk_2 <|
  all_canonical_split_drop 30 10 all_chunk_3 <|
  all_canonical_split_drop 40 10 all_chunk_4 <|
  all_canonical_split_drop 50 10 all_chunk_5 <|
  all_canonical_split_drop 60 10 all_chunk_6 <|
  all_canonical_split_drop 70 10 all_chunk_7 all_chunk_8

private theorem bodies_unique_identities :
    bodiesHaveUniqueIdentities Captured.program.bodies = true := rfl

/-! ## Part 2: Model-Side `Trusted.MirSemantics.Bytes` Niche Proofs -/

private theorem reverseAux_replicate {α : Type} :
    ∀ (m k : Nat) (a : α),
      List.reverseAux (List.replicate m a) (List.replicate k a) =
        List.replicate (m + k) a
  | 0, k, a => by
    dsimp only [List.replicate, List.reverseAux]
    rw [Nat.zero_add]
  | m + 1, k, a => by
    dsimp only [List.replicate, List.reverseAux]
    have hStep : a :: List.replicate k a = List.replicate (k + 1) a := rfl
    rw [hStep, reverseAux_replicate m (k + 1) a]
    have hAdd : m + (k + 1) = (m + 1) + k := by
      rw [Nat.add_succ, Nat.succ_add]
    rw [hAdd]

private theorem reverse_replicate {α : Type} (n : Nat) (a : α) :
    (List.replicate n a).reverse = List.replicate n a := by
  unfold List.reverse
  change List.reverseAux (List.replicate n a) (List.replicate 0 a) =
    List.replicate n a
  rw [reverseAux_replicate n 0 a, Nat.add_zero]

private theorem list_length_replicate {α : Type} :
    ∀ (n : Nat) (a : α), (List.replicate n a).length = n
  | 0, _ => rfl
  | n + 1, a => congrArg Nat.succ (list_length_replicate n a)

private theorem map_init_replicate_zero :
    ∀ (n : Nat),
      (List.replicate n (0 : UInt8)).map (fun b => AllocByte.init b none) =
        Spec.zeroAllocBytes n
  | 0 => rfl
  | n + 1 => congrArg (List.cons (AllocByte.init 0 none))
      (map_init_replicate_zero n)

private theorem not_mem_uninit_of_initBytes? :
    ∀ {bs : List AllocByte} {raw : List UInt8},
      initBytes? bs = some raw → AllocByte.uninit ∉ bs
  | [], _, _, hMem => by cases hMem
  | .uninit :: _, _, h, _ => by cases h
  | .init _ _ :: rest, _, h, hMem => by
    unfold initBytes? at h
    cases hRest : initBytes? rest with
    | none => rw [hRest] at h; cases h
    | some rs =>
      cases hMem with
      | tail _ hTail => exact not_mem_uninit_of_initBytes? hRest hTail

private theorem natOfLeBytes_replicate_zero :
    ∀ (n : Nat), natOfLeBytes (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by
    unfold List.replicate natOfLeBytes
    rw [natOfLeBytes_replicate_zero n]
    rfl

private theorem eq_replicate_zero_of_natOfLeBytes_zero :
    ∀ (raw : List UInt8),
      natOfLeBytes raw = 0 → raw = List.replicate raw.length 0
  | [], _ => rfl
  | b :: rest, h => by
    unfold natOfLeBytes at h
    have hb0 : b.toNat = 0 := by
      cases hbn : b.toNat with
      | zero => rfl
      | succ k =>
        rw [hbn] at h
        have hPos : 0 < (k + 1) + 256 * natOfLeBytes rest := by
          rw [Nat.add_comm (k + 1), ← Nat.add_assoc]
          exact Nat.zero_lt_succ _
        rw [h] at hPos
        cases hPos
    have hRest0 : natOfLeBytes rest = 0 := by
      rw [hb0, Nat.zero_add] at h
      cases hr : natOfLeBytes rest with
      | zero => rfl
      | succ m =>
        rw [hr] at h
        have hPos : 0 < 256 * (m + 1) := by
          change 0 < 256 * m + 256
          exact Nat.zero_lt_succ _
        rw [h] at hPos
        cases hPos
    have hbEq : b = 0 := by
      cases b with
      | ofBitVec bv =>
        cases bv with
        | ofFin f =>
          exact congrArg UInt8.ofBitVec
            (congrArg BitVec.ofFin (Fin.eq_of_val_eq hb0))
    rw [hbEq]
    exact congrArg (List.cons 0)
      (eq_replicate_zero_of_natOfLeBytes_zero rest hRest0)

private theorem decodeUInt_replicate_zero (endian : TargetEndian) (n : Nat) :
    decodeUInt endian (List.replicate n 0) = 0 := by
  cases endian with
  | little => exact natOfLeBytes_replicate_zero n
  | big =>
    unfold decodeUInt
    rw [reverse_replicate n 0]
    exact natOfLeBytes_replicate_zero n

private theorem eq_replicate_zero_of_decodeUInt_zero (endian : TargetEndian)
    {raw : List UInt8} (h : decodeUInt endian raw = 0) :
    raw = List.replicate raw.length 0 := by
  cases endian with
  | little => exact eq_replicate_zero_of_natOfLeBytes_zero raw h
  | big =>
    unfold decodeUInt at h
    have hRev := eq_replicate_zero_of_natOfLeBytes_zero raw.reverse h
    rw [list_length_reverse] at hRev
    have hRR := congrArg List.reverse hRev
    rw [list_reverse_reverse, reverse_replicate raw.length 0] at hRR
    exact hRR

/-! ### Unsigned & Two's-Complement Zero Equivalence for `decodeScalar` -/

private theorem int_sub_ofNat_succ (a pm : Nat) :
    Int.ofNat a - Int.ofNat (pm + 1) = Int.subNatNat a (pm + 1) := rfl

private theorem nat_mod_eq_hmod (a b : Nat) : Nat.mod a b = a % b := rfl

private theorem toNat_zero_of_bvToInt_zero {v : Nat} (hvPos : 0 < Nat.pow 2 v)
    {z : BitVec v} (h : bvToInt z = 0) : z.toNat = 0 := by
  unfold bvToInt at h
  cases Nat.lt_or_ge (2 * z.toNat) (Nat.pow 2 v) with
  | inl hCmp =>
    rw [ite_prop_true hCmp] at h
    injection h
  | inr hCmp =>
    rw [ite_prop_false (Nat.not_lt_of_ge hCmp)] at h
    cases hPv : Nat.pow 2 v with
    | zero => rw [hPv] at hvPos; cases hvPos
    | succ pv =>
      rw [hPv, int_sub_ofNat_succ] at h
      unfold Int.subNatNat at h
      have hLt : z.toNat < pv + 1 := by rw [← hPv]; exact z.isLt
      cases hD : (pv + 1) - z.toNat with
      | zero =>
        exact False.elim (Nat.not_le_of_gt hLt (Nat.le_of_sub_eq_zero hD))
      | succ _ => rw [hD] at h; cases h

private theorem low_toNat_zero_of_bvSignExtend_zero {m v : Nat}
    (hmLe : Nat.pow 2 m ≤ Nat.pow 2 v) (hmPos : 1 < Nat.pow 2 m)
    {low : BitVec m} (h : bvToInt (bvSignExtend v low) = 0) :
    low.toNat = 0 := by
  have hvPos : 0 < Nat.pow 2 v :=
    Nat.lt_of_lt_of_le (Nat.lt_trans Nat.zero_lt_one hmPos) hmLe
  have hz0 : (bvSignExtend v low).toNat = 0 :=
    toNat_zero_of_bvToInt_zero hvPos h
  unfold bvSignExtend bvOfInt bvToInt at hz0
  cases Nat.lt_or_ge (2 * low.toNat) (Nat.pow 2 m) with
  | inl hCmp =>
    rw [ite_prop_true hCmp] at hz0
    dsimp only [intEmod, Int.natAbs, Int.toNat] at hz0
    have hLtV : low.toNat < Nat.pow 2 v := Nat.lt_of_lt_of_le low.isLt hmLe
    rw [nat_mod_eq_hmod, Nat.mod_eq_of_lt hLtV] at hz0
    have hBv : (BitVec.ofNat v low.toNat).toNat = low.toNat :=
      Nat.mod_eq_of_lt hLtV
    rw [hBv] at hz0
    exact hz0
  | inr hCmp =>
    rw [ite_prop_false (Nat.not_lt_of_ge hCmp)] at hz0
    cases hPm : Nat.pow 2 m with
    | zero => rw [hPm] at hmPos; cases hmPos
    | succ pm =>
      rw [hPm, int_sub_ofNat_succ] at hz0
      unfold Int.subNatNat at hz0
      have hLowLt : low.toNat < pm + 1 := by rw [← hPm]; exact low.isLt
      cases hDm : (pm + 1) - low.toNat with
      | zero =>
        exact False.elim (Nat.not_le_of_gt hLowLt (Nat.le_of_sub_eq_zero hDm))
      | succ k =>
        rw [hDm] at hz0
        dsimp only [intEmod, Int.natAbs] at hz0
        have hLowPos : 0 < low.toNat := by
          cases hL0 : low.toNat with
          | zero =>
            rw [hL0, Nat.mul_zero] at hCmp
            exact False.elim
              (Nat.not_le_of_gt (Nat.lt_trans Nat.zero_lt_one hmPos) hCmp)
          | succ _ => exact Nat.zero_lt_succ _
        have hSuccKLtM : k + 1 < Nat.pow 2 m := by
          have hEq : k + 1 = Nat.pow 2 m - low.toNat := by rw [hPm, hDm]
          rw [hEq]
          exact Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one hmPos) hLowPos
        have hSuccKLtV : k + 1 < Nat.pow 2 v :=
          Nat.lt_of_lt_of_le hSuccKLtM hmLe
        have hKLtV : k < Nat.pow 2 v :=
          Nat.lt_trans (Nat.lt_succ_self k) hSuccKLtV
        rw [nat_mod_eq_hmod, Nat.mod_eq_of_lt hKLtV] at hz0
        have hSubV :
            Int.subNatNat (Nat.pow 2 v) (Nat.succ k) =
              Int.ofNat (Nat.pow 2 v - (k + 1)) := by
          unfold Int.subNatNat
          rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hSuccKLtV)]
        rw [hSubV] at hz0
        dsimp only [Int.toNat] at hz0
        have hRemLtV : Nat.pow 2 v - (k + 1) < Nat.pow 2 v :=
          Nat.sub_lt hvPos (Nat.zero_lt_succ k)
        have hBv :
            (BitVec.ofNat v (Nat.pow 2 v - (k + 1))).toNat =
              Nat.pow 2 v - (k + 1) :=
          Nat.mod_eq_of_lt hRemLtV
        rw [hBv] at hz0
        have hRemPos : 0 < Nat.pow 2 v - (k + 1) :=
          Nat.sub_pos_of_lt hSuccKLtV
        rw [hz0] at hRemPos
        cases hRemPos

private theorem nat_shiftRight_zero (x : Nat) : Nat.shiftRight x 0 = x := rfl

private theorem signExtendBits_zero_to_toNat_zero (w : IntWidth)
    {bits : BitVec 128} (hLt : bits.toNat < intWidthModulus w)
    (hZero : signExtendBits w bits = 0) : bits.toNat = 0 := by
  unfold signExtendBits bvExtractLsb bvExtractLsb' at hZero
  rw [nat_shiftRight_zero] at hZero
  cases w with
  | i8 =>
    have hLow := low_toNat_zero_of_bvSignExtend_zero (by decide) (by decide)
      hZero
    change (BitVec.ofNat 8 bits.toNat).toNat = 0 at hLow
    have hMod : (BitVec.ofNat 8 bits.toNat).toNat = bits.toNat :=
      Nat.mod_eq_of_lt hLt
    rw [hMod] at hLow
    exact hLow
  | i16 =>
    have hLow := low_toNat_zero_of_bvSignExtend_zero (by decide) (by decide)
      hZero
    change (BitVec.ofNat 16 bits.toNat).toNat = 0 at hLow
    have hMod : (BitVec.ofNat 16 bits.toNat).toNat = bits.toNat :=
      Nat.mod_eq_of_lt hLt
    rw [hMod] at hLow
    exact hLow
  | i32 =>
    have hLow := low_toNat_zero_of_bvSignExtend_zero (by decide) (by decide)
      hZero
    change (BitVec.ofNat 32 bits.toNat).toNat = 0 at hLow
    have hMod : (BitVec.ofNat 32 bits.toNat).toNat = bits.toNat :=
      Nat.mod_eq_of_lt hLt
    rw [hMod] at hLow
    exact hLow
  | i64 =>
    have hLow := low_toNat_zero_of_bvSignExtend_zero (by decide) (by decide)
      hZero
    change (BitVec.ofNat 64 bits.toNat).toNat = 0 at hLow
    have hMod : (BitVec.ofNat 64 bits.toNat).toNat = bits.toNat :=
      Nat.mod_eq_of_lt hLt
    rw [hMod] at hLow
    exact hLow
  | i128 =>
    have hLow := low_toNat_zero_of_bvSignExtend_zero (by decide) (by decide)
      hZero
    change (BitVec.ofNat 128 bits.toNat).toNat = 0 at hLow
    have hMod : (BitVec.ofNat 128 bits.toNat).toNat = bits.toNat :=
      Nat.mod_eq_of_lt hLt
    rw [hMod] at hLow
    exact hLow
  | isize =>
    have hLow := low_toNat_zero_of_bvSignExtend_zero (by decide) (by decide)
      hZero
    change (BitVec.ofNat 64 bits.toNat).toNat = 0 at hLow
    have hMod : (BitVec.ofNat 64 bits.toNat).toNat = bits.toNat :=
      Nat.mod_eq_of_lt hLt
    rw [hMod] at hLow
    exact hLow

private theorem decodeScalar_zero_of_bits_zero (w : IntWidth) (signed : Bool) :
    decodeScalar ⟨w, signed, BitVec.ofNat 128 0⟩ = 0 := by
  cases signed <;> cases w <;> rfl

private theorem toNat_zero_of_decodeScalar_zero (w : IntWidth) (signed : Bool)
    {bits : BitVec 128} (hLt : bits.toNat < intWidthModulus w)
    (hDec : decodeScalar ⟨w, signed, bits⟩ = 0) :
    bits.toNat = 0 := by
  unfold decodeScalar at hDec
  dsimp only at hDec
  rw [truncateBits_of_toNat_lt hLt] at hDec
  cases signed with
  | false => injection hDec
  | true => exact signExtendBits_zero_to_toNat_zero w hLt hDec

/-! ### Layout, `decodeVal` Bridge, and Niche Partition Proofs -/

private theorem decodeVal_bridge (endian : TargetEndian) (signed : Bool)
    (w : IntWidth) {bs : List AllocByte}
    (hInit : Spec.AllInitBytes w.byteSize bs) :
    ∃ sv : ScalarVal,
      decodeVal endian (.int w signed) bs = .ok (some (.scalar sv)) ∧
      checkVal (.scalar sv) (.int w signed) = true ∧
      Spec.decodeIntBytes endian signed w bs = some (decodeScalar sv) := by
  let ⟨hbs, raw, hraw⟩ := hInit
  have hrawLen : raw.length = w.byteSize := (initBytes?_length hraw).trans hbs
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
    rw [hbs, intLayout_size_eq_byteSize w, Anneal.InitLemmas.nat_beq_refl]
    rfl
  have hLenEqTrue : Nat.beq bs.length w.byteSize = true := by
    rw [hbs, Anneal.InitLemmas.nat_beq_refl]
  refine ⟨⟨w, signed, bits⟩, ?_, checkVal_scalar_of_toNat_lt hBitsLt, ?_⟩
  · unfold decodeVal
    dsimp only [layoutOfTy]
    rw [ite_bool_false hLenBeq, ite_bool_false (intLayout_size_beq_zero w),
      hraw]
    dsimp only [evalConstLit]
    rw [show BitVec.ofNat 128 (decodeUInt endian raw) = bits from rfl,
      hTrunc, ite_bool_false (bv128_bne_self_eq_false bits)]
  · unfold Spec.decodeIntBytes
    rw [ite_bool_true hLenEqTrue, hraw]

private theorem decodeIntBytes_zero_iff (endian : TargetEndian) (signed : Bool)
    (w : IntWidth) {bs : List AllocByte}
    (hInit : Spec.AllInitBytes w.byteSize bs) :
    Spec.decodeIntBytes endian signed w bs = some 0 ↔
      Spec.ZeroNicheBytes w.byteSize bs := by
  let ⟨hbs, raw, hraw⟩ := hInit
  have hrawLen : raw.length = w.byteSize := (initBytes?_length hraw).trans hbs
  have hLenEqTrue : Nat.beq bs.length w.byteSize = true := by
    rw [hbs, Anneal.InitLemmas.nat_beq_refl]
  constructor
  · intro hDec0
    unfold Spec.decodeIntBytes at hDec0
    rw [ite_bool_true hLenEqTrue, hraw] at hDec0
    dsimp only at hDec0
    injection hDec0 with hSc0
    have hDecLt : decodeUInt endian raw < intWidthModulus w := by
      have h := decodeUInt_lt endian raw
      rw [hrawLen, two_pow_eight_mul_byteSize w] at h
      exact h
    have hDecLt128 : decodeUInt endian raw < Nat.pow 2 128 :=
      Nat.lt_of_lt_of_le hDecLt (intWidthModulus_le_128 w)
    have hBitsNat :
        (BitVec.ofNat 128 (decodeUInt endian raw)).toNat =
          decodeUInt endian raw :=
      Nat.mod_eq_of_lt hDecLt128
    have hBitsLt :
        (BitVec.ofNat 128 (decodeUInt endian raw)).toNat <
          intWidthModulus w := by
      rw [hBitsNat]; exact hDecLt
    have hToNat0 := toNat_zero_of_decodeScalar_zero w signed hBitsLt hSc0
    rw [hBitsNat] at hToNat0
    have hRawEq := eq_replicate_zero_of_decodeUInt_zero endian hToNat0
    rw [hrawLen] at hRawEq
    refine ⟨hbs, ?_⟩
    rw [hraw, hRawEq]
  · intro ⟨_, hNiche⟩
    unfold Spec.decodeIntBytes
    rw [ite_bool_true hLenEqTrue, hNiche]
    dsimp only
    rw [decodeUInt_replicate_zero endian w.byteSize,
      decodeScalar_zero_of_bits_zero w signed]

private theorem nonZeroValid_iff_not_niche (endian : TargetEndian)
    (signed : Bool) (w : IntWidth) (bs : List AllocByte) :
    Spec.NonZeroValidBytes endian signed w bs ↔
      (Spec.AllInitBytes w.byteSize bs ∧
        ¬ Spec.ZeroNicheBytes w.byteSize bs) := by
  constructor
  · intro ⟨hInit, z, hDec, hzNe⟩
    refine ⟨hInit, fun hNiche => ?_⟩
    have hDec0 := (decodeIntBytes_zero_iff endian signed w hInit).mpr hNiche
    rw [hDec] at hDec0
    injection hDec0 with hzEq
    exact hzNe hzEq
  · intro ⟨hInit, hNotNiche⟩
    let ⟨hbs, raw, hraw⟩ := hInit
    have hLenEqTrue : Nat.beq bs.length w.byteSize = true := by
      rw [hbs, Anneal.InitLemmas.nat_beq_refl]
    let z := decodeScalar ⟨w, signed, BitVec.ofNat 128 (decodeUInt endian raw)⟩
    have hDecZ : Spec.decodeIntBytes endian signed w bs = some z := by
      unfold Spec.decodeIntBytes
      rw [ite_bool_true hLenEqTrue, hraw]
    refine ⟨hInit, z, hDecZ, fun hz0 => ?_⟩
    rw [hz0] at hDecZ
    exact hNotNiche ((decodeIntBytes_zero_iff endian signed w hInit).mp hDecZ)

private theorem nonZeroValid_plain_iff (endian : TargetEndian) (signed : Bool)
    (w : IntWidth) {raw : List UInt8} (hLen : raw.length = w.byteSize) :
    Spec.NonZeroValidBytes endian signed w
        (raw.map (fun b => AllocByte.init b none)) ↔
      raw.map (fun b => AllocByte.init b none) ≠
        Spec.zeroAllocBytes w.byteSize := by
  have hBsLen :
      (raw.map (fun b => AllocByte.init b none)).length = w.byteSize := by
    rw [list_length_map, hLen]
  have hInit :
      Spec.AllInitBytes w.byteSize
        (raw.map (fun b => AllocByte.init b none)) :=
    ⟨hBsLen, raw, initBytes?_map_init raw⟩
  rw [nonZeroValid_iff_not_niche endian signed w]
  constructor
  · intro ⟨_, hNotNiche⟩ hEqZero
    apply hNotNiche
    rw [hEqZero]
    exact ⟨list_length_replicate w.byteSize (AllocByte.init 0 none),
      initBytes?_replicate_zero w.byteSize⟩
  · intro hNeZero
    refine ⟨hInit, fun ⟨_, hNiche⟩ => hNeZero ?_⟩
    rw [initBytes?_map_init raw] at hNiche
    injection hNiche with hRawRep
    rw [hRawRep, map_init_replicate_zero w.byteSize]

private theorem nonZeroValid_unit_one (endian : TargetEndian) (signed : Bool)
    (w : IntWidth) :
    Spec.NonZeroValidBytes endian signed w
      ((encodeUInt endian w.byteSize 1).map
        (fun b => AllocByte.init b none)) := by
  cases endian <;> cases signed <;> cases w <;>
    exact ⟨⟨rfl, _, rfl⟩, 1, rfl, fun h => nomatch h⟩

private theorem zeroAllocBytes_allInit (n : Nat) :
    Spec.AllInitBytes n (Spec.zeroAllocBytes n) :=
  ⟨list_length_replicate n (AllocByte.init 0 none),
    List.replicate n 0, initBytes?_replicate_zero n⟩

private theorem zeroAllocBytes_isNiche (n : Nat) :
    Spec.ZeroNicheBytes n (Spec.zeroAllocBytes n) :=
  ⟨list_length_replicate n (AllocByte.init 0 none),
    initBytes?_replicate_zero n⟩

private theorem zeroAllocBytes_not_nonZeroValid (endian : TargetEndian)
    (signed : Bool) (w : IntWidth) :
    ¬ Spec.NonZeroValidBytes endian signed w
        (Spec.zeroAllocBytes w.byteSize) := by
  rw [nonZeroValid_iff_not_niche]
  intro ⟨_, hNot⟩
  exact hNot (zeroAllocBytes_isNiche w.byteSize)

private theorem nonZeroIntoBytes_sound (endian : TargetEndian) (signed : Bool)
    (w : IntWidth) : Spec.NonZeroIntoBytesSound endian signed w := by
  intro sv hcv hNe
  let ⟨bits, hEq, hTrunc⟩ := checkVal_int_iff.mp hcv
  cases hEq
  have hModPos : 0 < intWidthModulus w := by cases w <;> decide
  have hBitsLt : bits.toNat < intWidthModulus w := by
    rw [← hTrunc, toNat_truncateBits]
    exact Nat.mod_lt bits.toNat hModPos
  let raw := encodeUInt endian w.byteSize bits.toNat
  let bs := raw.map (fun b => AllocByte.init b none)
  have hEnc : encodeVal endian (.int w signed) (.scalar ⟨w, signed, bits⟩) =
      .ok bs := by
    unfold encodeVal
    rw [hcv]
    rfl
  have hbsLen : bs.length = w.byteSize := by
    rw [list_length_map, encodeUInt_length]
  have hraw : initBytes? bs = some raw := initBytes?_map_init raw
  have hDecNat : decodeUInt endian raw = bits.toNat := by
    rw [decodeUInt_encodeUInt endian w.byteSize bits.toNat,
      two_pow_eight_mul_byteSize w]
    exact Nat.mod_eq_of_lt hBitsLt
  have hBitsEq : BitVec.ofNat 128 (decodeUInt endian raw) = bits :=
    bitVec_eq_of_toNat_eq (by rw [hDecNat]; exact Nat.mod_eq_of_lt bits.isLt)
  have hLenEqTrue : Nat.beq bs.length w.byteSize = true := by
    rw [hbsLen, Anneal.InitLemmas.nat_beq_refl]
  have hDecZ : Spec.decodeIntBytes endian signed w bs =
      some (decodeScalar ⟨w, signed, bits⟩) := by
    unfold Spec.decodeIntBytes
    rw [ite_bool_true hLenEqTrue, hraw]
    dsimp only
    rw [hBitsEq]
  exact ⟨intLayout w, bs, rfl, hEnc,
    hbsLen.trans (intLayout_size_eq_byteSize w).symm,
    not_mem_uninit_of_initBytes? hraw,
    ⟨⟨hbsLen, raw, hraw⟩, _, hDecZ, hNe⟩, hDecZ⟩

private theorem nonZeroIntoBytes_witness (signed : Bool) (w : IntWidth) :
    checkVal (.scalar ⟨w, signed, BitVec.ofNat 128 1⟩) (.int w signed) =
      true ∧
    decodeScalar ⟨w, signed, BitVec.ofNat 128 1⟩ ≠ 0 := by
  have hOne : decodeScalar ⟨w, signed, BitVec.ofNat 128 1⟩ = 1 := by
    cases signed <;> cases w <;> rfl
  refine ⟨checkVal_scalar_of_toNat_lt (by cases w <;> decide), fun h => ?_⟩
  rw [hOne] at h
  cases h

private theorem optionNonZero_niche_partition (endian : TargetEndian)
    (signed : Bool) (w : IntWidth) :
    Spec.OptionNonZeroNichePartition endian signed w := by
  intro bs
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hInit
      let ⟨hbs, raw, hraw⟩ := hInit
      have hLenEqTrue : Nat.beq bs.length w.byteSize = true := by
        rw [hbs, Anneal.InitLemmas.nat_beq_refl]
      let z :=
        decodeScalar ⟨w, signed, BitVec.ofNat 128 (decodeUInt endian raw)⟩
      have hDecZ : Spec.decodeIntBytes endian signed w bs = some z := by
        unfold Spec.decodeIntBytes
        rw [ite_bool_true hLenEqTrue, hraw]
      cases hz : z with
      | ofNat n =>
        cases n with
        | zero =>
          have hz0 : z = 0 := hz
          rw [hz0] at hDecZ
          exact Or.inl
            ((decodeIntBytes_zero_iff endian signed w hInit).mp hDecZ)
        | succ _ =>
          refine Or.inr ⟨hInit, z, hDecZ, fun hz0 => ?_⟩
          rw [hz] at hz0
          cases hz0
      | negSucc _ =>
        refine Or.inr ⟨hInit, z, hDecZ, fun hz0 => ?_⟩
        rw [hz] at hz0
        cases hz0
    · intro hOr
      cases hOr with
      | inl hNiche => exact ⟨hNiche.1, _, hNiche.2⟩
      | inr hValid => exact hValid.1
  · intro ⟨hNiche, hValid⟩
    have hPair := (nonZeroValid_iff_not_niche endian signed w bs).mp hValid
    exact hPair.2 hNiche
  · intro hUninit
    exact ⟨fun ⟨_, hNiche⟩ => not_mem_uninit_of_initBytes? hNiche hUninit,
      fun ⟨⟨_, _, hraw⟩, _⟩ => not_mem_uninit_of_initBytes? hraw hUninit⟩

/-! ### Alignment Proofs and Multi-Byte Alignment Refutations -/

private theorem multibyte_alignLog2 (w : IntWidth) (hw : w ≠ .i8) :
    0 < (intLayout w).alignLog2 := by
  cases w with
  | i8 => exact False.elim (hw rfl)
  | i16 => decide
  | i32 => decide
  | i64 => decide
  | i128 => decide
  | isize => decide

private theorem nonzero_niche_bit_validity : Spec.NonZeroNicheBitValiditySpec :=
  ⟨fun endian signed w =>
    ⟨rfl,
      intLayout_size_eq_byteSize w,
      fun _ hInit => decodeVal_bridge endian signed w hInit,
      fun _ hInit => decodeIntBytes_zero_iff endian signed w hInit,
      nonZeroValid_iff_not_niche endian signed w,
      fun _ hLen => nonZeroValid_plain_iff endian signed w hLen,
      nonZeroValid_unit_one endian signed w,
      zeroAllocBytes_allInit w.byteSize,
      zeroAllocBytes_isNiche w.byteSize,
      zeroAllocBytes_not_nonZeroValid endian signed w,
      nonZeroIntoBytes_sound endian signed w,
      (nonZeroIntoBytes_witness signed w).1,
      (nonZeroIntoBytes_witness signed w).2,
      optionNonZero_niche_partition endian signed w⟩,
    rfl,
    multibyte_alignLog2⟩

/-! ## Top-Level Proof-Unit Theorem -/

theorem verify : Expected.claim :=
  ⟨rfl, rfl, rfl, rfl, rfl, bodies_unique_identities,
   bodiesVerified_of_allCanonicalUnitMarkers rfl rfl rfl all_canonical_markers,
   ⟨⟨length_eq_of_allCanonicalUnitMarkers all_canonical_markers,
     unitMarkerMemAt_of_allCanonicalUnitMarkers rfl rfl rfl all_canonical_markers⟩,
    nonzero_niche_bit_validity⟩⟩

end Proof
