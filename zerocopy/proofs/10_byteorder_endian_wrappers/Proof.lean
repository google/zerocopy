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
      (Spec.byteorderMarkerIdentities.take 10) = true := rfl

private theorem all_chunk_1 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 10).take 10)
      ((Spec.byteorderMarkerIdentities.drop 10).take 10) = true := rfl

private theorem all_chunk_2 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 20).take 10)
      ((Spec.byteorderMarkerIdentities.drop 20).take 10) = true := rfl

private theorem all_chunk_3 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 30).take 10)
      ((Spec.byteorderMarkerIdentities.drop 30).take 10) = true := rfl

private theorem all_chunk_4 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 40).take 10)
      ((Spec.byteorderMarkerIdentities.drop 40).take 10) = true := rfl

private theorem all_chunk_5 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 50).take 10)
      ((Spec.byteorderMarkerIdentities.drop 50).take 10) = true := rfl

private theorem all_chunk_6 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 60).take 10)
      ((Spec.byteorderMarkerIdentities.drop 60).take 10) = true := rfl

private theorem all_chunk_7 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 70).take 10)
      ((Spec.byteorderMarkerIdentities.drop 70).take 10) = true := rfl

private theorem all_chunk_8 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 80).take 10)
      ((Spec.byteorderMarkerIdentities.drop 80).take 10) = true := rfl

private theorem all_chunk_9 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 90).take 10)
      ((Spec.byteorderMarkerIdentities.drop 90).take 10) = true := rfl

private theorem all_chunk_10 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 100).take 10)
      ((Spec.byteorderMarkerIdentities.drop 100).take 10) = true := rfl

private theorem all_chunk_11 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 110).take 10)
      ((Spec.byteorderMarkerIdentities.drop 110).take 10) = true := rfl

private theorem all_chunk_12 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 120).take 10)
      ((Spec.byteorderMarkerIdentities.drop 120).take 10) = true := rfl

private theorem all_chunk_13 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 130).take 10)
      ((Spec.byteorderMarkerIdentities.drop 130).take 10) = true := rfl

private theorem all_chunk_14 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 140).take 10)
      ((Spec.byteorderMarkerIdentities.drop 140).take 10) = true := rfl

private theorem all_chunk_15 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 150).take 10)
      ((Spec.byteorderMarkerIdentities.drop 150).take 10) = true := rfl

private theorem all_chunk_16 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 160).take 10)
      ((Spec.byteorderMarkerIdentities.drop 160).take 10) = true := rfl

private theorem all_chunk_17 :
    allCanonicalUnitMarkers (Captured.program.bodies.drop 170)
      (Spec.byteorderMarkerIdentities.drop 170) = true := rfl

private theorem all_canonical_markers :
    allCanonicalUnitMarkers Captured.program.bodies Spec.byteorderMarkerIdentities = true :=
  all_canonical_split 10 all_chunk_0 <|
  all_canonical_split_drop 10 10 all_chunk_1 <|
  all_canonical_split_drop 20 10 all_chunk_2 <|
  all_canonical_split_drop 30 10 all_chunk_3 <|
  all_canonical_split_drop 40 10 all_chunk_4 <|
  all_canonical_split_drop 50 10 all_chunk_5 <|
  all_canonical_split_drop 60 10 all_chunk_6 <|
  all_canonical_split_drop 70 10 all_chunk_7 <|
  all_canonical_split_drop 80 10 all_chunk_8 <|
  all_canonical_split_drop 90 10 all_chunk_9 <|
  all_canonical_split_drop 100 10 all_chunk_10 <|
  all_canonical_split_drop 110 10 all_chunk_11 <|
  all_canonical_split_drop 120 10 all_chunk_12 <|
  all_canonical_split_drop 130 10 all_chunk_13 <|
  all_canonical_split_drop 140 10 all_chunk_14 <|
  all_canonical_split_drop 150 10 all_chunk_15 <|
  all_canonical_split_drop 160 10 all_chunk_16 all_chunk_17

private theorem bodies_unique_identities :
    bodiesHaveUniqueIdentities Captured.program.bodies = true := rfl

/-! ## Part 2: Model-Side Endian Codec, Alignment, and Bit-Validity Proofs -/

private theorem swapEndian_involutive (e : TargetEndian) :
    Spec.swapEndian (Spec.swapEndian e) = e := by
  cases e <;> rfl

private theorem encodeUInt_swapEndian (e : TargetEndian) (n value : Nat) :
    encodeUInt (Spec.swapEndian e) n value =
      (encodeUInt e n value).reverse := by
  cases e with
  | little => rfl
  | big =>
    unfold encodeUInt Spec.swapEndian
    exact (list_reverse_reverse (leBytesOfNat n value)).symm

private theorem decodeUInt_reverse_swap (e : TargetEndian) (bs : List UInt8) :
    decodeUInt e bs.reverse = decodeUInt (Spec.swapEndian e) bs := by
  cases e with
  | little => rfl
  | big =>
    unfold decodeUInt Spec.swapEndian
    rw [list_reverse_reverse]

private theorem encodeUInt_decodeUInt_swap (e : TargetEndian)
    (bs : List UInt8) :
    encodeUInt e bs.length (decodeUInt (Spec.swapEndian e) bs) =
      bs.reverse := by
  rw [← decodeUInt_reverse_swap e bs, ← list_length_reverse bs]
  exact encodeUInt_decodeUInt e bs.reverse

private theorem u8_foundation
    (e1 e2 : TargetEndian) (b : UInt8) (v : Nat) :
    decodeUInt e1 [b] = b.toNat ∧
    decodeUInt e1 [b] = decodeUInt e2 [b] ∧
    encodeUInt e1 1 v = [UInt8.ofNat (v % 256)] ∧
    decodeVal e1 (.int .i8 false) [AllocByte.init b none] =
      .ok (some (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)) := by
  have h1 := decodeUInt_singleton e1 b
  have h2 := decodeUInt_singleton e2 b
  have h3 := encodeUInt_singleton e1 v
  have hb128 : b.toNat < 2 ^ 128 :=
    Nat.lt_trans b.toBitVec.isLt (by decide)
  let bits : BitVec 128 := BitVec.ofNat 128 b.toNat
  have hbLt : bits.toNat < intWidthModulus .i8 := by
    change b.toNat % 2 ^ 128 < 256
    rw [Nat.mod_eq_of_lt hb128]
    exact b.toBitVec.isLt
  have hTrunc : truncateBits .i8 bits = bits :=
    truncateBits_of_toNat_lt hbLt
  have hDec :
      decodeVal e1 (.int .i8 false) [AllocByte.init b none] =
        .ok (some (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)) := by
    have hInit : initBytes? [AllocByte.init b none] = some [b] := rfl
    unfold decodeVal
    dsimp only [layoutOfTy, intLayout, List.length]
    rw [ite_bool_false (rfl : (!Nat.beq 1 1) = false),
      ite_bool_false (rfl : Nat.beq 1 0 = false), hInit]
    dsimp only [evalConstLit]
    rw [h1, show BitVec.ofNat 128 b.toNat = bits from rfl, hTrunc,
      ite_bool_false (bv128_bne_self_eq_false bits)]
  exact ⟨h1, h1.trans h2.symm, h3, hDec⟩

private theorem int_fromBytes (e : TargetEndian) (signed : Bool)
    (w : IntWidth) : Spec.IntFromBytesEndianSound e signed w := by
  intro bs ⟨hbsLen, raw, hraw⟩
  have hrawLen : raw.length = w.byteSize :=
    (initBytes?_length hraw).trans hbsLen
  have hDecLt : decodeUInt e raw < intWidthModulus w := by
    have h := decodeUInt_lt e raw
    rw [hrawLen, two_pow_eight_mul_byteSize w] at h
    exact h
  have hDec128 : decodeUInt e raw < Nat.pow 2 128 :=
    Nat.lt_of_lt_of_le hDecLt (intWidthModulus_le_128 w)
  let bits : BitVec 128 := BitVec.ofNat 128 (decodeUInt e raw)
  have hBitsNat : bits.toNat = decodeUInt e raw :=
    Nat.mod_eq_of_lt hDec128
  have hBitsLt : bits.toNat < intWidthModulus w := by
    rw [hBitsNat]; exact hDecLt
  have hTrunc : truncateBits w bits = bits :=
    truncateBits_of_toNat_lt hBitsLt
  have hLenBeq : (!Nat.beq bs.length (intLayout w).size) = false := by
    rw [hbsLen, intLayout_size_eq_byteSize w, Nat.beq_refl]
    rfl
  unfold decodeVal
  dsimp only [layoutOfTy]
  rw [ite_bool_false hLenBeq, ite_bool_false (intLayout_size_beq_zero w), hraw]
  dsimp only [evalConstLit]
  rw [show BitVec.ofNat 128 (decodeUInt e raw) = bits from rfl, hTrunc,
    ite_bool_false (bv128_bne_self_eq_false bits)]
  exact ⟨⟨w, signed, bits⟩, rfl, checkVal_scalar_of_toNat_lt hBitsLt⟩

private theorem int_intoBytes (e : TargetEndian) (signed : Bool)
    (w : IntWidth) : Spec.IntIntoBytesEndianSound e signed w := by
  intro sv hcv
  let ⟨bits, hEq, hTrunc⟩ := checkVal_int_iff.mp hcv
  cases hEq
  have hModPos : 0 < intWidthModulus w := by cases w <;> decide
  have hBitsLt : bits.toNat < intWidthModulus w := by
    rw [← hTrunc, toNat_truncateBits]
    exact Nat.mod_lt bits.toNat hModPos
  let raw := encodeUInt e w.byteSize bits.toNat
  let bs := raw.map (fun b => AllocByte.init b none)
  have hEnc : encodeVal e (.int w signed) (.scalar ⟨w, signed, bits⟩) =
      .ok bs := by
    unfold encodeVal
    rw [hcv]
    rfl
  have hbsLen : bs.length = w.byteSize := by
    rw [list_length_map, encodeUInt_length]
  have hraw : initBytes? bs = some raw := initBytes?_map_init raw
  have hDecNat : decodeUInt e raw = bits.toNat := by
    rw [decodeUInt_encodeUInt e w.byteSize bits.toNat,
      two_pow_eight_mul_byteSize w]
    exact Nat.mod_eq_of_lt hBitsLt
  have hBitsEq : BitVec.ofNat 128 (decodeUInt e raw) = bits :=
    bitVec_eq_of_toNat_eq (by rw [hDecNat]; exact Nat.mod_eq_of_lt bits.isLt)
  have hLenBeq : (!Nat.beq bs.length (intLayout w).size) = false := by
    rw [hbsLen, intLayout_size_eq_byteSize w, Nat.beq_refl]
    rfl
  have hDec : decodeVal e (.int w signed) bs =
      .ok (some (.scalar ⟨w, signed, bits⟩)) := by
    unfold decodeVal
    dsimp only [layoutOfTy]
    rw [ite_bool_false hLenBeq, ite_bool_false (intLayout_size_beq_zero w),
      hraw]
    dsimp only [evalConstLit]
    rw [hBitsEq, hTrunc, ite_bool_false (bv128_bne_self_eq_false bits)]
  exact ⟨bs, hEnc, hbsLen, ⟨raw, hraw, rfl⟩, hDec⟩

private theorem multibyte_alignment (w : IntWidth) (signed : Bool)
    (hw : w ≠ .i8) :
    ∃ l : LayoutData,
      layoutOfTy (.int w signed) = some l ∧
      l.size = w.byteSize ∧
      0 < l.alignLog2 := by
  cases w with
  | i8 => exact False.elim (hw rfl)
  | i16 => exact ⟨⟨2, 1⟩, rfl, rfl, by decide⟩
  | i32 => exact ⟨⟨4, 2⟩, rfl, rfl, by decide⟩
  | i64 => exact ⟨⟨8, 3⟩, rfl, rfl, by decide⟩
  | i128 => exact ⟨⟨16, 4⟩, rfl, rfl, by decide⟩
  | isize => exact ⟨⟨8, 3⟩, rfl, rfl, by decide⟩

private theorem raw_bits_codec_roundtrip (n bound : Nat)
    (hBound : bound = Nat.pow 2 (8 * n))
    (e : TargetEndian) (bits : Nat) (hLt : bits < bound) :
    decodeUInt e (encodeUInt e n bits) = bits ∧
    decodeUInt (Spec.swapEndian e) (encodeUInt e n bits).reverse = bits ∧
    (encodeUInt e n bits).length = n := by
  have hDec : decodeUInt e (encodeUInt e n bits) = bits := by
    rw [decodeUInt_encodeUInt e n bits, ← hBound]
    exact Nat.mod_eq_of_lt hLt
  have hSwap :
      decodeUInt (Spec.swapEndian e) (encodeUInt e n bits).reverse = bits := by
    rw [decodeUInt_reverse_swap, swapEndian_involutive, hDec]
  exact ⟨hDec, hSwap, encodeUInt_length e n bits⟩

private theorem concrete_endian_witnesses :
    encodeUInt .big 2 0x0102 = [0x01, 0x02] ∧
    encodeUInt .little 2 0x0102 = [0x02, 0x01] ∧
    encodeUInt .big 2 0x0102 ≠ encodeUInt .little 2 0x0102 ∧
    decodeUInt .big [0x01, 0x02] = 0x0102 ∧
    decodeUInt .little [0x01, 0x02] = 0x0201 ∧
    decodeUInt .big [0x01, 0x02] ≠ decodeUInt .little [0x01, 0x02] ∧
    encodeUInt .big 4 0x01020304 = [0x01, 0x02, 0x03, 0x04] ∧
    encodeUInt .little 4 0x01020304 = [0x04, 0x03, 0x02, 0x01] ∧
    decodeUInt .big [0x01, 0x02, 0x03, 0x04] = 0x01020304 ∧
    decodeUInt .little [0x01, 0x02, 0x03, 0x04] = 0x04030201 ∧
    decodeUInt .big (encodeUInt .little 8 0x0123456789ABCDEF).reverse =
      0x0123456789ABCDEF ∧
    decodeUInt .little (encodeUInt .big 16 0x0123456789ABCDEF).reverse =
      0x0123456789ABCDEF := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · decide
  · decide
  · rw [decodeUInt_reverse_swap]
    dsimp only [Spec.swapEndian]
    rw [decodeUInt_encodeUInt]
  · rw [decodeUInt_reverse_swap]
    dsimp only [Spec.swapEndian]
    rw [decodeUInt_encodeUInt]

private theorem byteorder_model_spec : Spec.ByteorderModelSpec := by
  refine ⟨rfl, u8_foundation, swapEndian_involutive, ?_,
    decodeUInt_reverse_swap, decodeUInt_encodeUInt, ?_, ?_,
    concrete_endian_witnesses, ?_, multibyte_alignment, ?_⟩
  · intro e n value
    exact ⟨encodeUInt_length e n value, encodeUInt_swapEndian e n value⟩
  · intro e n value hLt
    rw [decodeUInt_encodeUInt e n value]
    exact Nat.mod_eq_of_lt hLt
  · intro e bs
    exact ⟨encodeUInt_decodeUInt e bs, encodeUInt_decodeUInt_swap e bs⟩
  · intro e signed w
    exact ⟨int_fromBytes e signed w, int_intoBytes e signed w⟩
  · exact ⟨rfl, fun _ _ => rfl,
      raw_bits_codec_roundtrip 4 (Nat.pow 2 32) rfl,
      raw_bits_codec_roundtrip 8 (Nat.pow 2 64) rfl⟩

/-! ## Top-Level Proof-Unit Theorem -/

theorem verify : Expected.claim :=
  ⟨rfl, rfl, rfl, rfl, rfl, bodies_unique_identities,
   bodiesVerified_of_allCanonicalUnitMarkers rfl rfl rfl all_canonical_markers,
   ⟨⟨length_eq_of_allCanonicalUnitMarkers all_canonical_markers,
     unitMarkerMemAt_of_allCanonicalUnitMarkers rfl rfl rfl all_canonical_markers⟩,
    byteorder_model_spec⟩⟩

end Proof
