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

/-! ## Part 1: Captured MIR Sealing-Marker Verification -/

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

private theorem all_chunk_0 :
    allCanonicalUnitMarkers (Captured.program.bodies.take 10)
      (Spec.primitiveMarkerIdentities.take 10) = true := rfl

private theorem all_chunk_1 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 10).take 10)
      ((Spec.primitiveMarkerIdentities.drop 10).take 10) = true := rfl

private theorem all_chunk_2 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 20).take 10)
      ((Spec.primitiveMarkerIdentities.drop 20).take 10) = true := rfl

private theorem all_chunk_3 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 30).take 10)
      ((Spec.primitiveMarkerIdentities.drop 30).take 10) = true := rfl

private theorem all_chunk_4 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 40).take 10)
      ((Spec.primitiveMarkerIdentities.drop 40).take 10) = true := rfl

private theorem all_chunk_5 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 50).take 10)
      ((Spec.primitiveMarkerIdentities.drop 50).take 10) = true := rfl

private theorem all_chunk_6 :
    allCanonicalUnitMarkers ((Captured.program.bodies.drop 60).take 10)
      ((Spec.primitiveMarkerIdentities.drop 60).take 10) = true := rfl

private theorem all_chunk_7 :
    allCanonicalUnitMarkers (Captured.program.bodies.drop 70)
      (Spec.primitiveMarkerIdentities.drop 70) = true := rfl

private theorem all_canonical_markers :
    allCanonicalUnitMarkers Captured.program.bodies
      Spec.primitiveMarkerIdentities = true :=
  all_canonical_split 10 all_chunk_0 <|
  all_canonical_split 10 all_chunk_1 <| by
    rw [list_drop_drop]
    exact all_canonical_split 10 all_chunk_2 <| by
      rw [list_drop_drop]
      exact all_canonical_split 10 all_chunk_3 <| by
        rw [list_drop_drop]
        exact all_canonical_split 10 all_chunk_4 <| by
          rw [list_drop_drop]
          exact all_canonical_split 10 all_chunk_5 <| by
            rw [list_drop_drop]
            exact all_canonical_split 10 all_chunk_6 <| by
              rw [list_drop_drop]
              exact all_chunk_7

private theorem bodies_unique_identities :
    bodiesHaveUniqueIdentities Captured.program.bodies = true := rfl

/-! ## Part 2: Endian-Parametric `Trusted.MirSemantics.Bytes` Proofs -/

/-! ### `()` Proofs -/

private theorem unit_fromZeros (endian : TargetEndian) :
    Spec.IsFromZeros endian .unit :=
  ⟨⟨0, 0⟩, .unit, rfl, by cases endian <;> rfl, rfl⟩

private theorem unit_fromBytes (endian : TargetEndian) :
    Spec.IsFromBytes endian .unit := by
  refine ⟨⟨0, 0⟩, rfl, fun bs _ hbs _ => ?_⟩
  cases bs with
  | nil => exact ⟨.unit, by cases endian <;> rfl, rfl⟩
  | cons _ _ => cases hbs

private theorem unit_intoBytes (endian : TargetEndian) :
    Spec.IsIntoBytes endian .unit := by
  refine ⟨⟨0, 0⟩, rfl, ?_, ?_⟩
  · intro v hv
    have hu := checkVal_unit_iff.mp hv
    subst hu
    exact ⟨[], rfl⟩
  · intro v bs hEnc
    unfold encodeVal at hEnc
    cases hcv : checkVal v .unit with
    | false => rw [hcv] at hEnc; cases hEnc
    | true =>
      rw [hcv] at hEnc
      have hu := checkVal_unit_iff.mp hcv
      subst hu
      dsimp only at hEnc
      injection hEnc with hBs
      subst hBs
      exact ⟨rfl, [], rfl, rfl⟩

private theorem unit_unaligned : Spec.IsUnaligned .unit :=
  ⟨⟨0, 0⟩, rfl, rfl⟩

/-! ### `bool` Proofs and Refutation -/

private theorem bool_fromZeros (endian : TargetEndian) :
    Spec.IsFromZeros endian .bool :=
  ⟨⟨1, 0⟩, .bool false, rfl, by cases endian <;> rfl, rfl⟩

private theorem bool_intoBytes (endian : TargetEndian) :
    Spec.IsIntoBytes endian .bool := by
  refine ⟨⟨1, 0⟩, rfl, ?_, ?_⟩
  · intro v hv
    let ⟨b, hb⟩ := checkVal_bool_iff.mp hv
    subst hb
    exact ⟨[AllocByte.init (if b then 1 else 0) none], rfl⟩
  · intro v bs hEnc
    unfold encodeVal at hEnc
    cases hcv : checkVal v .bool with
    | false => rw [hcv] at hEnc; cases hEnc
    | true =>
      rw [hcv] at hEnc
      let ⟨b, hb⟩ := checkVal_bool_iff.mp hcv
      subst hb
      dsimp only at hEnc
      injection hEnc with hBs
      subst hBs
      exact ⟨rfl, [if b then 1 else 0], rfl, rfl⟩

private theorem bool_unaligned : Spec.IsUnaligned .bool :=
  ⟨⟨1, 0⟩, rfl, rfl⟩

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

/-! ### `char` Proofs and Refutations -/

private theorem checkVal_char_inv {v : Val} (h : checkVal v .char = true) :
    ∃ c : Char, v = .char c := by
  have hTy := checkVal_iff_ty?.mp h
  cases v with
  | char c => exact ⟨c, rfl⟩
  | unit | bool _ | ordering _ | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _
  | range _ _ | rangeTo _
  | rangeFrom _ | optionVal _ | array _ | bytes _ => cases hTy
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

private theorem char_fromZeros (endian : TargetEndian) :
    Spec.IsFromZeros endian .char :=
  ⟨⟨4, 2⟩, .char (Char.ofNat 0), rfl, by cases endian <;> rfl, rfl⟩

private theorem char_intoBytes (endian : TargetEndian) :
    Spec.IsIntoBytes endian .char := by
  refine ⟨⟨4, 2⟩, rfl, ?_, ?_⟩
  · intro v hv
    let ⟨c, hc⟩ := checkVal_char_inv hv
    subst hc
    exact ⟨(encodeUInt endian 4 c.toNat).map
      (fun b => AllocByte.init b none), rfl⟩
  · intro v bs hEnc
    unfold encodeVal at hEnc
    cases hcv : checkVal v .char with
    | false => rw [hcv] at hEnc; cases hEnc
    | true =>
      rw [hcv] at hEnc
      let ⟨c, hc⟩ := checkVal_char_inv hcv
      subst hc
      dsimp only at hEnc
      injection hEnc with hBs
      subst hBs
      refine ⟨?_, encodeUInt endian 4 c.toNat,
        initBytes?_map_init (encodeUInt endian 4 c.toNat), rfl⟩
      rw [list_length_map, encodeUInt_length]

private theorem char_tryFromBytes_sound (endian : TargetEndian) :
    Spec.CharTryFromBytesSound endian := by
  intro bs raw hbs hraw
  have hrawLen : raw.length = 4 := (initBytes?_length hraw).trans hbs
  have hDecLt32 : decodeUInt endian raw < Nat.pow 2 32 := by
    have h := decodeUInt_lt endian raw
    rw [hrawLen] at h
    exact h
  have hDecLt128 : decodeUInt endian raw < Nat.pow 2 128 :=
    Nat.lt_trans hDecLt32 (by decide)
  let bits : BitVec 128 := BitVec.ofNat 128 (decodeUInt endian raw)
  have hBitsNat : bits.toNat = decodeUInt endian raw :=
    Nat.mod_eq_of_lt hDecLt128
  have hBitsLt : bits.toNat < intWidthModulus .i32 := by
    rw [hBitsNat]; exact hDecLt32
  have hTrunc : truncateBits .i32 bits = bits :=
    truncateBits_of_toNat_lt hBitsLt
  have hLenBeq : (!Nat.beq bs.length 4) = false := by
    rw [hbs]; rfl
  constructor
  · intro hU
    unfold decodeVal
    dsimp only [layoutOfTy]
    rw [ite_bool_false hLenBeq, ite_bool_false (rfl : Nat.beq 4 0 = false),
      hraw]
    dsimp only [evalConstLit]
    rw [show BitVec.ofNat 128 (decodeUInt endian raw) = bits from rfl,
      hTrunc, ite_bool_false (bv128_bne_self_eq_false bits), hBitsNat,
      ite_bool_true hU]
    exact ⟨Char.ofNat (decodeUInt endian raw), rfl, rfl⟩
  · intro hNotU
    unfold decodeVal
    dsimp only [layoutOfTy]
    rw [ite_bool_false hLenBeq, ite_bool_false (rfl : Nat.beq 4 0 = false),
      hraw]
    dsimp only [evalConstLit]
    rw [show BitVec.ofNat 128 (decodeUInt endian raw) = bits from rfl,
      hTrunc, ite_bool_false (bv128_bne_self_eq_false bits), hBitsNat,
      ite_bool_false hNotU]

private theorem char_not_fromBytes (endian : TargetEndian) :
    decodeVal endian .char
      ((encodeUInt endian 4 0xD800).map (fun b => .init b none)) =
      .error .undefined ∧
    ¬ Spec.IsFromBytes endian .char := by
  have hBad :
      decodeVal endian .char
        ((encodeUInt endian 4 0xD800).map (fun b => .init b none)) =
        .error .undefined := by
    cases endian <;> rfl
  refine ⟨hBad, fun ⟨layout, hLay, hAll⟩ => ?_⟩
  injection hLay with hLayEq
  subst hLayEq
  have hLen :
      ((encodeUInt endian 4 0xD800).map
        (fun b => AllocByte.init b none)).length = 4 := by
    rw [list_length_map, encodeUInt_length]
  let ⟨_, hOk, _⟩ :=
    hAll _ (encodeUInt endian 4 0xD800) hLen
      (initBytes?_map_init (encodeUInt endian 4 0xD800))
  rw [hBad] at hOk
  cases hOk

private theorem char_not_unaligned :
    (∃ layout, layoutOfTy .char = some layout ∧ 0 < layout.alignLog2) ∧
    ¬ Spec.IsUnaligned .char := by
  refine ⟨⟨⟨4, 2⟩, rfl, by decide⟩, fun ⟨layout, hLay, hZero⟩ => ?_⟩
  injection hLay with hEq
  subst hEq
  cases hZero

/-! ### Integer (`u8`..`isize` = `IntWidth × Bool`) Proofs and Refutations -/

private theorem int_fromBytes (endian : TargetEndian) (w : IntWidth)
    (s : Bool) : Spec.IsFromBytes endian (.int w s) := by
  refine ⟨intLayout w, rfl, fun bs raw hbs hraw => ?_⟩
  exact ⟨.scalar ⟨w, s, BitVec.ofNat 128 (decodeUInt endian raw)⟩,
    decodeVal_int_of_initBytes? endian w s
      (hbs.trans (intLayout_size_eq_byteSize w)) hraw⟩

private theorem int_fromZeros (endian : TargetEndian) (w : IntWidth)
    (s : Bool) : Spec.IsFromZeros endian (.int w s) := by
  let ⟨layout, hLay, hAll⟩ := int_fromBytes endian w s
  let ⟨v, hDec, hCv⟩ :=
    hAll (List.replicate layout.size (AllocByte.init 0 none))
      (List.replicate layout.size 0)
      (List.length_replicate)
      (initBytes?_replicate_zero layout.size)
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

private theorem int_i8_unaligned (s : Bool) :
    Spec.IsUnaligned (.int .i8 s) :=
  ⟨⟨1, 0⟩, rfl, rfl⟩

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

private theorem primitive_bit_validity : Spec.PrimitiveBitValiditySpec :=
  ⟨fun endian =>
    ⟨unit_fromZeros endian,
      unit_fromBytes endian,
      unit_intoBytes endian,
      unit_unaligned,
      bool_fromZeros endian,
      bool_intoBytes endian,
      bool_unaligned,
      bool_tryFromBytes_sound endian,
      char_fromZeros endian,
      char_intoBytes endian,
      char_tryFromBytes_sound endian,
      fun w s => ⟨int_fromZeros endian w s, int_fromBytes endian w s,
        int_intoBytes endian w s⟩,
      int_i8_unaligned,
      bool_not_fromBytes endian,
      char_not_fromBytes endian⟩,
    char_not_unaligned,
    int_multibyte_not_unaligned⟩

/-! ## Top-Level Proof-Unit Theorem -/

theorem verify : Expected.claim :=
  ⟨rfl, rfl, rfl, rfl, rfl, bodies_unique_identities,
   bodiesVerified_of_allCanonicalUnitMarkers rfl rfl rfl all_canonical_markers,
   ⟨⟨length_eq_of_allCanonicalUnitMarkers all_canonical_markers,
     unitMarkerAt_of_allCanonicalUnitMarkers rfl rfl rfl all_canonical_markers⟩,
    primitive_bit_validity⟩⟩

end Proof
