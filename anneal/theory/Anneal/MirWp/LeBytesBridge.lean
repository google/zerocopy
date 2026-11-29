-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.NotationExtra
public import Init.Data.BitVec.BasicAux
public import Init.Data.Fin.Basic
public import Init.Data.UInt.BasicAux
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Trusted
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.LeBytes
public import Anneal.InitLemmas
public import Anneal.MirWp

public section

namespace Anneal.MirWp.LeBytesBridge

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-!
# Bridge Between `Anneal.LeBytes` and `Trusted.MirSemantics.Bytes`

Connects pure `Anneal.LeBytes` (`List (BitVec 8)`) to `Trusted.MirSemantics`'s
`UInt8` byte codec (`leBytesOfNat`, `encodeUInt`, `natOfLeBytes`, `decodeUInt`),
keeping `Anneal.LeBytes` `Trusted`-free while deriving endian length, range,
round-trip, reversal, singleton, and allocation-decoding laws.
-/

/-! ## Part 1: Minimal `List` & `UInt8` Helpers -/

theorem list_length_map {α β : Type} (f : α → β) :
    ∀ (xs : List α), (xs.map f).length = xs.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (list_length_map f rest)

private theorem list_length_reverseAux {α : Type} (xs acc : List α) :
    (List.reverseAux xs acc).length = xs.length + acc.length := by
  induction xs generalizing acc with
  | nil => exact (Nat.zero_add acc.length).symm
  | cons _ rest ih =>
    unfold List.reverseAux; rw [ih]
    change rest.length + (acc.length + 1) = (rest.length + 1) + acc.length
    rw [Nat.add_assoc, Nat.add_comm 1 acc.length, ← Nat.add_assoc]

theorem list_length_reverse {α : Type} (xs : List α) :
    xs.reverse.length = xs.length := by
  unfold List.reverse; rw [list_length_reverseAux]; exact Nat.add_zero xs.length

theorem list_reverse_append {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).reverse = ys.reverse ++ xs.reverse
  | [], ys => by rw [List.nil_append]; exact (List.append_nil ys.reverse).symm
  | x :: xs, ys => by
    change (x :: (xs ++ ys)).reverse = ys.reverse ++ (x :: xs).reverse
    rw [List.reverse_cons, List.reverse_cons, list_reverse_append xs ys, List.append_assoc]

theorem list_reverse_reverse {α : Type} :
    ∀ (xs : List α), xs.reverse.reverse = xs
  | [] => rfl
  | x :: xs => by
    rw [List.reverse_cons, list_reverse_append xs.reverse [x], list_reverse_reverse xs]; rfl

private theorem list_map_append {α β : Type} (f : α → β) :
    ∀ (xs ys : List α), (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | _ :: rest, ys => congrArg (List.cons _) (list_map_append f rest ys)

private theorem list_map_reverse {α β : Type} (f : α → β) :
    ∀ (xs : List α), xs.reverse.map f = (xs.map f).reverse
  | [] => rfl
  | x :: rest => by
    rw [List.reverse_cons, list_map_append, list_map_reverse f rest]
    change (rest.map f).reverse ++ [f x] = (f x :: rest.map f).reverse
    rw [List.reverse_cons]

private theorem list_map_id_comp {α β : Type} (f : α → β) (g : β → α)
    (hfg : ∀ x, g (f x) = x) : ∀ (xs : List α), (xs.map f).map g = xs
  | [] => rfl
  | x :: rest => by
    change g (f x) :: (rest.map f).map g = x :: rest
    rw [hfg x, list_map_id_comp f g hfg rest]

private theorem uint8_ofNat_mod_eq_ofBitVec (v : Nat) :
    UInt8.ofNat (Nat.mod v 256) = UInt8.ofBitVec (BitVec.ofNat 8 v) := by
  refine congrArg UInt8.ofBitVec (bitVec_eq_of_toNat_eq ?_)
  change Nat.mod (Nat.mod v 256) 256 = Nat.mod v 256
  exact Nat.mod_eq_of_lt (Nat.mod_lt v (by decide))

private theorem uint8_ofBitVec_toBitVec (b : UInt8) :
    UInt8.ofBitVec b.toBitVec = b := by cases b; rfl

/-! ## Part 2: `Anneal.LeBytes` ↔ `Trusted.MirSemantics.Bytes` Bridges -/

theorem leBytesOfNat_eq_map_toLeBytesAux :
    ∀ (n v : Nat),
      leBytesOfNat n v = (Anneal.LeBytes.toLeBytesAux n v).map UInt8.ofBitVec
  | 0, _ => rfl
  | n + 1, v => by
    unfold leBytesOfNat; rw [Anneal.LeBytes.toLeBytesAux_succ]
    change UInt8.ofNat (Nat.mod v 256) :: leBytesOfNat n (Nat.div v 256) =
      UInt8.ofBitVec (BitVec.ofNat 8 v) ::
        (Anneal.LeBytes.toLeBytesAux n (HDiv.hDiv v 256)).map UInt8.ofBitVec
    rw [uint8_ofNat_mod_eq_ofBitVec v,
      leBytesOfNat_eq_map_toLeBytesAux n (Nat.div v 256)]; rfl

theorem natOfLeBytes_eq_fromLeBytes_map :
    ∀ (raw : List UInt8),
      natOfLeBytes raw = Anneal.LeBytes.fromLeBytes (raw.map UInt8.toBitVec)
  | [] => rfl
  | b :: rest => by
    unfold natOfLeBytes
    change b.toNat + 256 * natOfLeBytes rest =
      b.toBitVec.toNat + 256 * Anneal.LeBytes.fromLeBytes (rest.map UInt8.toBitVec)
    rw [natOfLeBytes_eq_fromLeBytes_map rest]; rfl

theorem encodeUInt_little_eq_toLeBytes (n : Nat) (x : BitVec (n * 8)) :
    encodeUInt .little n x.toNat =
      (Anneal.LeBytes.toLeBytes n x).map UInt8.ofBitVec :=
  leBytesOfNat_eq_map_toLeBytesAux n x.toNat

theorem encodeUInt_big_eq_toBeBytes (n : Nat) (x : BitVec (n * 8)) :
    encodeUInt .big n x.toNat =
      (Anneal.LeBytes.toBeBytes n x).map UInt8.ofBitVec := by
  unfold encodeUInt Anneal.LeBytes.toBeBytes Anneal.LeBytes.toLeBytes
  rw [leBytesOfNat_eq_map_toLeBytesAux n x.toNat, list_map_reverse]

theorem decodeUInt_little_eq_fromLeBytes (raw : List UInt8) :
    decodeUInt .little raw = Anneal.LeBytes.fromLeBytes (raw.map UInt8.toBitVec) :=
  natOfLeBytes_eq_fromLeBytes_map raw

theorem decodeUInt_big_eq_fromBeBytes (raw : List UInt8) :
    decodeUInt .big raw = Anneal.LeBytes.fromBeBytes (raw.map UInt8.toBitVec) := by
  unfold decodeUInt Anneal.LeBytes.fromBeBytes
  rw [natOfLeBytes_eq_fromLeBytes_map raw.reverse, list_map_reverse]

/-! ## Part 3: Derived `Trusted.MirSemantics.Bytes` Codec Laws -/

@[expose] def flipEndian : TargetEndian → TargetEndian
  | .little => .big
  | .big => .little

theorem leBytesOfNat_length (n value : Nat) : (leBytesOfNat n value).length = n := by
  rw [leBytesOfNat_eq_map_toLeBytesAux, list_length_map,
    Anneal.LeBytes.toLeBytesAux_length]

theorem encodeUInt_length (endian : TargetEndian) (n value : Nat) :
    (encodeUInt endian n value).length = n := by
  cases endian with
  | little => exact leBytesOfNat_length n value
  | big => unfold encodeUInt; rw [list_length_reverse]; exact leBytesOfNat_length n value

theorem natOfLeBytes_lt (raw : List UInt8) :
    natOfLeBytes raw < Nat.pow 2 (8 * raw.length) := by
  rw [natOfLeBytes_eq_fromLeBytes_map raw, Nat.mul_comm 8 raw.length]
  have h := Anneal.LeBytes.fromLeBytes_lt (raw.map UInt8.toBitVec)
  rw [list_length_map] at h; exact h

theorem decodeUInt_lt (endian : TargetEndian) (raw : List UInt8) :
    decodeUInt endian raw < Nat.pow 2 (8 * raw.length) := by
  cases endian with
  | little => exact natOfLeBytes_lt raw
  | big =>
    unfold decodeUInt; have h := natOfLeBytes_lt raw.reverse
    rw [list_length_reverse] at h; exact h

theorem decodeUInt_singleton (endian : TargetEndian) (b : UInt8) :
    decodeUInt endian [b] = b.toNat := by
  cases endian <;> (
    dsimp only [decodeUInt, List.reverse, List.reverseAux, natOfLeBytes]
    rw [Nat.mul_zero, Nat.add_zero])

theorem encodeUInt_singleton (endian : TargetEndian) (v : Nat) :
    encodeUInt endian 1 v = [UInt8.ofNat (Nat.mod v 256)] := by cases endian <;> rfl

theorem natOfLeBytes_leBytesOfNat (n v : Nat) :
    natOfLeBytes (leBytesOfNat n v) = Nat.mod v (Nat.pow 2 (8 * n)) := by
  rw [natOfLeBytes_eq_fromLeBytes_map, leBytesOfNat_eq_map_toLeBytesAux,
    list_map_id_comp UInt8.ofBitVec UInt8.toBitVec (fun _ => rfl),
    Anneal.LeBytes.fromLeBytes_toLeBytesAux, Nat.mul_comm 8 n]; rfl

theorem leBytesOfNat_natOfLeBytes (bs : List UInt8) :
    leBytesOfNat bs.length (natOfLeBytes bs) = bs := by
  rw [leBytesOfNat_eq_map_toLeBytesAux, natOfLeBytes_eq_fromLeBytes_map,
    ← list_length_map UInt8.toBitVec bs, Anneal.LeBytes.toLeBytesAux_fromLeBytes,
    list_map_id_comp UInt8.toBitVec UInt8.ofBitVec uint8_ofBitVec_toBitVec]

theorem encodeUInt_reverse (e : TargetEndian) (n value : Nat) :
    (encodeUInt e n value).reverse = encodeUInt (flipEndian e) n value := by
  cases e with
  | little => rfl
  | big => unfold encodeUInt flipEndian; exact list_reverse_reverse _

theorem decodeUInt_reverse (e : TargetEndian) (bs : List UInt8) :
    decodeUInt e bs.reverse = decodeUInt (flipEndian e) bs := by
  cases e with
  | little => rfl
  | big => unfold decodeUInt flipEndian; rw [list_reverse_reverse]

theorem decodeUInt_encodeUInt (e : TargetEndian) (n value : Nat) :
    decodeUInt e (encodeUInt e n value) = Nat.mod value (Nat.pow 2 (8 * n)) := by
  cases e with
  | little => exact natOfLeBytes_leBytesOfNat n value
  | big =>
    unfold decodeUInt encodeUInt; rw [list_reverse_reverse]
    exact natOfLeBytes_leBytesOfNat n value

theorem encodeUInt_decodeUInt (e : TargetEndian) (bs : List UInt8) :
    encodeUInt e bs.length (decodeUInt e bs) = bs := by
  cases e with
  | little => exact leBytesOfNat_natOfLeBytes bs
  | big =>
    unfold encodeUInt decodeUInt
    rw [← list_length_reverse bs, leBytesOfNat_natOfLeBytes bs.reverse,
      list_reverse_reverse]

/-! ## Part 4: `initBytes?`, Scalar Layout, and `decodeVal` Helpers -/

theorem bv128_bne_self_eq_false (x : BitVec 128) : (x != x) = false := by
  unfold bne; rw [beq_self_eq_true x]; rfl

theorem initBytes?_length :
    ∀ {bs : List AllocByte} {raw : List UInt8},
      initBytes? bs = some raw → raw.length = bs.length
  | [], _, h => by injection h with hEq; subst hEq; rfl
  | .uninit :: _, _, h => by cases h
  | .init _ _ :: rest, _, h => by
    unfold initBytes? at h
    cases hRest : initBytes? rest with
    | none => rw [hRest] at h; cases h
    | some _ =>
      rw [hRest] at h; injection h with hEq; subst hEq
      exact congrArg Nat.succ (initBytes?_length hRest)

theorem initBytes?_map_init :
    ∀ (raw : List UInt8),
      initBytes? (raw.map (fun b => AllocByte.init b none)) = some raw
  | [] => rfl
  | _ :: rest => by unfold List.map initBytes?; rw [initBytes?_map_init rest]

theorem initBytes?_replicate_zero :
    ∀ (n : Nat),
      initBytes? (List.replicate n (AllocByte.init 0 none)) = some (List.replicate n 0)
  | 0 => rfl
  | n + 1 => by unfold List.replicate initBytes?; rw [initBytes?_replicate_zero n]

theorem intLayout_size_eq_byteSize (w : IntWidth) : (intLayout w).size = w.byteSize := by cases w <;> rfl
theorem intLayout_size_beq_zero (w : IntWidth) : Nat.beq (intLayout w).size 0 = false := by cases w <;> rfl
theorem two_pow_eight_mul_byteSize (w : IntWidth) : Nat.pow 2 (8 * w.byteSize) = intWidthModulus w := by cases w <;> rfl
theorem intWidthModulus_le_128 (w : IntWidth) : intWidthModulus w ≤ Nat.pow 2 128 := by cases w <;> decide

/-- Decode any `w.byteSize`-byte initialized allocation slice `bs` into a
well-formed integer scalar. -/
theorem decodeVal_int_of_initBytes? (endian : TargetEndian) (w : IntWidth)
    (s : Bool) {bs : List AllocByte} {raw : List UInt8}
    (hbs : bs.length = w.byteSize) (hraw : initBytes? bs = some raw) :
    decodeVal endian (.int w s) bs =
      .ok (some (.scalar ⟨w, s, BitVec.ofNat 128 (decodeUInt endian raw)⟩)) ∧
    checkVal (.scalar ⟨w, s, BitVec.ofNat 128 (decodeUInt endian raw)⟩)
      (.int w s) = true := by
  have hrawLen : raw.length = w.byteSize := (initBytes?_length hraw).trans hbs
  have hDecLt : decodeUInt endian raw < intWidthModulus w := by
    have h := decodeUInt_lt endian raw
    rw [hrawLen, two_pow_eight_mul_byteSize w] at h; exact h
  let bits : BitVec 128 := BitVec.ofNat 128 (decodeUInt endian raw)
  have hBitsNat : bits.toNat = decodeUInt endian raw :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hDecLt (intWidthModulus_le_128 w))
  have hBitsLt : bits.toNat < intWidthModulus w := by rw [hBitsNat]; exact hDecLt
  have hLenBeq : (!Nat.beq bs.length (intLayout w).size) = false := by
    rw [hbs, intLayout_size_eq_byteSize w, Anneal.InitLemmas.nat_beq_refl]; rfl
  refine ⟨?_, checkVal_scalar_of_toNat_lt hBitsLt⟩
  unfold decodeVal; dsimp only [layoutOfTy]
  rw [ite_bool_false hLenBeq, ite_bool_false (intLayout_size_beq_zero w), hraw]
  dsimp only [evalConstLit]
  rw [show BitVec.ofNat 128 (decodeUInt endian raw) = bits from rfl,
    truncateBits_of_toNat_lt hBitsLt, ite_bool_false (bv128_bne_self_eq_false bits)]

end Anneal.MirWp.LeBytesBridge

end
