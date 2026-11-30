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
public import Init.Data.Char.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Anneal.Generic.Syntax
public import Anneal.Generic.TypeSpec
public import Anneal.Generic.OpenSemantics
public import Anneal.Generic.Erasure.Normalize
public import Anneal.Generic.Erasure.OpenTransfer

public section

namespace Anneal.Generic

open Trusted.MirAst Trusted.MirSemantics
open ErasureInternal

/-!
# Day-1 Erasure Equivalence & Value-Check Bridge
(`Anneal.Generic.Erasure.Day1Bridge`)

Equivalence between `toDay1?` and total erasure (`day1OfBodySome_eq`,
`day1OfProgSome_eq`), scalar/constant value checks, and the bridge from
Day-1 `checkVal` and entry arguments to open `TypeLayoutSpec` checks.
-/

/-! ## Part IV: Lockstep Simulation & `ClosedInstantiationTransfer` -/

theorem ErasureInternal.nat_ble_true {a b : Nat} (h : a ≤ b) :
    Nat.ble a b = true :=
  (Nat.ble_eq).mpr h

theorem ErasureInternal.nat_ble_false {a b : Nat} (h : b < a) :
    Nat.ble a b = false := by
  cases hB : Nat.ble a b with
  | false => rfl
  | true => exact False.elim (Nat.not_le_of_gt h (Nat.ble_eq.mp hB))

private theorem nat_lt_of_blt {a b : Nat} (h : Nat.blt a b = true) :
    a < b :=
  Nat.blt_eq.mp h

private theorem nat_ble_of_true {a b : Nat} (h : Nat.ble a b = true) :
    a ≤ b :=
  Nat.ble_eq.mp h

private theorem char_isUnicodeScalar (c : Char) :
    isUnicodeScalar c.toNat = true := by
  change (Nat.ble c.val.toNat 0x10ffff &&
    !(Nat.ble 0xd800 c.val.toNat && Nat.ble c.val.toNat 0xdfff)) = true
  cases c.valid with
  | inl hLo =>
      rw [nat_ble_true (Nat.le_trans (Nat.le_of_lt hLo) (by decide))]
      rw [nat_ble_false hLo]
      rfl
  | inr hHi =>
      rw [nat_ble_true (Nat.le_of_lt_succ hHi.2)]
      have hNotLe : Nat.ble c.val.toNat 0xdfff = false :=
        nat_ble_false (Nat.lt_of_le_of_lt (by decide) hHi.1)
      rw [hNotLe]
      cases Nat.ble 0xd800 c.val.toNat <;> rfl

private theorem fin_ofNat_toNat_lt {m a : Nat} (hm : 0 < m) (ha : a < m) :
    Fin.Internal.ofNat m hm a = ⟨a, ha⟩ := by
  cases m with
  | zero => cases hm
  | succ k =>
      apply Fin.eq_of_val_eq
      exact Nat.mod_eq_of_lt ha

private theorem bv_ofNat_toNat {w : Nat} (x : BitVec w) :
    BitVec.ofNat w x.toNat = x := by
  cases x with
  | ofFin f =>
      cases f with
      | mk val isLt =>
          exact congrArg BitVec.ofFin (fin_ofNat_toNat_lt _ isLt)

private theorem bv128_beq_self (x : BitVec 128) : (x == x) = true := by
  exact beq_self_eq_true x

private theorem truncateBits_toNat_lt (w : IntWidth) (x : BitVec 128) :
    (truncateBits w x).toNat < Nat.pow 2 w.bitWidth := by
  cases w with
  | i8 =>
      change HMod.hMod (HMod.hMod (HShiftRight.hShiftRight x.toNat 0)
        (Nat.pow 2 8)) (Nat.pow 2 128) < Nat.pow 2 8
      have hLt : HMod.hMod (HShiftRight.hShiftRight x.toNat 0) (Nat.pow 2 8) <
          Nat.pow 2 8 :=
        Nat.mod_lt _ (by decide)
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hLt (by decide))]
      exact hLt
  | i16 =>
      change HMod.hMod (HMod.hMod (HShiftRight.hShiftRight x.toNat 0)
        (Nat.pow 2 16)) (Nat.pow 2 128) < Nat.pow 2 16
      have hLt : HMod.hMod (HShiftRight.hShiftRight x.toNat 0) (Nat.pow 2 16) <
          Nat.pow 2 16 :=
        Nat.mod_lt _ (by decide)
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hLt (by decide))]
      exact hLt
  | i32 =>
      change HMod.hMod (HMod.hMod (HShiftRight.hShiftRight x.toNat 0)
        (Nat.pow 2 32)) (Nat.pow 2 128) < Nat.pow 2 32
      have hLt : HMod.hMod (HShiftRight.hShiftRight x.toNat 0) (Nat.pow 2 32) <
          Nat.pow 2 32 :=
        Nat.mod_lt _ (by decide)
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hLt (by decide))]
      exact hLt
  | i64 =>
      change HMod.hMod (HMod.hMod (HShiftRight.hShiftRight x.toNat 0)
        (Nat.pow 2 64)) (Nat.pow 2 128) < Nat.pow 2 64
      have hLt : HMod.hMod (HShiftRight.hShiftRight x.toNat 0) (Nat.pow 2 64) <
          Nat.pow 2 64 :=
        Nat.mod_lt _ (by decide)
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hLt (by decide))]
      exact hLt
  | isize =>
      change HMod.hMod (HMod.hMod (HShiftRight.hShiftRight x.toNat 0)
        (Nat.pow 2 64)) (Nat.pow 2 128) < Nat.pow 2 64
      have hLt : HMod.hMod (HShiftRight.hShiftRight x.toNat 0) (Nat.pow 2 64) <
          Nat.pow 2 64 :=
        Nat.mod_lt _ (by decide)
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hLt (by decide))]
      exact hLt
  | i128 =>
      change HMod.hMod (HMod.hMod (HShiftRight.hShiftRight x.toNat 0)
        (Nat.pow 2 128)) (Nat.pow 2 128) < Nat.pow 2 128
      exact Nat.mod_lt _ (by decide)

private theorem truncateBits_idem (w : IntWidth) (x : BitVec 128) :
    truncateBits w (truncateBits w x) = truncateBits w x := by
  have hLt := truncateBits_toNat_lt w x
  have h128 : ∀ y : BitVec 128, y.toNat < Nat.pow 2 w.bitWidth →
      truncateBits w y = y := by
    intro y hYLt
    cases w with
    | i8 =>
        change BitVec.ofNat 128
          (HMod.hMod (HShiftRight.hShiftRight y.toNat 0) (Nat.pow 2 8)) = y
        have hY8 : y.toNat < Nat.pow 2 8 := hYLt
        rw [Nat.shiftRight_zero, Nat.mod_eq_of_lt hY8, bv_ofNat_toNat]
    | i16 =>
        change BitVec.ofNat 128
          (HMod.hMod (HShiftRight.hShiftRight y.toNat 0) (Nat.pow 2 16)) = y
        have hY16 : y.toNat < Nat.pow 2 16 := hYLt
        rw [Nat.shiftRight_zero, Nat.mod_eq_of_lt hY16, bv_ofNat_toNat]
    | i32 =>
        change BitVec.ofNat 128
          (HMod.hMod (HShiftRight.hShiftRight y.toNat 0) (Nat.pow 2 32)) = y
        have hY32 : y.toNat < Nat.pow 2 32 := hYLt
        rw [Nat.shiftRight_zero, Nat.mod_eq_of_lt hY32, bv_ofNat_toNat]
    | i64 =>
        change BitVec.ofNat 128
          (HMod.hMod (HShiftRight.hShiftRight y.toNat 0) (Nat.pow 2 64)) = y
        have hY64 : y.toNat < Nat.pow 2 64 := hYLt
        rw [Nat.shiftRight_zero, Nat.mod_eq_of_lt hY64, bv_ofNat_toNat]
    | isize =>
        change BitVec.ofNat 128
          (HMod.hMod (HShiftRight.hShiftRight y.toNat 0) (Nat.pow 2 64)) = y
        have hYIs : y.toNat < Nat.pow 2 64 := hYLt
        rw [Nat.shiftRight_zero, Nat.mod_eq_of_lt hYIs, bv_ofNat_toNat]
    | i128 =>
        change BitVec.ofNat 128
          (HMod.hMod (HShiftRight.hShiftRight y.toNat 0) (Nat.pow 2 128)) = y
        have hY128 : y.toNat < Nat.pow 2 128 := hYLt
        rw [Nat.shiftRight_zero, Nat.mod_eq_of_lt hY128, bv_ofNat_toNat]
  exact h128 (truncateBits w x) hLt

private theorem scalarVal_wf_lt {sv : ScalarVal} (hWf : sv.wf = true) :
    sv.bits.toNat < Nat.pow 2 sv.width.bitWidth := by
  unfold ScalarVal.wf at hWf
  have hEq : truncateBits sv.width sv.bits = sv.bits := eq_of_beq hWf
  rw [← hEq]
  exact truncateBits_toNat_lt sv.width sv.bits

private theorem scalarVal_wf_le_max {sv : ScalarVal} (hWf : sv.wf = true) :
    sv.bits.toNat ≤ Nat.pow 2 sv.width.bitWidth - 1 :=
  Nat.le_pred_of_lt (scalarVal_wf_lt hWf)

private theorem scalarVal_wf_truncate (w : IntWidth) (s : Bool)
    (bits : BitVec 128) :
    ({ width := w, signed := s, bits := truncateBits w bits } :
      ScalarVal).wf = true := by
  unfold ScalarVal.wf
  dsimp only
  rw [truncateBits_idem w bits]
  exact bv128_beq_self _

theorem ErasureInternal.bang_true_eq_false {b : Bool} (h : b = true) :
    (!b) = false := by
  rw [h]; rfl

private theorem list_map_map {α β γ : Type} (g : β → γ) (f : α → β) :
    ∀ xs : List α, (xs.map f).map g = xs.map (fun x => g (f x))
  | [] => rfl
  | _ :: xs => congrArg (fun tl => _ :: tl) (list_map_map g f xs)

private theorem list_map_drop {α β : Type} (f : α → β) :
    ∀ (xs : List α) (n : Nat), (xs.map f).drop n = (xs.drop n).map f
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => list_map_drop f xs n

private theorem list_map_take {α β : Type} (f : α → β) :
    ∀ (xs : List α) (n : Nat), (xs.map f).take n = (xs.take n).map f
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => congrArg (fun tl => _ :: tl) (list_map_take f xs n)

theorem ErasureInternal.list_drop_of_le {α : Type} :
    ∀ (xs : List α) (n : Nat), xs.length ≤ n → xs.drop n = []
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | _ :: _, 0, h => by cases h
  | _ :: xs, n + 1, h => list_drop_of_le xs n (Nat.le_of_succ_le_succ h)

theorem ErasureInternal.nat_list_nonempty_zero_lt :
    ∀ ds : List Nat, (!ds.isEmpty) = true → Nat.blt 0 ds.length = true
  | [], h => by cases h
  | _ :: _, _ => rfl

private theorem findDiscrVariantAux_lt (bits : BitVec 128) :
    ∀ (idx : Nat) (ds : List Nat) (v : Nat),
      findDiscrVariantAux idx bits ds = some v → v < idx + ds.length
  | _, [], _, h => by cases h
  | idx, d :: ds, v, h => by
      dsimp only [findDiscrVariantAux] at h
      revert h
      cases hEq : (BitVec.ofNat 128 d == bits) with
      | true =>
          intro h
          cases h
          exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
      | false =>
          intro h
          have hSub := findDiscrVariantAux_lt bits (idx + 1) ds v h
          rw [Nat.add_assoc, Nat.add_comm 1 ds.length] at hSub
          exact hSub

theorem ErasureInternal.evalConstLit_checkVal (mty : MirTy) (lit : ConstLit) (v : Val)
    (h : evalConstLit mty lit = .ok v) :
    checkVal v mty = true := by
  cases mty with
  | int w s =>
      cases lit with
      | zeroSized | rodataBytes _ | rodataRef _ _ _ _ => cases h
      | scalar bits =>
          dsimp only [evalConstLit] at h
          revert h
          cases hNe : (truncateBits w bits != bits) with
          | true => intro h; cases h
          | false =>
              intro h
              cases h
              dsimp only [checkVal, Val.ty?]
              rw [ite_cond_true (scalarVal_wf_truncate w s bits)]
              dsimp only [MirTy.beq]
              rw [intWidth_beq_self, beq_self_eq_true]
              rfl
  | bool =>
      cases lit with
      | zeroSized | rodataBytes _ | rodataRef _ _ _ _ => cases h
      | scalar bits =>
          dsimp only [evalConstLit] at h
          revert h
          cases hNe : (truncateBits .i8 bits != bits) with
          | true => intro h; cases h
          | false =>
              intro h
              revert h
              cases hB0 : (UInt8.ofNat (truncateBits .i8 bits).toNat == 0) with
              | true => intro h; cases h; rfl
              | false =>
                  intro h
                  revert h
                  cases hB1 : (UInt8.ofNat (truncateBits .i8 bits).toNat == 1) with
                  | true => intro h; cases h; rfl
                  | false => intro h; cases h
  | unit =>
      cases lit with
      | scalar _ | rodataBytes _ | rodataRef _ _ _ _ => cases h
      | zeroSized => cases h; rfl
  | char =>
      cases lit with
      | zeroSized | rodataBytes _ | rodataRef _ _ _ _ => cases h
      | scalar bits =>
          dsimp only [evalConstLit] at h
          revert h
          cases hNe : (truncateBits .i32 bits != bits) with
          | true => intro h; cases h
          | false =>
              intro h
              revert h
              cases hUni : isUnicodeScalar bits.toNat with
              | false => intro h; cases h
              | true => intro h; cases h; rfl
  | ordering =>
      cases lit with
      | zeroSized | rodataBytes _ | rodataRef _ _ _ _ => cases h
      | scalar bits =>
          dsimp only [evalConstLit] at h
          revert h
          cases hNe : (truncateBits .i8 bits != bits) with
          | true => intro h; cases h
          | false =>
              intro h
              revert h
              cases hOrd : orderingOfTagBits bits.toNat with
              | none => intro h; cases h
              | some ord => intro h; cases h; rfl
  | enum ety =>
      cases lit with
      | rodataBytes _ | rodataRef _ _ _ _ => cases h
      | zeroSized =>
          dsimp only [evalConstLit] at h
          revert h
          cases hZst : isZstEnumTy ety with
          | false => intro h; cases h
          | true =>
              intro h
              cases h
              unfold isZstEnumTy at hZst
              revert hZst
              cases hTag : ety.tagRepr with
              | scalar _ _ => intro hZst; cases hZst
              | zeroSized =>
                  intro hZst
                  dsimp only at hZst
                  have hNonEmpty : (!ety.discriminants.isEmpty) = true := by
                    unfold enumAdmitted at hZst
                    exact bool_and_left (bool_and_left (bool_and_left
                      (bool_and_left hZst)))
                  dsimp only [checkVal, Val.ty?]
                  rw [hZst, nat_list_nonempty_zero_lt ety.discriminants hNonEmpty]
                  exact enumTy_beq_self ety
      | scalar bits =>
          dsimp only [evalConstLit] at h
          revert h
          cases hTag : ety.tagRepr with
          | zeroSized => intro h; cases h
          | scalar tagW tagS =>
              intro h
              dsimp only at h
              cases hBad : (!enumAdmitted ety || truncateBits tagW bits != bits) with
              | true => rw [ite_cond_true hBad] at h; cases h
              | false =>
                  rw [ite_cond_false hBad] at h
                  have hAdm : enumAdmitted ety = true :=
                    not_bool_eq_false (bool_or_eq_false_left hBad)
                  revert h
                  cases hFind : findDiscrVariant?
                      (tagBitsToDiscrBits tagW tagS ety.discrWidth bits)
                      ety.discriminants with
                  | none => intro h; cases h
                  | some idx =>
                      intro h
                      cases h
                      have hLt : idx < ety.discriminants.length :=
                        Nat.zero_add ety.discriminants.length ▸
                          findDiscrVariantAux_lt _ 0 ety.discriminants idx hFind
                      dsimp only [checkVal, Val.ty?]
                      rw [hAdm, Nat.blt_eq.mpr hLt]
                      exact enumTy_beq_self ety
  | never | tuple _ | ref _ _ | rawPtr _ _ | slice _ | str | rangeTo _ | rangeFrom _
  | array _ _ | unsupported | option _ | range _ | box _ | vec _
  | struct_ _ _ | recAdt _ _ | recSelf _ =>
      cases lit <;> cases h

theorem ErasureInternal.evalIntToIntCast_checkVal (v : Val) (castTy : MirTy) (res : Val)
    (h : evalIntToIntCast v castTy = .ok res) :
    checkVal res castTy = true := by
  unfold evalIntToIntCast at h
  revert h
  cases hBits : intLikeBits v with
  | none => intro h; cases h
  | some bits =>
      intro h
      cases castTy with
      | int w s =>
          cases h
          dsimp only [checkVal, Val.ty?]
          rw [ite_cond_true (scalarVal_wf_truncate w s (BitVec.ofNat 128 bits))]
          dsimp only [MirTy.beq]
          rw [intWidth_beq_self, beq_self_eq_true]
          rfl
      | char =>
          dsimp only at h
          cases hBle : Nat.ble bits 255 with
          | false => rw [ite_cond_false hBle] at h; cases h
          | true => rw [ite_cond_true hBle] at h; cases h; rfl
      | bool | unit | never | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | str | rangeTo _ | rangeFrom _
      | array _ _ | unsupported | option _ | range _ | box _ | vec _
      | struct_ _ _ | recAdt _ _ | recSelf _ => cases h

mutual
theorem toClosedMirTy?_isClosed :
    ∀ {ty : OpenMirTy} {mty : MirTy},
      OpenMirTy.toClosedMirTy? ty = some mty → OpenMirTy.isClosed ty = true
  | .bool, _, _ | .int _ _, _, _ | .unit, _, _ | .never, _, _
  | .char, _, _ | .ordering, _, _ | .enum _, _, _ => rfl
  | .slice _, _, h | .array _ _, _, h | .adt _ _, _, h
  | .param _, _, h | .assocProj _ _ _ _, _, h | .unsupported, _, h => by
      cases h
  | .ref _ p, _, h | .rawPtr _ p, _, h => by
      dsimp only [OpenMirTy.toClosedMirTy?] at h
      revert h
      cases hP : OpenMirTy.toClosedMirTy? p with
      | none => intro h; cases h
      | some _ =>
          intro h; dsimp only [OpenMirTy.isClosed]
          exact toClosedMirTy?_isClosed hP
  | .tuple fs, _, h => by
      dsimp only [OpenMirTy.toClosedMirTy?] at h
      revert h
      cases hFs : OpenMirTy.toClosedMirTyList? fs with
      | none => intro h; cases h
      | some _ => intro h; exact toClosedMirTyList?_isClosed hFs

theorem toClosedMirTyList?_isClosed :
      ∀ {fs : List OpenMirTy} {cs : List MirTy},
        OpenMirTy.toClosedMirTyList? fs = some cs →
        OpenMirTy.isClosedList fs = true
    | [], _, _ => rfl
    | x :: xs, cs, h => by
        dsimp only [OpenMirTy.toClosedMirTyList?] at h
        revert h
        cases hx : OpenMirTy.toClosedMirTy? x with
        | none => intro h; cases h
        | some cx =>
            intro h
            revert h
            cases hxs : OpenMirTy.toClosedMirTyList? xs with
            | none => intro h; cases h
            | some cxs =>
                intro h; exact bool_and_eq_true (toClosedMirTy?_isClosed hx)
                  (toClosedMirTyList?_isClosed hxs)
end

theorem toClosedMirTy?_substAndNormalize_eq (reg : TraitRegistry)
    (σ : List OpenMirTy) {ty : OpenMirTy} {mty : MirTy}
    (h : OpenMirTy.toClosedMirTy? ty = some mty) :
    OpenMirTy.substAndNormalize reg normFuel σ ty = ty := by
  have hc := toClosedMirTy?_isClosed h
  unfold OpenMirTy.substAndNormalize
  rw [openMirTy_subst_isClosed σ ty hc,
    normalizeOpenTy_isClosed reg normFuel ty hc]

theorem toClosedMirTy?_eraseOpenTy {ty : OpenMirTy} {mty : MirTy}
    (h : OpenMirTy.toClosedMirTy? ty = some mty) :
    eraseOpenTy ty = mty := by
  unfold eraseOpenTy
  rw [h]

theorem toClosedMirTy?_erase_subst (reg : TraitRegistry) (σ : List OpenMirTy)
    {ty : OpenMirTy} {mty : MirTy}
    (h : OpenMirTy.toClosedMirTy? ty = some mty) :
    eraseOpenTy (OpenMirTy.substAndNormalize reg normFuel σ ty) = mty := by
  rw [toClosedMirTy?_substAndNormalize_eq reg σ h]
  exact toClosedMirTy?_eraseOpenTy h

private theorem toDay1List?_map_eraseOpenTy (reg : TraitRegistry)
    (σ : List OpenMirTy) :
    ∀ {tys : List OpenMirTy} {mtys : List MirTy},
      OpenMirTy.toClosedMirTyList? tys = some mtys →
      List.map eraseOpenTy
          (List.map (OpenMirTy.substAndNormalize reg normFuel σ) tys) =
        mtys
  | [], mtys, h => by cases h; rfl
  | x :: xs, mtys, h => by
      dsimp only [OpenMirTy.toClosedMirTyList?] at h
      revert h
      cases hx : OpenMirTy.toClosedMirTy? x with
      | none => intro h; cases h
      | some cx =>
          intro h
          revert h
          cases hxs : OpenMirTy.toClosedMirTyList? xs with
          | none => intro h; cases h
          | some cxs =>
              intro h
              cases h
              dsimp only [List.map]
              rw [toClosedMirTy?_erase_subst reg σ hx,
                toDay1List?_map_eraseOpenTy reg σ hxs]

private theorem toDay1?_erase_projElem (reg : TraitRegistry)
    (σ : List OpenMirTy) {e : OpenProjectionElem} {de : ProjectionElem}
    (h : OpenProjectionElem.toDay1? e = some de) :
    eraseOpenProjectionElem (OpenProjectionElem.subst reg normFuel σ e) = de := by
  cases e with
  | deref => cases h; rfl
  | unsupported => cases h; rfl
  | field idx ty =>
      dsimp only [OpenProjectionElem.toDay1?] at h
      revert h
      cases hTy : OpenMirTy.toClosedMirTy? ty with
      | none => intro h; cases h
      | some mty =>
          intro h
          cases h
          dsimp only [OpenProjectionElem.subst, eraseOpenProjectionElem]
          rw [toClosedMirTy?_erase_subst reg σ hTy]

private theorem toDay1List?_erase_projElem (reg : TraitRegistry)
    (σ : List OpenMirTy) :
    ∀ {es : List OpenProjectionElem} {des : List ProjectionElem},
      OpenProjectionElem.toDay1List? es = some des →
      List.map eraseOpenProjectionElem
          (List.map (OpenProjectionElem.subst reg normFuel σ) es) =
        des
  | [], des, h => by cases h; rfl
  | e :: es, des, h => by
      dsimp only [OpenProjectionElem.toDay1List?] at h
      revert h
      cases he : OpenProjectionElem.toDay1? e with
      | none => intro h; cases h
      | some de =>
          intro h
          revert h
          cases hes : OpenProjectionElem.toDay1List? es with
          | none => intro h; cases h
          | some ds =>
              intro h
              cases h
              dsimp only [List.map]
              rw [toDay1?_erase_projElem reg σ he,
                toDay1List?_erase_projElem reg σ hes]

private theorem toDay1?_erase_place (reg : TraitRegistry)
    (σ : List OpenMirTy) {p : OpenPlace} {dp : Place}
    (h : OpenPlace.toDay1? p = some dp) :
    eraseOpenPlace (OpenPlace.subst reg normFuel σ p) = dp := by
  dsimp only [OpenPlace.toDay1?] at h
  revert h
  cases hPs : OpenProjectionElem.toDay1List? p.projection with
  | none => intro h; cases h
  | some ps =>
      intro h
      cases h
      dsimp only [OpenPlace.subst, eraseOpenPlace]
      rw [toDay1List?_erase_projElem reg σ hPs]

private theorem toDay1?_erase_operand (reg : TraitRegistry)
    (σ : List OpenMirTy) {op : OpenOperand} {dop : Operand}
    (h : OpenOperand.toDay1? op = some dop) :
    eraseOpenOperand (OpenOperand.subst reg normFuel σ op) = dop := by
  cases op with
  | copy p =>
      dsimp only [OpenOperand.toDay1?] at h
      revert h
      cases hp : OpenPlace.toDay1? p with
      | none => intro h; cases h
      | some dp =>
          intro h; cases h
          exact congrArg Operand.copy (toDay1?_erase_place reg σ hp)
  | move p =>
      dsimp only [OpenOperand.toDay1?] at h
      revert h
      cases hp : OpenPlace.toDay1? p with
      | none => intro h; cases h
      | some dp =>
          intro h; cases h
          exact congrArg Operand.move (toDay1?_erase_place reg σ hp)
  | constant c =>
      dsimp only [OpenOperand.toDay1?] at h
      revert h
      cases hTy : OpenMirTy.toClosedMirTy? c.ty with
      | none => intro h; cases h
      | some mty =>
          intro h; cases h
          dsimp only [OpenOperand.subst, eraseOpenOperand]
          rw [toClosedMirTy?_erase_subst reg σ hTy]

private theorem toDay1List?_erase_operand (reg : TraitRegistry)
    (σ : List OpenMirTy) :
    ∀ {ops : List OpenOperand} {dops : List Operand},
      OpenOperand.toDay1List? ops = some dops →
      List.map eraseOpenOperand
          (List.map (OpenOperand.subst reg normFuel σ) ops) =
        dops
  | [], dops, h => by cases h; rfl
  | x :: xs, dops, h => by
      dsimp only [OpenOperand.toDay1List?] at h
      revert h
      cases hx : OpenOperand.toDay1? x with
      | none => intro h; cases h
      | some dx =>
          intro h
          revert h
          cases hxs : OpenOperand.toDay1List? xs with
          | none => intro h; cases h
          | some dxs =>
              intro h; cases h
              dsimp only [List.map]
              rw [toDay1?_erase_operand reg σ hx,
                toDay1List?_erase_operand reg σ hxs]

private theorem toDay1?_erase_rvalue (reg : TraitRegistry)
    (σ : List OpenMirTy) {rv : OpenRvalue} {drv : Rvalue}
    (h : OpenRvalue.toDay1? rv = some drv) :
    eraseOpenRvalue (OpenRvalue.subst reg normFuel σ rv) = drv := by
  cases rv with
  | use op =>
      dsimp only [OpenRvalue.toDay1?] at h
      revert h
      cases hop : OpenOperand.toDay1? op with
      | none => intro h; cases h
      | some dop =>
          intro h; cases h
          exact congrArg Rvalue.use (toDay1?_erase_operand reg σ hop)
  | binaryOp op l r =>
      dsimp only [OpenRvalue.toDay1?] at h
      revert h
      cases hl : OpenOperand.toDay1? l with
      | none => intro h; cases h
      | some dl =>
          intro h
          revert h
          cases hr : OpenOperand.toDay1? r with
          | none => intro h; cases h
          | some dr =>
              intro h; cases h
              dsimp only [OpenRvalue.subst, eraseOpenRvalue]
              rw [toDay1?_erase_operand reg σ hl,
                toDay1?_erase_operand reg σ hr]
  | unaryOp op opnd =>
      dsimp only [OpenRvalue.toDay1?] at h
      revert h
      cases hop : OpenOperand.toDay1? opnd with
      | none => intro h; cases h
      | some dop =>
          intro h; cases h
          exact congrArg (Rvalue.unaryOp op) (toDay1?_erase_operand reg σ hop)
  | cast k opnd ty =>
      dsimp only [OpenRvalue.toDay1?] at h
      revert h
      cases hop : OpenOperand.toDay1? opnd with
      | none => intro h; cases h
      | some dop =>
          intro h
          revert h
          cases hTy : OpenMirTy.toClosedMirTy? ty with
          | none => intro h; cases h
          | some mty =>
              intro h; cases h
              dsimp only [OpenRvalue.subst, eraseOpenRvalue]
              rw [toDay1?_erase_operand reg σ hop,
                toClosedMirTy?_erase_subst reg σ hTy]
  | discriminant p =>
      dsimp only [OpenRvalue.toDay1?] at h
      revert h
      cases hp : OpenPlace.toDay1? p with
      | none => intro h; cases h
      | some dp =>
          intro h; cases h
          exact congrArg Rvalue.discriminant (toDay1?_erase_place reg σ hp)
  | ref m p =>
      dsimp only [OpenRvalue.toDay1?] at h
      revert h
      cases hp : OpenPlace.toDay1? p with
      | none => intro h; cases h
      | some dp =>
          intro h; cases h
          exact congrArg (Rvalue.ref m) (toDay1?_erase_place reg σ hp)
  | addressOf m p =>
      dsimp only [OpenRvalue.toDay1?] at h
      revert h
      cases hp : OpenPlace.toDay1? p with
      | none => intro h; cases h
      | some dp =>
          intro h; cases h
          exact congrArg (Rvalue.addressOf m) (toDay1?_erase_place reg σ hp)
  | aggregateTuple fs =>
      dsimp only [OpenRvalue.toDay1?] at h
      revert h
      cases hfs : OpenOperand.toDay1List? fs with
      | none => intro h; cases h
      | some dfs =>
          intro h; cases h
          exact congrArg Rvalue.aggregateTuple
            (toDay1List?_erase_operand reg σ hfs)
  | unsupported => cases h; rfl

private theorem toDay1?_erase_stmt (reg : TraitRegistry) (σ : List OpenMirTy)
    {st : OpenStatementKind} {dst : StatementKind}
    (h : OpenStatementKind.toDay1? st = some dst) :
    eraseOpenStatementKind (OpenStatementKind.subst reg normFuel σ st) =
      dst := by
  cases st with
  | storageLive l => cases h; rfl
  | storageDead l => cases h; rfl
  | nop => cases h; rfl
  | unsupported => cases h; rfl
  | assign p rv =>
      dsimp only [OpenStatementKind.toDay1?] at h
      revert h
      cases hp : OpenPlace.toDay1? p with
      | none => intro h; cases h
      | some dp =>
          intro h
          revert h
          cases hrv : OpenRvalue.toDay1? rv with
          | none => intro h; cases h
          | some drv =>
              intro h; cases h
              dsimp only [OpenStatementKind.subst, eraseOpenStatementKind]
              rw [toDay1?_erase_place reg σ hp,
                toDay1?_erase_rvalue reg σ hrv]

private theorem toDay1List?_erase_stmt (reg : TraitRegistry)
    (σ : List OpenMirTy) :
    ∀ {sts : List OpenStatementKind} {dsts : List StatementKind},
      OpenStatementKind.toDay1List? sts = some dsts →
      List.map eraseOpenStatementKind
          (List.map (OpenStatementKind.subst reg normFuel σ) sts) =
        dsts
  | [], dsts, h => by cases h; rfl
  | s :: ss, dsts, h => by
      dsimp only [OpenStatementKind.toDay1List?] at h
      revert h
      cases hs : OpenStatementKind.toDay1? s with
      | none => intro h; cases h
      | some ds =>
          intro h
          revert h
          cases hss : OpenStatementKind.toDay1List? ss with
          | none => intro h; cases h
          | some dss =>
              intro h; cases h
              dsimp only [List.map]
              rw [toDay1?_erase_stmt reg σ hs,
                toDay1List?_erase_stmt reg σ hss]

private theorem toDay1?_erase_term (reg : TraitRegistry) (σ : List OpenMirTy)
    {tm : OpenTerminatorKind} {dtm : TerminatorKind}
    (h : OpenTerminatorKind.toDay1? tm = some dtm) :
    eraseOpenTerminatorKind (OpenTerminatorKind.subst reg normFuel σ tm) =
      dtm := by
  cases tm with
  | goto t => cases h; rfl
  | return_ => cases h; rfl
  | unreachable => cases h; rfl
  | unwindResume => cases h; rfl
  | unsupported => cases h; rfl
  | traitCall _ _ _ _ _ _ _ _ => cases h
  | switchInt d tgts =>
      dsimp only [OpenTerminatorKind.toDay1?] at h
      revert h
      cases hd : OpenOperand.toDay1? d with
      | none => intro h; cases h
      | some dd =>
          intro h; cases h
          dsimp only [OpenTerminatorKind.subst, eraseOpenTerminatorKind]
          rw [toDay1?_erase_operand reg σ hd]
  | assert cond exp msg tgt uw =>
      dsimp only [OpenTerminatorKind.toDay1?] at h
      revert h
      cases hc : OpenOperand.toDay1? cond with
      | none => intro h; cases h
      | some dc =>
          intro h; cases h
          dsimp only [OpenTerminatorKind.subst, eraseOpenTerminatorKind]
          rw [toDay1?_erase_operand reg σ hc]
  | call _ _ _ _ _ _ =>
      dsimp only [OpenTerminatorKind.toDay1?] at h
      cases h

private theorem toDay1?_erase_bb (reg : TraitRegistry) (σ : List OpenMirTy)
    {bb : OpenBasicBlock} {dbb : BasicBlock}
    (h : OpenBasicBlock.toDay1? bb = some dbb) :
    eraseOpenBasicBlock (OpenBasicBlock.subst reg normFuel σ bb) = dbb := by
  dsimp only [OpenBasicBlock.toDay1?] at h
  revert h
  cases hs : OpenStatementKind.toDay1List? bb.statements with
  | none => intro h; cases h
  | some dsts =>
      intro h
      revert h
      cases ht : OpenTerminatorKind.toDay1? bb.terminator with
      | none => intro h; cases h
      | some dtm =>
          intro h; cases h
          dsimp only [OpenBasicBlock.subst, eraseOpenBasicBlock]
          rw [toDay1List?_erase_stmt reg σ hs, toDay1?_erase_term reg σ ht]

private theorem toDay1List?_erase_bb (reg : TraitRegistry) (σ : List OpenMirTy) :
    ∀ {bbs : List OpenBasicBlock} {dbbs : List BasicBlock},
      OpenBasicBlock.toDay1List? bbs = some dbbs →
      List.map eraseOpenBasicBlock
          (List.map (OpenBasicBlock.subst reg normFuel σ) bbs) =
        dbbs
  | [], dbbs, h => by cases h; rfl
  | b :: bs, dbbs, h => by
      dsimp only [OpenBasicBlock.toDay1List?] at h
      revert h
      cases hb : OpenBasicBlock.toDay1? b with
      | none => intro h; cases h
      | some db =>
          intro h
          revert h
          cases hbs : OpenBasicBlock.toDay1List? bs with
          | none => intro h; cases h
          | some dbs =>
              intro h; cases h
              dsimp only [List.map]
              rw [toDay1?_erase_bb reg σ hb, toDay1List?_erase_bb reg σ hbs]

theorem day1OfBodySome_eq (reg : TraitRegistry) (σ : List OpenMirTy)
    {ob : OpenBody} {db : Body} (h : OpenBody.toDay1? ob = some db) :
    eraseOpenBody reg σ ob = db := by
  dsimp only [OpenBody.toDay1?] at h
  revert h
  cases hLoc : OpenMirTy.toClosedMirTyList? ob.locals with
  | none => intro h; cases h
  | some dLoc =>
      intro h
      revert h
      cases hBbs : OpenBasicBlock.toDay1List? ob.basicBlocks with
      | none => intro h; cases h
      | some dBbs =>
          intro h; cases h
          dsimp only [eraseOpenBody, OpenBody.subst]
          rw [toDay1List?_map_eraseOpenTy reg σ hLoc,
            toDay1List?_erase_bb reg σ hBbs]

private theorem toDay1List?_erase_bodies (reg : TraitRegistry)
    (σ : List OpenMirTy) :
    ∀ {obs : List OpenBody} {dbs : List Body},
      OpenProgram.toDay1List? obs = some dbs →
      List.map (eraseOpenBody reg σ) obs = dbs
  | [], dbs, h => by cases h; rfl
  | b :: bs, dbs, h => by
      dsimp only [OpenProgram.toDay1List?] at h
      revert h
      cases hb : OpenBody.toDay1? b with
      | none => intro h; cases h
      | some db =>
          intro h
          revert h
          cases hbs : OpenProgram.toDay1List? bs with
          | none => intro h; cases h
          | some dbs' =>
              intro h; cases h
              dsimp only [List.map]
              rw [day1OfBodySome_eq reg σ hb,
                toDay1List?_erase_bodies reg σ hbs]

theorem day1OfProgSome_eq (prog : OpenProgram) (σ : List OpenMirTy)
    (defId : DefId) {day1P : Program}
    (h : OpenProgram.toDay1? (entryOpenProgForBody prog defId) = some day1P) :
    day1P = entryProgForBody (eraseOpenProgram σ prog) defId := by
  dsimp only [OpenProgram.toDay1?, entryOpenProgForBody] at h
  revert h
  cases hBs : OpenProgram.toDay1List? prog.bodies with
  | none => intro h; cases h
  | some dbs =>
      intro h; cases h
      dsimp only [entryProgForBody, eraseOpenProgram]
      rw [toDay1List?_erase_bodies prog.traitRegistry σ hBs]

private theorem toDay1List?_getElem? :
    ∀ {obs : List OpenBody} {dbs : List Body} {i : Nat} {ob : OpenBody},
      OpenProgram.toDay1List? obs = some dbs →
      openListGet? obs i = some ob →
      ∃ db : Body,
        Trusted.MirSemantics.getElem? dbs i = some db ∧
        OpenBody.toDay1? ob = some db
  | [], _, _, _, _, hGet => by cases hGet
  | b :: bs, dbs, i, ob, hList, hGet => by
      dsimp only [OpenProgram.toDay1List?] at hList
      revert hList
      cases hb : OpenBody.toDay1? b with
      | none => intro hList; cases hList
      | some db =>
          intro hList
          revert hList
          cases hbs : OpenProgram.toDay1List? bs with
          | none => intro hList; cases hList
          | some dbs' =>
              intro hList; cases hList
              cases i with
              | zero =>
                  cases hGet
                  exact ⟨db, rfl, hb⟩
              | succ j =>
                  dsimp only [Trusted.MirSemantics.getElem?]
                  exact toDay1List?_getElem? hbs hGet

private theorem openBodyToDay1_noTraitCall {ob : OpenBody} {db : Body}
    (h : OpenBody.toDay1? ob = some db) {bIdx : Nat} {bb : OpenBasicBlock}
    (hBb : openListGet? ob.basicBlocks bIdx = some bb) :
    match bb.terminator with
    | .traitCall _ _ _ _ _ _ _ _ => False
    | _ => True := by
  dsimp only [OpenBody.toDay1?] at h
  revert h
  cases hLoc : OpenMirTy.toClosedMirTyList? ob.locals with
  | none => intro h; cases h
  | some dLoc =>
      intro h
      revert h
      cases hBbs : OpenBasicBlock.toDay1List? ob.basicBlocks with
      | none => intro h; cases h
      | some dBbs =>
          intro h
          have hAux : ∀ {bbs : List OpenBasicBlock} {dbbs : List BasicBlock}
              {k : Nat} {b : OpenBasicBlock},
              OpenBasicBlock.toDay1List? bbs = some dbbs →
              openListGet? bbs k = some b →
              ∃ dtm : TerminatorKind,
                OpenTerminatorKind.toDay1? b.terminator = some dtm := by
            intro bbs
            induction bbs with
            | nil => intro _ _ _ _ hG; cases hG
            | cons x xs ih =>
                intro dbbs k b hL hG
                dsimp only [OpenBasicBlock.toDay1List?] at hL
                revert hL
                cases hx : OpenBasicBlock.toDay1? x with
                | none => intro hL; cases hL
                | some dx =>
                    intro hL
                    revert hL
                    cases hxs : OpenBasicBlock.toDay1List? xs with
                    | none => intro hL; cases hL
                    | some dxs =>
                        intro hL; cases hL
                        cases k with
                        | zero =>
                            cases hG
                            dsimp only [OpenBasicBlock.toDay1?] at hx
                            cases hs' : OpenStatementKind.toDay1List?
                                x.statements with
                            | none => rw [hs'] at hx; cases hx
                            | some _ =>
                                rw [hs'] at hx
                                cases ht' : OpenTerminatorKind.toDay1?
                                    x.terminator with
                                | none => rw [ht'] at hx; cases hx
                                | some dtm => exact ⟨dtm, rfl⟩
                        | succ j => exact ih hxs hG
          let ⟨dtm, hTm⟩ := hAux hBbs hBb
          cases hTm' : bb.terminator with
          | traitCall _ _ _ _ _ _ _ _ =>
              rw [hTm'] at hTm; cases hTm
          | goto _ | switchInt _ _ | return_ | unreachable
          | unwindResume | assert _ _ _ _ _ | call _ _ _ _ _ _
          | unsupported => exact True.intro

private theorem openState_toState_ofState (s : State) :
    OpenState.toState (OpenState.ofState s) = s := by
  cases s with
  | mk frames callerMem mem =>
      dsimp only [OpenState.ofState, OpenState.toState]
      have hFrames :
          List.map OpenFrameState.toFrameState
              (List.map OpenFrameState.ofFrameState frames) = frames := by
        induction frames with
        | nil => rfl
        | cons f fs ih =>
            dsimp only [List.map]
            have hf : OpenFrameState.toFrameState
                (OpenFrameState.ofFrameState f) = f := by
              cases f; rfl
            rw [hf, ih]
      rw [hFrames]

/-- In a call-free program, Day-1 `evalStep` keeps a single frame with no
pinned `sysrootOp?` in that shape. -/
private theorem evalStep_singleFrame (p : Program) (s s' : State)
    (hSingle : ∃ f : FrameState, s.frames = [f] ∧ f.sysrootOp? = none)
    (hAll : p.bodies.all (fun b => !bodyHasAnyCall b) = true)
    (hEv : evalStep p 0 s = .step s') :
    ∃ f' : FrameState, s'.frames = [f'] ∧ f'.sysrootOp? = none := by
  let ⟨f, hFs, hSys⟩ := hSingle
  cases s with
  | mk frames cm mem =>
      dsimp only at hFs
      subst hFs
      let ⟨df', hNext, _, hSys'⟩ := evalStep_single_preserves_defId p f mem cm
        s' (activeFrameBody_noCall p f hAll) hEv
      exact ⟨df', hNext, hSys'.trans hSys⟩

private theorem openStep_day1Some_iff (prog : OpenProgram) (env : OpenExecEnv)
    (wcs : List WhereClause) (day1P : Program)
    (hDay1 : OpenProgram.toDay1? prog = some day1P)
    (s : State)
    (hSingle : ∃ f : FrameState, s.frames = [f] ∧ f.sysrootOp? = none)
    (res : StepResult State TerminalOut) :
    OpenStep prog env wcs (OpenState.ofState s) (liftStepResult res) ↔
      evalStep day1P 0 s = res := by
  let ⟨f, hFs, hSys⟩ := hSingle
  have hDet : openEvalDetStep prog env (OpenState.ofState s) =
      liftStepResult (evalStep day1P 0 s) := by
    unfold openEvalDetStep openEvalDetStepAux
    have hOF : (OpenState.ofState s).frames =
        [OpenFrameState.ofFrameState f] := by
      dsimp only [OpenState.ofState]
      rw [hFs]
      rfl
    rw [hDay1, hOF]
    dsimp only
    rw [openState_toState_ofState s]
  dsimp only [OpenState.ofState] at hDet
  rw [hFs] at hDet
  dsimp only [List.map, OpenFrameState.ofFrameState] at hDet
  have hOfInj : ∀ {s₁ s₂ : State},
      OpenState.ofState s₁ = OpenState.ofState s₂ → s₁ = s₂ := by
    intro s₁ s₂ hEq
    have hT := congrArg OpenState.toState hEq
    rw [openState_toState_ofState, openState_toState_ofState] at hT
    exact hT
  have hDetEq : ∀ r, (liftStepResult res = liftStepResult r ↔ res = r) := by
    intro r
    cases res <;> cases r <;> constructor <;> intro h
    · exact congrArg StepResult.step (hOfInj (StepResult.step.inj h))
    · rw [h]
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · exact congrArg StepResult.done (StepResult.done.inj h)
    · rw [h]
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · exact congrArg StepResult.fault (StepResult.fault.inj h)
    · rw [h]
  have hFrames : OpenStep prog env wcs (OpenState.ofState s)
      (liftStepResult res) ↔
      liftStepResult res = liftStepResult (evalStep day1P 0 s) := by
    unfold OpenStep OpenStepOnFrames OpenState.ofState
    rw [hFs]
    dsimp only [List.map, OpenFrameState.ofFrameState, OpenStepOnBodyOpt]
    cases hGet : openListGet? prog.bodies f.defId with
    | none =>
        dsimp only [OpenProgram.toDay1?] at hDay1
        revert hDay1
        cases hBs : OpenProgram.toDay1List? prog.bodies with
        | none => intro hDay1; cases hDay1
        | some dbs =>
            intro hDay1; cases hDay1
            have hNone : Trusted.MirSemantics.getElem? dbs f.defId = none := by
              have hAux : ∀ {obs : List OpenBody} {dbs' : List Body} {k : Nat},
                  OpenProgram.toDay1List? obs = some dbs' →
                  openListGet? obs k = none →
                  Trusted.MirSemantics.getElem? dbs' k = none := by
                intro obs
                induction obs with
                | nil => intro dbs' k hL _; cases hL; cases k <;> rfl
                | cons x xs ih =>
                    intro dbs' k hL hG
                    dsimp only [OpenProgram.toDay1List?] at hL
                    revert hL
                    cases hx : OpenBody.toDay1? x with
                    | none => intro hL; cases hL
                    | some dx =>
                        intro hL
                        revert hL
                        cases hxs : OpenProgram.toDay1List? xs with
                        | none => intro hL; cases hL
                        | some dxs =>
                            intro hL; cases hL
                            cases k with
                            | zero => cases hG
                            | succ j =>
                                dsimp only [Trusted.MirSemantics.getElem?]
                                exact ih hxs hG
              exact hAux hBs hGet
            have hEvNone : evalStep
                ({ bodies := dbs
                 , entryDefId := prog.entryDefId
                 , pointerWidthBits := prog.pointerWidthBits
                 , mirProfileVersion := prog.mirProfileVersion
                 , scope := prog.scope } : Program)
                0 s = .fault .unsupported := by
              unfold evalStep
              rw [hFs]
              dsimp only [activeFrameBody]
              rw [hSys]
              dsimp only
              rw [hNone]
            rw [hEvNone]
            rfl
    | some ob =>
        dsimp only [OpenStepOnBlockOpt]
        cases hBb : openListGet? ob.basicBlocks f.blockIdx with
        | none =>
            dsimp only [OpenProgram.toDay1?] at hDay1
            revert hDay1
            cases hBs : OpenProgram.toDay1List? prog.bodies with
            | none => intro hDay1; cases hDay1
            | some dbs =>
                intro hDay1; cases hDay1
                let ⟨db, hGetD, hObD⟩ := toDay1List?_getElem? hBs hGet
                have hBbNone :
                    Trusted.MirSemantics.getElem? db.basicBlocks f.blockIdx =
                      none := by
                  dsimp only [OpenBody.toDay1?] at hObD
                  revert hObD
                  cases hLoc : OpenMirTy.toClosedMirTyList? ob.locals with
                  | none => intro hObD; cases hObD
                  | some _ =>
                      intro hObD
                      revert hObD
                      cases hBbs : OpenBasicBlock.toDay1List? ob.basicBlocks with
                      | none => intro hObD; cases hObD
                      | some dbbs =>
                          intro hObD; cases hObD
                          have hAux : ∀ {bs : List OpenBasicBlock}
                              {dbs' : List BasicBlock} {k : Nat},
                              OpenBasicBlock.toDay1List? bs = some dbs' →
                              openListGet? bs k = none →
                              Trusted.MirSemantics.getElem? dbs' k = none := by
                            intro bs
                            induction bs with
                            | nil =>
                                intro dbs' k hL _
                                cases hL; cases k <;> rfl
                            | cons x xs ih =>
                                intro dbs' k hL hG
                                dsimp only [OpenBasicBlock.toDay1List?] at hL
                                revert hL
                                cases hx : OpenBasicBlock.toDay1? x with
                                | none => intro hL; cases hL
                                | some dx =>
                                    intro hL
                                    revert hL
                                    cases hxs : OpenBasicBlock.toDay1List? xs with
                                    | none => intro hL; cases hL
                                    | some dxs =>
                                        intro hL; cases hL
                                        cases k with
                                        | zero => cases hG
                                        | succ j =>
                                            dsimp only [Trusted.MirSemantics.getElem?]
                                            exact ih hxs hG
                          exact hAux hBbs hBb
                have hEvNone : evalStep
                    ({ bodies := dbs
                     , entryDefId := prog.entryDefId
                     , pointerWidthBits := prog.pointerWidthBits
                     , mirProfileVersion := prog.mirProfileVersion
                     , scope := prog.scope } : Program)
                    0 s = .fault .unsupported := by
                  unfold evalStep
                  rw [hFs]
                  dsimp only [activeFrameBody]
                  rw [hSys]
                  dsimp only
                  rw [hGetD]
                  dsimp only
                  rw [hBbNone]
                rw [hEvNone]
                rfl
        | some bb =>
            dsimp only [OpenStepOnStmtEnd]
            cases hEnd : Nat.beq f.stmtIdx bb.statements.length with
            | false => dsimp only; rw [hDet]
            | true =>
                dsimp only
                dsimp only [OpenProgram.toDay1?] at hDay1
                revert hDay1
                cases hBs : OpenProgram.toDay1List? prog.bodies with
                | none => intro hDay1; cases hDay1
                | some _ =>
                    intro hDay1; cases hDay1
                    let ⟨_, _, hObD⟩ := toDay1List?_getElem? hBs hGet
                    have hNoT := openBodyToDay1_noTraitCall hObD hBb
                    revert hNoT
                    cases hTm : bb.terminator with
                    | traitCall _ _ _ _ _ _ _ _ => intro hNoT; cases hNoT
                    | goto _ | switchInt _ _ | return_ | unreachable
                    | unwindResume | assert _ _ _ _ _
                    | call _ _ _ _ _ _ | unsupported =>
                        intro hNoT; dsimp only [OpenStepOnTerm]
                        rw [hDet]
  exact ⟨fun h => ((hDetEq (evalStep day1P 0 s)).mp (hFrames.mp h)).symm,
    fun h => hFrames.mpr ((hDetEq (evalStep day1P 0 s)).mpr h.symm)⟩

theorem ErasureInternal.openReaches_snoc (prog : OpenProgram) (env : OpenExecEnv)
    (wcs : List WhereClause) {s₁ s₂ s₃ : OpenState}
    (hR : OpenReaches prog env wcs s₁ s₂)
    (hS : OpenStep prog env wcs s₂ (.step s₃)) :
    OpenReaches prog env wcs s₁ s₃ := by
  induction hR with
  | refl _ => exact .step hS (.refl _)
  | step hFirst _ ih => exact .step hFirst (ih hS)

theorem ErasureInternal.openWellFormed_day1Some_to_wellFormed (prog : OpenProgram)
    (env : OpenExecEnv) (wcs : List WhereClause) (q : Query) (day1P : Program)
    (hDay1 : OpenProgram.toDay1? prog = some day1P)
    (hOWf : OpenWellFormed prog env wcs q) :
    WellFormed day1P q := by
  have hInitEq : openInitState prog env q =
      match initState day1P q with
      | .ok s => .ok (OpenState.ofState s)
      | .error k => .error k := by
    unfold openInitState openInitStateAux
    rw [hDay1]
    rfl
  have hAll := toDay1?_noCall prog day1P hDay1
  have hLiftReach : ∀ {s₀ s : State},
      (∃ f : FrameState, s₀.frames = [f] ∧ f.sysrootOp? = none) →
      Reaches day1P s₀ s →
      OpenReaches prog env wcs (OpenState.ofState s₀) (OpenState.ofState s) ∧
        (∃ f : FrameState, s.frames = [f] ∧ f.sysrootOp? = none) := by
    intro s₀ s hF0 hReach
    induction hReach with
    | refl => exact ⟨.refl _, hF0⟩
    | tail _ hStep ih =>
        let ⟨_, _, hEv⟩ := hStep
        let ⟨hOR, hFs1⟩ := ih
        exact ⟨openReaches_snoc prog env wcs hOR
            ((openStep_day1Some_iff prog env wcs day1P hDay1 _ hFs1
              (.step _)).mpr hEv),
          evalStep_singleFrame day1P _ _ hFs1 hAll hEv⟩
  have hInitSingle : ∀ {s₀ : State},
      initState day1P q = .ok s₀ →
        ∃ f : FrameState, s₀.frames = [f] ∧ f.sysrootOp? = none := by
    intro s₀ hI
    unfold initState at hI
    cases hHdr : (!Nat.beq day1P.pointerWidthBits 64 ||
        !Nat.beq day1P.mirProfileVersion 1) with
    | true => rw [ite_cond_true hHdr] at hI; cases hI
    | false =>
        rw [ite_cond_false hHdr] at hI
        cases hCm : (!q.callerMem.allocations.isEmpty) with
        | true => rw [ite_cond_true hCm] at hI; cases hI
        | false =>
            rw [ite_cond_false hCm] at hI
            dsimp only at hI
            revert hI
            cases hB : Trusted.MirSemantics.getElem? day1P.bodies
                day1P.entryDefId with
            | none => intro hI; cases hI
            | some body =>
                intro hI
                dsimp only at hI
                cases hE : body.basicBlocks.isEmpty with
                | true => rw [hE] at hI; cases hI
                | false =>
                    rw [ite_cond_false hE] at hI
                    cases hArg : (!Nat.blt body.argumentCount
                        body.locals.length) with
                    | true => rw [ite_cond_true hArg] at hI; cases hI
                    | false =>
                        rw [ite_cond_false hArg] at hI
                        cases hSto : (!storageAnnotationsInBounds body) with
                        | true => rw [ite_cond_true hSto] at hI; cases hI
                        | false =>
                            rw [ite_cond_false hSto] at hI
                            cases hDis : (!discriminantTypesValid body) with
                            | true => rw [ite_cond_true hDis] at hI; cases hI
                            | false =>
                                rw [ite_cond_false hDis] at hI
                                cases hCas : (!castTypesValid body) with
                                | true => rw [ite_cond_true hCas] at hI; cases hI
                                | false =>
                                    rw [ite_cond_false hCas] at hI
                                    cases hAct : (!assertConditionTypesValid body) with
                                    | true => rw [ite_cond_true hAct] at hI; cases hI
                                    | false =>
                                        rw [ite_cond_false hAct] at hI
                                        cases hSup : (!body.locals.all
                                            isSupportedScalarOrUnitTy) with
                                        | true =>
                                            rw [ite_cond_true hSup] at hI; cases hI
                                        | false =>
                                            rw [ite_cond_false hSup] at hI
                                            have hI := (ite_err_ok hI).2
                                            have hI := (ite_err_ok hI).2
                                            cases hChk : (!checkArgsMatch q.args
                                                ((body.locals.drop 1).take
                                                  body.argumentCount)) with
                                            | true =>
                                                rw [ite_cond_true hChk] at hI
                                                cases hI
                                            | false =>
                                                rw [ite_cond_false hChk] at hI
                                                cases hI
                                                exact ⟨_, rfl, rfl⟩
  constructor
  · let ⟨os₀, hOInit, _⟩ := hOWf.1
    rw [hInitEq] at hOInit
    revert hOInit
    cases hDInit : initState day1P q with
    | error k => intro hOInit; cases hOInit
    | ok s₀ => intro hOInit; exact ⟨s₀, rfl, fun _ _ => ⟨0, rfl⟩⟩
  · intro k hFault
    unfold ReachesResult at hFault
    revert hFault
    cases hDInit : initState day1P q with
    | error k' =>
        intro hFault; let ⟨os₀, hOInit, _⟩ := hOWf.1
        rw [hInitEq, hDInit] at hOInit
        cases hOInit
    | ok s₀ =>
        intro hFault
        let ⟨s, hReach, _, _, hEv⟩ := hFault
        have hOInit : openInitState prog env q = .ok (OpenState.ofState s₀) := by
          rw [hInitEq, hDInit]
        let ⟨hOReach, hFsS⟩ := hLiftReach (hInitSingle hDInit) hReach
        have hOStep :=
          (openStep_day1Some_iff prog env wcs day1P hDay1 s hFsS
            (.fault k)).mpr hEv
        exact hOWf.2 (OpenState.ofState s₀) hOInit (OpenState.ofState s) k hOReach
          hOStep

private theorem checkScalarRoles_intRoles (sv : ScalarVal) (w : IntWidth)
    (hWf : sv.wf = true) (hW : sv.width = w) :
    checkScalarRoles sv (intRoles w) = true := by
  have hLe : Nat.ble sv.bits.toNat (Nat.pow 2 w.bitWidth - 1) = true := by
    rw [← hW]
    exact nat_ble_true (scalarVal_wf_le_max hWf)
  cases w with
  | i8 | i16 | i32 | i64 | isize | i128 =>
      dsimp only [intRoles, IntWidth.byteSize, repeatItem, checkScalarRoles]
      rw [hWf, hW, intWidth_beq_self, byteRolesBeq_self, hLe]
      rfl

private theorem checkVal_shape {v : Val} {mty : MirTy}
    (hChk : checkVal v mty = true) :
    (∃ b, mty = .bool ∧ v = .bool b) ∨
    (mty = .unit ∧ v = .unit) ∨
    (∃ c, mty = .char ∧ v = .char c) ∨
    (∃ ord, mty = .ordering ∧ v = .ordering ord) ∨
    (∃ w s sv, mty = .int w s ∧ v = .scalar sv ∧
      sv.wf = true ∧ sv.width = w ∧ sv.signed = s) ∨
    (∃ ety idx, mty = .enum ety ∧ v = .enumVal ety idx ∧
      enumAdmitted ety = true ∧ idx < ety.discriminants.length) ∨
    (∃ w s sv b, mty = .tuple [.int w s, .bool] ∧
      v = .tuple [.scalar sv, .bool b] ∧
      sv.wf = true ∧ sv.width = w ∧ sv.signed = s) := by
  cases v with
  | bool b =>
      dsimp only [checkVal, Val.ty?] at hChk
      cases mty with
      | bool => exact .inl ⟨b, rfl, rfl⟩
      | _ => cases hChk
  | unit =>
      dsimp only [checkVal, Val.ty?] at hChk
      cases mty with
      | unit => exact .inr (.inl ⟨rfl, rfl⟩)
      | _ => cases hChk
  | char c =>
      dsimp only [checkVal, Val.ty?] at hChk
      cases mty with
      | char => exact .inr (.inr (.inl ⟨c, rfl, rfl⟩))
      | _ => cases hChk
  | ordering ord =>
      dsimp only [checkVal, Val.ty?] at hChk
      cases mty with
      | ordering => exact .inr (.inr (.inr (.inl ⟨ord, rfl, rfl⟩)))
      | _ => cases hChk
  | ptr _ | slicePtr _ _ | rangeTo _ | rangeFrom _ | bytes _ | array _
  | optionVal _ | range _ _ | boxPtr _ _ | vec _ _ _ =>
      dsimp only [checkVal, Val.ty?] at hChk
      cases hChk
  | scalar sv =>
      dsimp only [checkVal, Val.ty?] at hChk
      cases hWf : sv.wf with
      | false => rw [ite_cond_false hWf] at hChk; cases hChk
      | true =>
          rw [ite_cond_true hWf] at hChk
          dsimp only at hChk
          cases mty with
          | int w s =>
              dsimp only [MirTy.beq] at hChk
              exact .inr (.inr (.inr (.inr (.inl ⟨w, s, sv, rfl, rfl, hWf,
                intWidth_beq_eq (bool_and_left hChk),
                eq_of_beq (bool_and_right hChk)⟩))))
          | _ => cases hChk
  | enumVal ety idx =>
      dsimp only [checkVal, Val.ty?] at hChk
      cases hOK : (enumAdmitted ety && Nat.blt idx ety.discriminants.length)
          with
      | false => rw [ite_cond_false hOK] at hChk; cases hChk
      | true =>
          rw [ite_cond_true hOK] at hChk
          dsimp only at hChk
          cases mty with
          | enum ety' =>
              have hEq := enumTy_beq_eq hChk
              subst hEq
              exact .inr (.inr (.inr (.inr (.inr (.inl ⟨ety, idx, rfl, rfl,
                bool_and_left hOK, Nat.blt_eq.mp (bool_and_right hOK)⟩)))))
          | _ => cases hChk
  | tuple fs =>
      cases fs with
      | nil => dsimp only [checkVal, Val.ty?] at hChk; cases hChk
      | cons v1 vs1 =>
          cases v1 with
          | bool _ | unit | char _ | ordering _ | enumVal _ _ | ptr _
          | slicePtr _ _ | rangeTo _ | rangeFrom _ | tuple _ | bytes _
          | array _ | optionVal _ | range _ _ | boxPtr _ _ | vec _ _ _ =>
              dsimp only [checkVal, Val.ty?] at hChk; cases hChk
          | scalar sv =>
              cases vs1 with
              | nil => dsimp only [checkVal, Val.ty?] at hChk; cases hChk
              | cons v2 vs2 =>
                  cases v2 with
                  | scalar _ | unit | char _ | ordering _ | enumVal _ _ | ptr _
                  | slicePtr _ _ | rangeTo _ | rangeFrom _ | tuple _
                  | bytes _ | array _ | optionVal _ | range _ _ | boxPtr _ _
                  | vec _ _ _ =>
                      dsimp only [checkVal, Val.ty?] at hChk; cases hChk
                  | bool b =>
                      cases vs2 with
                      | cons _ _ =>
                          dsimp only [checkVal, Val.ty?] at hChk; cases hChk
                      | nil =>
                          dsimp only [checkVal, Val.ty?] at hChk
                          cases hWf : sv.wf with
                          | false => rw [ite_cond_false hWf] at hChk; cases hChk
                          | true =>
                              rw [ite_cond_true hWf] at hChk
                              dsimp only at hChk
                              cases mty with
                              | tuple ms =>
                                  cases ms with
                                  | nil => cases hChk
                                  | cons m1 ms1 =>
                                      cases ms1 with
                                      | nil =>
                                          dsimp only [MirTy.beq, MirTy.beqList]
                                            at hChk
                                          cases (bool_and_right hChk)
                                      | cons m2 ms2 =>
                                          cases ms2 with
                                          | cons _ _ =>
                                              dsimp only [MirTy.beq,
                                                MirTy.beqList] at hChk
                                              cases (bool_and_right
                                                (bool_and_right hChk))
                                          | nil =>
                                              cases m1 with
                                              | int w s =>
                                                  cases m2 with
                                                  | bool =>
                                                      dsimp only [MirTy.beq,
                                                        MirTy.beqList] at hChk
                                                      exact .inr (.inr (.inr
                                                        (.inr (.inr (.inr
                                                          ⟨w, s, sv, b, rfl,
                                                            rfl, hWf,
                                                            intWidth_beq_eq
                                                              (bool_and_left
                                                                (bool_and_left
                                                                  hChk)),
                                                            eq_of_beq
                                                              (bool_and_right
                                                                (bool_and_left
                                                                  hChk))⟩)))))
                                                  | _ =>
                                                      have h2 := bool_and_left
                                                        (bool_and_right hChk)
                                                      cases h2
                                              | _ => cases hChk
                              | _ => cases hChk

theorem ErasureInternal.toClosedMirTy?_eq_int {ty : OpenMirTy} {w : IntWidth}
    {s : Bool} (h : OpenMirTy.toClosedMirTy? ty = some (.int w s)) :
    ty = .int w s := by
  cases ty with
  | int _ _ => cases h; rfl
  | ref _ p | rawPtr _ p =>
      dsimp only [OpenMirTy.toClosedMirTy?] at h
      cases hp : OpenMirTy.toClosedMirTy? p <;> rw [hp] at h <;> cases h
  | tuple fs =>
      dsimp only [OpenMirTy.toClosedMirTy?] at h
      cases hf : OpenMirTy.toClosedMirTyList? fs <;> rw [hf] at h <;> cases h
  | _ => cases h

theorem ErasureInternal.toClosedMirTy?_eq_bool {ty : OpenMirTy}
    (h : OpenMirTy.toClosedMirTy? ty = some .bool) : ty = .bool := by
  cases ty with
  | bool => rfl
  | ref _ p | rawPtr _ p =>
      dsimp only [OpenMirTy.toClosedMirTy?] at h
      cases hp : OpenMirTy.toClosedMirTy? p <;> rw [hp] at h <;> cases h
  | tuple fs =>
      dsimp only [OpenMirTy.toClosedMirTy?] at h
      cases hf : OpenMirTy.toClosedMirTyList? fs <;> rw [hf] at h <;> cases h
  | _ => cases h

theorem checkVal_implies_checkValAgainstSpec :
    ∀ (sub : OpenMirTy) (mty : MirTy) (sp : TypeLayoutSpec) (v : Val)
      (baseClosed : TypeSpecEnv),
      OpenMirTy.toClosedMirTy? sub = some mty →
      isSupportedScalarOrUnitTy mty = true →
      evalNormOpenTySpec baseClosed sub = some sp →
      checkVal v mty = true →
      checkValAgainstSpec v sp = true := by
  intro sub mty sp v baseClosed hCl hSupp hEval hChk
  cases sub with
  | slice _ | array _ _ | adt _ _ | param _ | assocProj _ _ _ _
  | unsupported =>
      cases hCl
  | ref _ p | rawPtr _ p =>
      dsimp only [OpenMirTy.toClosedMirTy?] at hCl
      cases hp : OpenMirTy.toClosedMirTy? p <;> rw [hp] at hCl <;> cases hCl
      cases hSupp
  | bool =>
      cases hCl; cases hEval
      cases checkVal_shape hChk with
      | inl hB => let ⟨_, _, hv⟩ := hB; rw [hv]; rfl
      | inr hR =>
          cases hR with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => let ⟨_, hm, _⟩ := h; cases hm
            | inr h => cases h with
              | inl h => let ⟨_, hm, _⟩ := h; cases hm
              | inr h => cases h with
                | inl h => let ⟨_, _, _, hm, _⟩ := h; cases hm
                | inr h => cases h with
                  | inl h => let ⟨_, _, hm, _⟩ := h; cases hm
                  | inr h => let ⟨_, _, _, _, hm, _⟩ := h; cases hm
  | unit =>
      cases hCl; cases hEval
      cases checkVal_shape hChk with
      | inl h => let ⟨_, hm, _⟩ := h; cases hm
      | inr hR =>
          cases hR with
          | inl h => rw [h.2]; rfl
          | inr h => cases h with
            | inl h => let ⟨_, hm, _⟩ := h; cases hm
            | inr h => cases h with
              | inl h => let ⟨_, hm, _⟩ := h; cases hm
              | inr h => cases h with
                | inl h => let ⟨_, _, _, hm, _⟩ := h; cases hm
                | inr h => cases h with
                  | inl h => let ⟨_, _, hm, _⟩ := h; cases hm
                  | inr h => let ⟨_, _, _, _, hm, _⟩ := h; cases hm
  | never =>
      cases hCl; cases hEval
      cases checkVal_shape hChk with
      | inl h => let ⟨_, hm, _⟩ := h; cases hm
      | inr hR =>
          cases hR with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => let ⟨_, hm, _⟩ := h; cases hm
            | inr h => cases h with
              | inl h => let ⟨_, hm, _⟩ := h; cases hm
              | inr h => cases h with
                | inl h => let ⟨_, _, _, hm, _⟩ := h; cases hm
                | inr h => cases h with
                  | inl h => let ⟨_, _, hm, _⟩ := h; cases hm
                  | inr h => let ⟨_, _, _, _, hm, _⟩ := h; cases hm
  | char =>
      cases hCl; cases hEval
      cases checkVal_shape hChk with
      | inl h => let ⟨_, hm, _⟩ := h; cases hm
      | inr hR =>
          cases hR with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h =>
                let ⟨c, _, hv⟩ := h
                rw [hv]
                dsimp only [checkValAgainstSpec, charTypeLayoutSpec]
                rw [char_isUnicodeScalar c]
                rfl
            | inr h => cases h with
              | inl h => let ⟨_, hm, _⟩ := h; cases hm
              | inr h => cases h with
                | inl h => let ⟨_, _, _, hm, _⟩ := h; cases hm
                | inr h => cases h with
                  | inl h => let ⟨_, _, hm, _⟩ := h; cases hm
                  | inr h => let ⟨_, _, _, _, hm, _⟩ := h; cases hm
  | ordering =>
      cases hCl; cases hEval
      cases checkVal_shape hChk with
      | inl h => let ⟨_, hm, _⟩ := h; cases hm
      | inr hR =>
          cases hR with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => let ⟨_, hm, _⟩ := h; cases hm
            | inr h => cases h with
              | inl h => let ⟨_, _, hv⟩ := h; rw [hv]; rfl
              | inr h => cases h with
                | inl h => let ⟨_, _, _, hm, _⟩ := h; cases hm
                | inr h => cases h with
                  | inl h => let ⟨_, _, hm, _⟩ := h; cases hm
                  | inr h => let ⟨_, _, _, _, hm, _⟩ := h; cases hm
  | int w s =>
      cases hCl; cases hEval
      cases checkVal_shape hChk with
      | inl h => let ⟨_, hm, _⟩ := h; cases hm
      | inr hR =>
          cases hR with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => let ⟨_, hm, _⟩ := h; cases hm
            | inr h => cases h with
              | inl h => let ⟨_, hm, _⟩ := h; cases hm
              | inr h => cases h with
                | inl h =>
                    let ⟨w', s', sv, hm, hv, hWf, hW, _⟩ := h
                    cases hm
                    rw [hv]
                    dsimp only [checkValAgainstSpec, intTypeLayoutSpec]
                    exact checkScalarRoles_intRoles sv w hWf hW
                | inr h => cases h with
                  | inl h => let ⟨_, _, hm, _⟩ := h; cases hm
                  | inr h => let ⟨_, _, _, _, hm, _⟩ := h; cases hm
  | enum ety =>
      cases hCl
      dsimp only [evalNormOpenTySpec] at hEval
      cases checkVal_shape hChk with
      | inl h => let ⟨_, hm, _⟩ := h; cases hm
      | inr hR =>
          cases hR with
          | inl h => cases h.1
          | inr h => cases h with
            | inl h => let ⟨_, hm, _⟩ := h; cases hm
            | inr h => cases h with
              | inl h => let ⟨_, hm, _⟩ := h; cases hm
              | inr h => cases h with
                | inl h => let ⟨_, _, _, hm, _⟩ := h; cases hm
                | inr h => cases h with
                  | inl h =>
                      let ⟨ety', idx, hm, hv, hAdm, hIdxLt⟩ := h
                      cases hm
                      rw [hv]
                      have hIdx := Nat.blt_eq.mpr hIdxLt
                      unfold enumTypeLayoutSpec at hEval
                      rw [ite_not_true hAdm] at hEval
                      revert hEval
                      cases hTag : ety.tagRepr with
                      | zeroSized =>
                          intro hEval
                          cases hEval
                          dsimp only [checkValAgainstSpec]
                          rw [hAdm, hIdx]
                          unfold enumTypeLayoutSpec
                          rw [ite_not_true hAdm, hTag]
                          dsimp only
                          rw [enumTy_beq_self]
                          rfl
                      | scalar tagW tagS =>
                          intro hEval
                          cases hEval
                          dsimp only [checkValAgainstSpec]
                          rw [hAdm, hIdx]
                          unfold enumTypeLayoutSpec
                          rw [ite_not_true hAdm, hTag]
                          dsimp only
                          rw [enumTy_beq_self,
                            nat_beq_self (intLayout tagW).size,
                            byteRolesBeq_self]
                          rfl
                  | inr h => let ⟨_, _, _, _, hm, _⟩ := h; cases hm
  | tuple fs =>
      cases fs with
      | nil => cases hCl; cases hSupp
      | cons a rest =>
          dsimp only [OpenMirTy.toClosedMirTy?,
            OpenMirTy.toClosedMirTyList?] at hCl
          revert hCl
          cases ha : OpenMirTy.toClosedMirTy? a with
          | none => intro hCl; cases hCl
          | some ca =>
              intro hCl
              cases rest with
              | nil =>
                  dsimp only [OpenMirTy.toClosedMirTyList?] at hCl
                  cases hCl
                  simp only [isSupportedScalarOrUnitTy, isOverflowPairTy] at hSupp
                  cases hSupp
              | cons b0 tl =>
                  dsimp only [OpenMirTy.toClosedMirTyList?] at hCl
                  revert hCl
                  cases hb : OpenMirTy.toClosedMirTy? b0 with
                  | none => intro hCl; cases hCl
                  | some cb =>
                      intro hCl
                      cases tl with
                      | cons c cs =>
                          dsimp only [OpenMirTy.toClosedMirTyList?] at hCl
                          revert hCl
                          cases hc : OpenMirTy.toClosedMirTy? c with
                          | none => intro hCl; cases hCl
                          | some _ =>
                              intro hCl
                              revert hCl
                              cases hcs : OpenMirTy.toClosedMirTyList? cs with
                              | none => intro hCl; cases hCl
                              | some _ =>
                                  intro hCl
                                  cases hCl
                                  simp only [isSupportedScalarOrUnitTy,
                                    isOverflowPairTy] at hSupp
                                  cases hSupp
                      | nil =>
                          cases hCl
                          cases ca with
                          | bool | unit | never | char | ordering | enum _
                          | tuple _ | ref _ _ | rawPtr _ _ | slice _ | str
                          | rangeTo _ | rangeFrom _ | array _ _
                          | unsupported | option _ | range _ | box _ | vec _
                          | struct_ _ _ | recAdt _ _ | recSelf _ =>
                              cases hSupp
                          | int w s =>
                              cases cb with
                              | int _ _ | unit | never | char | ordering
                              | enum _ | tuple _ | ref _ _ | rawPtr _ _
                              | slice _ | str | rangeTo _ | rangeFrom _
                              | array _ _ | unsupported | option _ | range _
                              | box _ | vec _
                              | struct_ _ _ | recAdt _ _ | recSelf _ =>
                                  cases hSupp
                              | bool =>
                                  have haEq := toClosedMirTy?_eq_int ha
                                  have hbEq := toClosedMirTy?_eq_bool hb
                                  subst haEq; subst hbEq
                                  cases hEval
                                  cases checkVal_shape hChk with
                                  | inl h => let ⟨_, hm, _⟩ := h; cases hm
                                  | inr hR =>
                                      cases hR with
                                      | inl h => cases h.1
                                      | inr h => cases h with
                                        | inl h => let ⟨_, hm, _⟩ := h; cases hm
                                        | inr h => cases h with
                                          | inl h =>
                                              let ⟨_, hm, _⟩ := h; cases hm
                                          | inr h => cases h with
                                            | inl h =>
                                                let ⟨_, _, _, hm, _⟩ := h
                                                cases hm
                                            | inr h => cases h with
                                              | inl h =>
                                                  let ⟨_, _, hm, _⟩ := h
                                                  cases hm
                                              | inr h =>
                                                  let ⟨w', s', sv, b, hm, hv,
                                                    hWf, hW, _⟩ := h
                                                  cases hm; rw [hv]
                                                  dsimp only [
                                                    checkValAgainstSpec,
                                                    overflowPairTypeLayoutSpec]
                                                  rw [hWf, hW,
                                                    nat_beq_self
                                                      (overflowPairLayout
                                                        w).size,
                                                    byteRolesBeq_self]
                                                  rfl

private theorem openListGet?_replicate_true (n i : Nat)
    (inv : List AllocByte → Prop)
    (h : openListGet? (List.replicate n (fun _ : List AllocByte => True)) i =
      some inv) :
    inv = (fun _ : List AllocByte => True) := by
  induction n generalizing i with
  | zero => cases h
  | succ k ih =>
      cases i with
      | zero => cases h; rfl
      | succ j => exact ih j h

private theorem argsSatisfyParamInvs_replicate_true (prog : OpenProgram)
    (env : OpenExecEnv) (ts : TypeSpecEnv) (n : Nat) :
    ∀ (args : List Val) (tys : List OpenMirTy),
      args.length = tys.length →
      argsSatisfyParamInvs prog
        { env with typeSpecs := { ts with
            paramInvs := List.replicate n (fun _ => True) } }
        args tys
  | [], [], _ => True.intro
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | v :: vs, t :: ts', h => by
      have hTail := argsSatisfyParamInvs_replicate_true prog env ts n vs ts'
        (Nat.succ.inj h)
      refine ⟨?_, hTail⟩
      dsimp only
      cases hN : normalizeOpenTy prog.traitRegistry normFuel t with
      | param i =>
          cases v with
          | bytes bs =>
              dsimp only
              cases hGet : openListGet?
                  (List.replicate n (fun _ : List AllocByte => True)) i with
              | none => exact True.intro
              | some inv =>
                  rw [openListGet?_replicate_true n i inv hGet]
                  exact True.intro
          | bool _ | scalar _ | unit | char _ | ordering _
          | enumVal _ _ | ptr _ | slicePtr _ _ | rangeTo _ | rangeFrom _
          | tuple _ | array _ | optionVal _ | range _ _ | vec _ _ _
          | boxPtr _ _ => exact True.intro
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | slice _ | array _ _ | adt _ _ | ref _ _ | rawPtr _ _
      | assocProj _ _ _ _ | unsupported =>
          cases v <;> exact True.intro

private theorem checkVal_erased_to_checkOpenVal (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env : OpenExecEnv) (σ : List OpenMirTy) (paramSpecs : List TypeLayoutSpec)
    (paramInvs : List (List AllocByte → Prop))
    (hLenEq : paramSpecs.length = σ.length)
    (hMap : ∀ (i : Nat) (ty : OpenMirTy), openListGet? σ i = some ty →
      ∃ sp : TypeLayoutSpec, openListGet? paramSpecs i = some sp ∧
        evalOpenTySpec prog.traitRegistry normFuel
          { env.typeSpecs with paramSpecs := [], paramInvs := [] } ty =
          some sp ∧
        OpenMirTy.isClosed ty = true)
    (ty : OpenMirTy) (mty : MirTy) (sp : TypeLayoutSpec) (v : Val)
    (hClSub : OpenMirTy.toClosedMirTy?
      (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ ty) = some mty)
    (hSupp : isSupportedScalarOrUnitTy mty = true)
    (hEval : evalOpenTySpec prog.traitRegistry normFuel
      (substTypeSpecEnv env.typeSpecs paramSpecs paramInvs
        (instAssocSpecs prog.traitRegistry env.typeSpecs σ)) ty = some sp)
    (hChk : checkVal v mty = true) :
    checkOpenVal prog
      { env with typeSpecs := (substTypeSpecEnv env.typeSpecs paramSpecs
          paramInvs (instAssocSpecs prog.traitRegistry env.typeSpecs σ)) }
      v ty = true := by
  let env' : OpenExecEnv :=
    { env with typeSpecs := (substTypeSpecEnv env.typeSpecs paramSpecs
        paramInvs (instAssocSpecs prog.traitRegistry env.typeSpecs σ)) }
  let baseClosed : TypeSpecEnv :=
    { env.typeSpecs with paramSpecs := [], paramInvs := [] }
  have hSubEval :
      evalOpenTySpec prog.traitRegistry normFuel baseClosed
        (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ ty) =
        some sp :=
    evalOpenTySpec_subst_param_some prog hRegWf env σ paramSpecs paramInvs
      hLenEq hMap ty sp hEval
  have hSubClosed : OpenMirTy.isClosed
      (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ ty) = true :=
    toClosedMirTy?_isClosed hClSub
  have hNormEval :
      evalNormOpenTySpec baseClosed
        (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ ty) =
        some sp := by
    unfold evalOpenTySpec at hSubEval
    rw [normalizeOpenTy_isClosed prog.traitRegistry
      normFuel _ hSubClosed] at hSubEval
    exact hSubEval
  have hAg := checkVal_implies_checkValAgainstSpec
    (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ ty) mty sp v
    baseClosed hClSub hSupp hNormEval hChk
  unfold checkOpenVal
  cases hTyCl : OpenMirTy.toClosedMirTy? ty with
  | some mty0 =>
      have hEq : OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ ty =
          ty := toClosedMirTy?_substAndNormalize_eq prog.traitRegistry σ hTyCl
      rw [hEq, hTyCl] at hClSub
      cases hClSub
      dsimp only
      rw [hSupp]
      exact hChk
  | none =>
      dsimp only [checkOpenValOnSpec]
      rw [hEval]
      exact hAg

theorem ErasureInternal.erasedTy_local_props (prog : OpenProgram)
    (env' : OpenExecEnv) (σ : List OpenMirTy) (ob : OpenBody)
    (erasedOb : Body)
    (hObEq : OpenBody.toDay1? (OpenBody.subst prog.traitRegistry normFuel σ ob) =
      some erasedOb)
    (hAdm : openLocalsAdmitted prog env' ob.locals)
    (hSupp : erasedOb.locals.all isSupportedScalarOrUnitTy = true) :
    ∀ (i : Nat) (ty : OpenMirTy),
      openListGet? ob.locals i = some ty →
      ∃ (mty : MirTy) (sp : TypeLayoutSpec),
        OpenMirTy.toClosedMirTy?
          (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ ty) =
          some mty ∧
        Trusted.MirSemantics.getElem? erasedOb.locals i = some mty ∧
        isSupportedScalarOrUnitTy mty = true ∧
        evalOpenTySpec prog.traitRegistry normFuel env'.typeSpecs ty = some sp ∧
        WellFormedTypeLayoutSpec sp ∧
        sp.isSized = true := by
  dsimp only [OpenBody.toDay1?, OpenBody.subst] at hObEq
  revert hObEq
  cases hLoc : OpenMirTy.toClosedMirTyList?
      (ob.locals.map (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ))
      with
  | none => intro hObEq; cases hObEq
  | some dLoc =>
      intro hObEq
      revert hObEq
      cases hBbs : OpenBasicBlock.toDay1List? _ with
      | none => intro hObEq; cases hObEq
      | some _ =>
          intro hObEq
          cases hObEq
          dsimp only at hSupp
          have hAux : ∀ (tys : List OpenMirTy) (mtys : List MirTy) (k : Nat)
              (ty : OpenMirTy),
              OpenMirTy.toClosedMirTyList?
                (tys.map (OpenMirTy.substAndNormalize prog.traitRegistry
                  normFuel σ)) = some mtys →
              openLocalsAdmitted prog env' tys →
              mtys.all isSupportedScalarOrUnitTy = true →
              openListGet? tys k = some ty →
              ∃ (mty : MirTy) (sp : TypeLayoutSpec),
                OpenMirTy.toClosedMirTy?
                  (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ ty)
                  = some mty ∧
                Trusted.MirSemantics.getElem? mtys k = some mty ∧
                isSupportedScalarOrUnitTy mty = true ∧
                evalOpenTySpec prog.traitRegistry normFuel env'.typeSpecs ty =
                  some sp ∧
                WellFormedTypeLayoutSpec sp ∧
                sp.isSized = true := by
            intro tys
            induction tys with
            | nil => intro _ _ _ _ _ _ hG; cases hG
            | cons x xs ih =>
                intro mtys k ty hL hA hS hG
                dsimp only [List.map, OpenMirTy.toClosedMirTyList?] at hL
                revert hL
                cases hx : OpenMirTy.toClosedMirTy?
                    (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ
                      x) with
                | none => intro hL; cases hL
                | some cx =>
                    intro hL
                    revert hL
                    cases hxs : OpenMirTy.toClosedMirTyList?
                        (xs.map (OpenMirTy.substAndNormalize prog.traitRegistry
                          normFuel σ)) with
                    | none => intro hL; cases hL
                    | some cxs =>
                        intro hL; cases hL
                        dsimp only [List.all] at hS
                        cases k with
                        | zero =>
                            cases hG
                            exact ⟨cx, by
                              let ⟨sp, _, hEv, hWf, hSz⟩ := hA.1
                              exact ⟨sp, hx, rfl, bool_and_left hS, hEv, hWf,
                                hSz⟩⟩
                        | succ j =>
                            exact ih cxs j ty hxs hA.2 (bool_and_right hS) hG
          intro i ty hG
          exact hAux ob.locals dLoc i ty hLoc hAdm hSupp hG

theorem ErasureInternal.erasedOb_locals_eq_map (prog : OpenProgram) (σ : List OpenMirTy)
    (ob : OpenBody) (erasedOb : Body)
    (hObEq : OpenBody.toDay1? (OpenBody.subst prog.traitRegistry normFuel σ ob) =
      some erasedOb) :
    erasedOb.locals =
      ob.locals.map (fun ty =>
        eraseOpenTy
          (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ ty)) ∧
    erasedOb.argumentCount = ob.argumentCount ∧
    erasedOb.basicBlocks =
      (ob.basicBlocks.map (OpenBasicBlock.subst prog.traitRegistry normFuel σ)).map
        eraseOpenBasicBlock := by
  dsimp only [OpenBody.toDay1?, OpenBody.subst] at hObEq
  revert hObEq
  cases hLoc : OpenMirTy.toClosedMirTyList?
      (ob.locals.map (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ))
      with
  | none => intro hObEq; cases hObEq
  | some dLoc =>
      intro hObEq
      revert hObEq
      cases hBbs : OpenBasicBlock.toDay1List?
          (ob.basicBlocks.map (OpenBasicBlock.subst prog.traitRegistry normFuel σ))
          with
      | none => intro hObEq; cases hObEq
      | some dBbs =>
          intro hObEq; cases hObEq
          have hMapLoc : ∀ {xs : List OpenMirTy} {cs : List MirTy},
              OpenMirTy.toClosedMirTyList? xs = some cs →
              cs = xs.map eraseOpenTy := by
            intro xs
            induction xs with
            | nil => intro cs h; cases h; rfl
            | cons x xs ih =>
                intro cs h
                dsimp only [OpenMirTy.toClosedMirTyList?] at h
                revert h
                cases hx : OpenMirTy.toClosedMirTy? x with
                | none => intro h; cases h
                | some cx =>
                    intro h
                    revert h
                    cases hxs : OpenMirTy.toClosedMirTyList? xs with
                    | none => intro h; cases h
                    | some cxs =>
                        intro h; cases h
                        dsimp only [List.map]
                        rw [← toClosedMirTy?_eraseOpenTy hx, ih hxs]
          have hMapBbs : ∀ {xs : List OpenBasicBlock} {ds : List BasicBlock},
              OpenBasicBlock.toDay1List? xs = some ds →
              ds = xs.map eraseOpenBasicBlock := by
            intro xs
            induction xs with
            | nil => intro ds h; cases h; rfl
            | cons x xs ih =>
                intro ds h
                dsimp only [OpenBasicBlock.toDay1List?] at h
                revert h
                cases hx : OpenBasicBlock.toDay1? x with
                | none => intro h; cases h
                | some dx =>
                    intro h
                    revert h
                    cases hxs : OpenBasicBlock.toDay1List? xs with
                    | none => intro h; cases h
                    | some dxs =>
                        intro h; cases h
                        dsimp only [List.map]
                        have hSub : ∀ {b : OpenBasicBlock} {db : BasicBlock},
                            OpenBasicBlock.toDay1? b = some db →
                            db = eraseOpenBasicBlock b := by
                          intro b db hb
                          have h1 : ∀ {e : OpenProjectionElem} {de : ProjectionElem},
                              OpenProjectionElem.toDay1? e = some de →
                              de = eraseOpenProjectionElem e := by
                            intro e de he
                            cases e with
                            | deref => cases he; rfl
                            | unsupported => cases he; rfl
                            | field _ ty =>
                                dsimp only [OpenProjectionElem.toDay1?] at he
                                revert he
                                cases ht : OpenMirTy.toClosedMirTy? ty with
                                | none => intro he; cases he
                                | some _ =>
                                    intro he; cases he
                                    dsimp only [eraseOpenProjectionElem]
                                    rw [toClosedMirTy?_eraseOpenTy ht]
                          have h2 : ∀ {es : List OpenProjectionElem}
                              {des : List ProjectionElem},
                              OpenProjectionElem.toDay1List? es = some des →
                              des = es.map eraseOpenProjectionElem := by
                            intro es
                            induction es with
                            | nil => intro des he; cases he; rfl
                            | cons e es' ih' =>
                                intro des he
                                dsimp only [OpenProjectionElem.toDay1List?] at he
                                revert he
                                cases hE : OpenProjectionElem.toDay1? e with
                                | none => intro he; cases he
                                | some dE =>
                                    intro he
                                    revert he
                                    cases hEs : OpenProjectionElem.toDay1List? es' with
                                    | none => intro he; cases he
                                    | some dEs =>
                                        intro he; cases he
                                        dsimp only [List.map]
                                        rw [← h1 hE, ih' hEs]
                          have h3 : ∀ {p : OpenPlace} {dp : Place},
                              OpenPlace.toDay1? p = some dp →
                              dp = eraseOpenPlace p := by
                            intro p dp hp
                            dsimp only [OpenPlace.toDay1?] at hp
                            revert hp
                            cases hPs : OpenProjectionElem.toDay1List? p.projection with
                            | none => intro hp; cases hp
                            | some ps =>
                                intro hp; cases hp
                                dsimp only [eraseOpenPlace]
                                rw [h2 hPs]
                          have h4 : ∀ {op : OpenOperand} {dop : Operand},
                              OpenOperand.toDay1? op = some dop →
                              dop = eraseOpenOperand op := by
                            intro op dop hop
                            cases op with
                            | copy p =>
                                dsimp only [OpenOperand.toDay1?] at hop
                                revert hop
                                cases hp : OpenPlace.toDay1? p with
                                | none => intro hop; cases hop
                                | some dp =>
                                    intro hop; cases hop
                                    exact congrArg Operand.copy (h3 hp)
                            | move p =>
                                dsimp only [OpenOperand.toDay1?] at hop
                                revert hop
                                cases hp : OpenPlace.toDay1? p with
                                | none => intro hop; cases hop
                                | some dp =>
                                    intro hop; cases hop
                                    exact congrArg Operand.move (h3 hp)
                            | constant c =>
                                dsimp only [OpenOperand.toDay1?] at hop
                                revert hop
                                cases ht : OpenMirTy.toClosedMirTy? c.ty with
                                | none => intro hop; cases hop
                                | some _ =>
                                    intro hop; cases hop
                                    dsimp only [eraseOpenOperand]
                                    rw [toClosedMirTy?_eraseOpenTy ht]
                          have h5 : ∀ {ops : List OpenOperand} {dops : List Operand},
                              OpenOperand.toDay1List? ops = some dops →
                              dops = ops.map eraseOpenOperand := by
                            intro ops
                            induction ops with
                            | nil => intro dops ho; cases ho; rfl
                            | cons o os ih' =>
                                intro dops ho
                                dsimp only [OpenOperand.toDay1List?] at ho
                                revert ho
                                cases hO : OpenOperand.toDay1? o with
                                | none => intro ho; cases ho
                                | some dO =>
                                    intro ho
                                    revert ho
                                    cases hOs : OpenOperand.toDay1List? os with
                                    | none => intro ho; cases ho
                                    | some dOs =>
                                        intro ho; cases ho
                                        dsimp only [List.map]
                                        rw [← h4 hO, ih' hOs]
                          have h6 : ∀ {rv : OpenRvalue} {drv : Rvalue},
                              OpenRvalue.toDay1? rv = some drv →
                              drv = eraseOpenRvalue rv := by
                            intro rv drv hrv
                            cases rv with
                            | use op =>
                                dsimp only [OpenRvalue.toDay1?] at hrv
                                revert hrv
                                cases ho : OpenOperand.toDay1? op with
                                | none => intro hrv; cases hrv
                                | some do_ =>
                                    intro hrv; cases hrv
                                    exact congrArg Rvalue.use (h4 ho)
                            | binaryOp op l r =>
                                dsimp only [OpenRvalue.toDay1?] at hrv
                                revert hrv
                                cases hl : OpenOperand.toDay1? l with
                                | none => intro hrv; cases hrv
                                | some dl =>
                                    intro hrv
                                    revert hrv
                                    cases hr : OpenOperand.toDay1? r with
                                    | none => intro hrv; cases hrv
                                    | some dr =>
                                        intro hrv; cases hrv
                                        dsimp only [eraseOpenRvalue]
                                        rw [h4 hl, h4 hr]
                            | unaryOp op opnd =>
                                dsimp only [OpenRvalue.toDay1?] at hrv
                                revert hrv
                                cases ho : OpenOperand.toDay1? opnd with
                                | none => intro hrv; cases hrv
                                | some do_ =>
                                    intro hrv; cases hrv
                                    exact congrArg (Rvalue.unaryOp op) (h4 ho)
                            | cast k opnd ty =>
                                dsimp only [OpenRvalue.toDay1?] at hrv
                                revert hrv
                                cases ho : OpenOperand.toDay1? opnd with
                                | none => intro hrv; cases hrv
                                | some do_ =>
                                    intro hrv
                                    revert hrv
                                    cases ht : OpenMirTy.toClosedMirTy? ty with
                                    | none => intro hrv; cases hrv
                                    | some _ =>
                                        intro hrv; cases hrv
                                        dsimp only [eraseOpenRvalue]
                                        rw [h4 ho, toClosedMirTy?_eraseOpenTy ht]
                            | discriminant p =>
                                dsimp only [OpenRvalue.toDay1?] at hrv
                                revert hrv
                                cases hp : OpenPlace.toDay1? p with
                                | none => intro hrv; cases hrv
                                | some dp =>
                                    intro hrv; cases hrv
                                    exact congrArg Rvalue.discriminant (h3 hp)
                            | ref m p =>
                                dsimp only [OpenRvalue.toDay1?] at hrv
                                revert hrv
                                cases hp : OpenPlace.toDay1? p with
                                | none => intro hrv; cases hrv
                                | some dp =>
                                    intro hrv; cases hrv
                                    exact congrArg (Rvalue.ref m) (h3 hp)
                            | addressOf m p =>
                                dsimp only [OpenRvalue.toDay1?] at hrv
                                revert hrv
                                cases hp : OpenPlace.toDay1? p with
                                | none => intro hrv; cases hrv
                                | some dp =>
                                    intro hrv; cases hrv
                                    exact congrArg (Rvalue.addressOf m) (h3 hp)
                            | aggregateTuple fs =>
                                dsimp only [OpenRvalue.toDay1?] at hrv
                                revert hrv
                                cases hfs : OpenOperand.toDay1List? fs with
                                | none => intro hrv; cases hrv
                                | some dfs =>
                                    intro hrv; cases hrv
                                    exact congrArg Rvalue.aggregateTuple (h5 hfs)
                            | unsupported => cases hrv; rfl
                          have h7 : ∀ {st : OpenStatementKind} {dst : StatementKind},
                              OpenStatementKind.toDay1? st = some dst →
                              dst = eraseOpenStatementKind st := by
                            intro st dst hst
                            cases st with
                            | storageLive _ | storageDead _ | nop | unsupported =>
                                cases hst; rfl
                            | assign dst' rv' =>
                                dsimp only [OpenStatementKind.toDay1?] at hst
                                revert hst
                                cases hp : OpenPlace.toDay1? dst' with
                                | none => intro hst; cases hst
                                | some dp =>
                                    intro hst
                                    revert hst
                                    cases hrv : OpenRvalue.toDay1? rv' with
                                    | none => intro hst; cases hst
                                    | some drv =>
                                        intro hst; cases hst
                                        dsimp only [eraseOpenStatementKind]
                                        rw [h3 hp, h6 hrv]
                          have h8 : ∀ {sts : List OpenStatementKind}
                              {dsts : List StatementKind},
                              OpenStatementKind.toDay1List? sts = some dsts →
                              dsts = sts.map eraseOpenStatementKind := by
                            intro sts
                            induction sts with
                            | nil => intro dsts hs'; cases hs'; rfl
                            | cons s ss ih' =>
                                intro dsts hs'
                                dsimp only [OpenStatementKind.toDay1List?] at hs'
                                revert hs'
                                cases hS : OpenStatementKind.toDay1? s with
                                | none => intro hs'; cases hs'
                                | some dS =>
                                    intro hs'
                                    revert hs'
                                    cases hSs : OpenStatementKind.toDay1List? ss with
                                    | none => intro hs'; cases hs'
                                    | some dSs =>
                                        intro hs'; cases hs'
                                        dsimp only [List.map]
                                        rw [← h7 hS, ih' hSs]
                          have h9 : ∀ {tm : OpenTerminatorKind} {dtm : TerminatorKind},
                              OpenTerminatorKind.toDay1? tm = some dtm →
                              dtm = eraseOpenTerminatorKind tm := by
                            intro tm dtm htm
                            cases tm with
                            | goto _ | return_ | unreachable | unwindResume
                            | unsupported => cases htm; rfl
                            | traitCall _ _ _ _ _ _ _ _ => cases htm
                            | switchInt d tgts =>
                                dsimp only [OpenTerminatorKind.toDay1?] at htm
                                revert htm
                                cases hd : OpenOperand.toDay1? d with
                                | none => intro htm; cases htm
                                | some dd =>
                                    intro htm; cases htm
                                    dsimp only [eraseOpenTerminatorKind]
                                    rw [h4 hd]
                            | assert cond exp msg tgt uw =>
                                dsimp only [OpenTerminatorKind.toDay1?] at htm
                                revert htm
                                cases hc : OpenOperand.toDay1? cond with
                                | none => intro htm; cases htm
                                | some dc =>
                                    intro htm; cases htm
                                    dsimp only [eraseOpenTerminatorKind]
                                    rw [h4 hc]
                            | call _ _ _ _ _ _ =>
                                dsimp only [OpenTerminatorKind.toDay1?] at htm
                                cases htm
                          dsimp only [OpenBasicBlock.toDay1?] at hb
                          revert hb
                          cases hSts : OpenStatementKind.toDay1List? b.statements with
                          | none => intro hb; cases hb
                          | some dSts =>
                              intro hb
                              revert hb
                              cases hTm : OpenTerminatorKind.toDay1? b.terminator with
                              | none => intro hb; cases hb
                              | some dTm =>
                                  intro hb; cases hb
                                  dsimp only [eraseOpenBasicBlock]
                                  rw [h8 hSts, h9 hTm]
                        rw [← hSub hx, ih hxs]
          refine ⟨?_, rfl, hMapBbs hBbs⟩
          rw [hMapLoc hLoc, list_map_map]

private theorem list_drop_take_mem {α : Type} :
    ∀ (xs : List α) (d t : Nat) (x : α),
      x ∈ (xs.drop d).take t → x ∈ xs := by
  intro xs d t x hMem
  have hDrop : ∀ (ys : List α) (k : Nat) (y : α),
      y ∈ ys.drop k → y ∈ ys := by
    intro ys
    induction ys with
    | nil => intro k y h; cases k <;> cases h
    | cons a as ih =>
        intro k y h
        cases k with
        | zero => exact h
        | succ j => exact List.Mem.tail a (ih j y h)
  have hTake : ∀ (ys : List α) (k : Nat) (y : α),
      y ∈ ys.take k → y ∈ ys := by
    intro ys
    induction ys with
    | nil => intro k y h; cases k <;> cases h
    | cons a as ih =>
        intro k y h
        cases k with
        | zero => cases h
        | succ j =>
            cases h with
            | head _ => exact List.Mem.head _
            | tail _ ht => exact List.Mem.tail a (ih j y ht)
  exact hDrop xs d x (hTake (xs.drop d) t x hMem)

theorem ErasureInternal.validEntryArgs_to_validOpenEntryArgs (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env : OpenExecEnv) (σ : List OpenMirTy) (paramSpecs : List TypeLayoutSpec)
    (hLenEq : paramSpecs.length = σ.length)
    (hMap : ∀ (i : Nat) (ty : OpenMirTy), openListGet? σ i = some ty →
      ∃ sp : TypeLayoutSpec, openListGet? paramSpecs i = some sp ∧
        evalOpenTySpec prog.traitRegistry normFuel
          { env.typeSpecs with paramSpecs := [], paramInvs := [] } ty =
          some sp ∧
        OpenMirTy.isClosed ty = true)
    (ob : OpenBody) (erasedOb : Body)
    (hObEq : OpenBody.toDay1? (OpenBody.subst prog.traitRegistry normFuel σ ob) =
      some erasedOb)
    (hAdm : openLocalsAdmitted prog
      { env with typeSpecs := (substTypeSpecEnv env.typeSpecs paramSpecs
          (List.replicate paramSpecs.length (fun _ => True))
          (instAssocSpecs prog.traitRegistry env.typeSpecs σ)) }
      ob.locals)
    (hSupp : erasedOb.locals.all isSupportedScalarOrUnitTy = true)
    (args : List Val) (hValid : ValidEntryArgs erasedOb args) :
    ValidOpenEntryArgs prog
      { env with typeSpecs := (substTypeSpecEnv env.typeSpecs paramSpecs
          (List.replicate paramSpecs.length (fun _ => True))
          (instAssocSpecs prog.traitRegistry env.typeSpecs σ)) }
      ob args := by
  let paramInvs := List.replicate paramSpecs.length (fun _ : List AllocByte => True)
  let env' : OpenExecEnv :=
    { env with typeSpecs := (substTypeSpecEnv env.typeSpecs paramSpecs
        paramInvs (instAssocSpecs prog.traitRegistry env.typeSpecs σ)) }
  have hParts := erasedOb_locals_eq_map prog σ ob erasedOb hObEq
  have hDropMap :
      (erasedOb.locals.drop 1).take erasedOb.argumentCount =
        ((ob.locals.drop 1).take ob.argumentCount).map (fun ty =>
          eraseOpenTy
            (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ ty)) := by
    rw [hParts.1, hParts.2.1, list_map_drop, list_map_take]
  have hPerMem : ∀ ty : OpenMirTy, ty ∈ ob.locals →
      ∃ (mty : MirTy) (sp : TypeLayoutSpec),
        OpenMirTy.toClosedMirTy?
          (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ ty) =
          some mty ∧
        isSupportedScalarOrUnitTy mty = true ∧
        evalOpenTySpec prog.traitRegistry normFuel env'.typeSpecs ty = some sp := by
    intro ty hMem
    have hFind : ∀ (xs : List OpenMirTy), ty ∈ xs →
        ∃ k, openListGet? xs k = some ty := by
      intro xs hm
      induction xs with
      | nil => cases hm
      | cons a as ih =>
          cases hm with
          | head _ => exact ⟨0, rfl⟩
          | tail _ ht => let ⟨j, hj⟩ := ih ht; exact ⟨j + 1, hj⟩
    let ⟨i, hi⟩ := hFind ob.locals hMem
    let ⟨mty, sp, hCl, _, hSup, hEv, _, _⟩ :=
      erasedTy_local_props prog env' σ ob erasedOb hObEq hAdm hSupp i ty hi
    exact ⟨mty, sp, hCl, hSup, hEv⟩
  have hChk : checkOpenArgsMatch prog env' args
      ((ob.locals.drop 1).take ob.argumentCount) = true := by
    unfold ValidEntryArgs at hValid
    rw [hDropMap] at hValid
    have hAux : ∀ (vs : List Val) (tys : List OpenMirTy),
        (∀ t, t ∈ tys → t ∈ ob.locals) →
        checkArgsMatch vs (tys.map (fun ty =>
          eraseOpenTy
            (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ ty))) =
          true →
        checkOpenArgsMatch prog env' vs tys = true := by
      intro vs
      induction vs with
      | nil =>
          intro tys _ hA
          cases tys with
          | nil => rfl
          | cons _ _ => cases hA
      | cons v vs ih =>
          intro tys hSub hA
          cases tys with
          | nil => cases hA
          | cons t ts =>
              dsimp only [List.map, checkArgsMatch] at hA
              dsimp only [checkOpenArgsMatch]
              have hv := bool_and_left hA
              have hvs := bool_and_right hA
              let ⟨mty, sp, hCl, hSup, hEv⟩ :=
                hPerMem t (hSub t (List.Mem.head ts))
              rw [toClosedMirTy?_eraseOpenTy hCl] at hv
              have hv' := checkVal_erased_to_checkOpenVal prog hRegWf env σ
                paramSpecs paramInvs hLenEq hMap t mty sp v hCl hSup hEv hv
              exact bool_and_eq_true hv'
                (ih ts (fun u hu => hSub u (List.Mem.tail t hu)) hvs)
    exact hAux args ((ob.locals.drop 1).take ob.argumentCount)
      (fun t ht => list_drop_take_mem ob.locals 1 ob.argumentCount t ht)
      hValid
  have hLenArgs : args.length = ((ob.locals.drop 1).take ob.argumentCount).length := by
    have hAuxLen : ∀ (vs : List Val) (ts : List MirTy),
        checkArgsMatch vs ts = true → vs.length = ts.length := by
      intro vs
      induction vs with
      | nil => intro ts h; cases ts with | nil => rfl | cons _ _ => cases h
      | cons _ _ ih =>
          intro ts h
          cases ts with
          | nil => cases h
          | cons _ ts' =>
              dsimp only [checkArgsMatch] at h
              exact congrArg Nat.succ (ih ts' (bool_and_right h))
    unfold ValidEntryArgs at hValid
    rw [hParts.1, hParts.2.1, list_map_drop, list_map_take] at hValid
    have hEq := hAuxLen args _ hValid
    rw [length_map_eq] at hEq
    exact hEq
  have hTsEq :
      { (substTypeSpecEnv env.typeSpecs paramSpecs
          (List.replicate paramSpecs.length (fun _ => True))
          (instAssocSpecs prog.traitRegistry env.typeSpecs σ)) with
        paramInvs := List.replicate paramSpecs.length (fun _ => True) } =
      substTypeSpecEnv env.typeSpecs paramSpecs
        (List.replicate paramSpecs.length (fun _ => True))
        (instAssocSpecs prog.traitRegistry env.typeSpecs σ) := rfl
  refine ⟨hChk, ?_⟩
  rw [← hTsEq]
  exact argsSatisfyParamInvs_replicate_true prog env
    (substTypeSpecEnv env.typeSpecs paramSpecs
      (List.replicate paramSpecs.length (fun _ => True))
      (instAssocSpecs prog.traitRegistry env.typeSpecs σ))
    paramSpecs.length args ((ob.locals.drop 1).take ob.argumentCount) hLenArgs

end Anneal.Generic

end
