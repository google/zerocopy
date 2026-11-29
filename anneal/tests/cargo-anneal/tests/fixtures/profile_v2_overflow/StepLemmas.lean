-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.BitVec.Lemmas
import Anneal.MirWp.V2StepShield

/-! Generic Profile v2 stepping helpers and `u8` arithmetic facts shared by the
overflow-check proofs. Stepping, frame wrappers, and fuel-free `RunsV2` come
directly from `Anneal.MirWp.V2StepShield`. -/

namespace StepLemmas

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

abbrev u8 (bits : BitVec 128) : Val := .scalar ⟨.i8, false, bits⟩
abbrev im (v : Val) : LocalSlot := .immediate (some v)
abbrev N : LocalSlot := .immediate none
abbrev D : LocalSlot := .dead

/-- Single-frame state at statement `i` of block `b` of body `0`. -/
abbrev st (b i : Nat) (l : List LocalSlot) (cm : CallerMemory)
    (m : MemoryState) : State :=
  stateV2 (frameV2 0 b i l) cm m

/-- Entry state of `body` for a query it accepts. -/
theorem initStateV2_ok {p : Program} {body : Body} {args : List Val}
    {cm : CallerMemory}
    (hPW : Nat.beq p.pointerWidthBits 64 = true)
    (hPV : Nat.beq p.mirProfileVersion 2 = true)
    (hEntry : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body)
    (hNonEmpty : body.basicBlocks.isEmpty = false)
    (hArgLt : Nat.blt body.argumentCount body.locals.length = true)
    (hSto : storageAnnotationsInBounds body = true)
    (hDiscr : discriminantTypesValidV2 body = true)
    (hCast : castTypesValid body = true)
    (hLocs : body.locals.all isSupportedV2LocalTy = true)
    (hValid : ValidEntryArgsV2 body ⟨args, cm⟩)
    (hAct : assertConditionTypesValid body = true := by decide) :
    initStateV2 p ⟨args, cm⟩ = .ok (stateV2 (frameV2 p.entryDefId 0 0
      (initLocalsLoop body args 0 body.locals)) cm
      (entryMemoryForArgsV2 cm ((body.locals.drop 1).take body.argumentCount)
        args)) := by
  let ⟨hCM, hArgs, hRefs, hDisj⟩ := hValid
  exact Anneal.MirWp.initStateV2_ok_of hPW hPV hCM hEntry hNonEmpty hArgLt
    hSto hDiscr hCast hAct hLocs hArgs hRefs hDisj

/-! ## `u8` values -/

theorem checkVal_u8 {bits : BitVec 128} (hT : truncateBits .i8 bits = bits) :
    checkValV2 (u8 bits) (.int .i8 false) = true :=
  checkVal_int_iff.mpr ⟨bits, rfl, hT⟩

/-- A query accepted by a `fn(u8)` body passes a single truncated `u8`. -/
theorem args_u8 {args : List Val}
    (h : checkArgsMatchV2 args [.int .i8 false] = true) :
    ∃ bits, args = [u8 bits] ∧ truncateBits .i8 bits = bits := by
  let ⟨v, hEq, hv⟩ := checkArgsMatchV2_singleton_inv h
  subst hEq
  cases v with
  | scalar sv =>
    let ⟨bits, hSv, hT⟩ := checkVal_int_iff.mp hv
    exact ⟨bits, by rw [hSv], hT⟩
  | optionVal o => cases o <;> cases hv
  | boxPtr _ o => cases o <;> cases hv
  | _ => cases hv

theorem decode_u8 {bits : BitVec 128} (hT : truncateBits .i8 bits = bits) :
    decodeScalar ⟨.i8, false, bits⟩ = Int.ofNat bits.toNat := by
  change Int.ofNat (truncateBits .i8 bits).toNat = _
  rw [hT]

theorem bvOfInt_ofNat (k : Nat) :
    bvOfInt 128 (Int.ofNat k) = BitVec.ofNat 128 k := by
  apply bitVec_eq_of_toNat_eq
  change Nat.mod (Nat.mod k (Nat.pow 2 128)) (2 ^ 128) = Nat.mod k (2 ^ 128)
  exact Nat.mod_mod k (2 ^ 128)

theorem truncateScalar_u8 {k : Nat} (h : k < 256) :
    truncateScalar .i8 false (Int.ofNat k) =
      .ok (⟨.i8, false, BitVec.ofNat 128 k⟩, false) := by
  unfold truncateScalar
  rw [ite_bool_false rfl]
  dsimp only
  rw [bvOfInt_ofNat, truncateBits_ofNat_of_lt .i8 h, bne_self_eq_false]

/-- `AddWithOverflow(x, 1)` on a `u8` that does not overflow. -/
theorem addWithOverflow_u8 {bits : BitVec 128}
    (hT : truncateBits .i8 bits = bits) (hLt : bits.toNat + 1 < 256) :
    evalBinOp .addWithOverflow (u8 bits) (u8 1#128) =
      .ok (.tuple [u8 (BitVec.ofNat 128 (bits.toNat + 1)), .bool false]) := by
  have hNotNeg : ¬ (Int.ofNat (bits.toNat + 1) < 0) := fun h => nomatch h
  have hNotGe :
      ¬ (Int.ofNat (bits.toNat + 1) ≥ HPow.hPow (2 : Int) 128) := by
    intro h
    have h' : Int.ofNat (2 ^ 128) ≤ Int.ofNat (bits.toNat + 1) := h
    exact Nat.not_le_of_gt (Nat.lt_trans hLt (by decide)) (Int.ofNat_le.mp h')
  have hOne : decodeScalar ⟨.i8, false, 1#128⟩ = Int.ofNat 1 := rfl
  have hAdd :
      Int.ofNat bits.toNat + Int.ofNat 1 = Int.ofNat (bits.toNat + 1) := rfl
  unfold evalBinOp evalArithOp
  dsimp only
  rw [decode_u8 hT, hOne, hAdd, truncateScalar_u8 hLt,
    decide_eq_false hNotNeg, decide_eq_false hNotGe]
  rfl

/-- Wrapping `Add(x, 1)` on a `u8`. -/
theorem add_u8 {bits : BitVec 128} (hT : truncateBits .i8 bits = bits)
    (hLt : bits.toNat < 256) :
    evalBinOp .add (u8 bits) (u8 1#128) =
      .ok (u8 (BitVec.ofNat 128 ((bits.toNat + 1) % 256))) := by
  have hOne : decodeScalar ⟨.i8, false, 1#128⟩ = Int.ofNat 1 := rfl
  have hAdd :
      Int.ofNat bits.toNat + Int.ofNat 1 = Int.ofNat (bits.toNat + 1) := rfl
  have h1 : bits.toNat + 1 < 2 ^ 128 :=
    Nat.lt_trans (Nat.succ_lt_succ hLt) (by decide)
  have h2 : (bits.toNat + 1) % 256 < 2 ^ 128 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [evalBinOp_unsigned_add, decode_u8 hT, hOne, hAdd, bvOfInt_ofNat]
  have hEq : truncateBits .i8 (BitVec.ofNat 128 (bits.toNat + 1)) =
      BitVec.ofNat 128 ((bits.toNat + 1) % 256) := by
    apply bitVec_eq_of_toNat_eq
    rw [toNat_truncateBits]
    change (bits.toNat + 1) % 2 ^ 128 % 256 =
      (bits.toNat + 1) % 256 % 2 ^ 128
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  rw [hEq]

end StepLemmas
