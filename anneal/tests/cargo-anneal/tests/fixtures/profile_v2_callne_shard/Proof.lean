-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Spec
import Expected
import Anneal.MirWp.V2ReturnMem
import Anneal.MirWp.V2StepShield

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! `CrateTheoremV2` for a crate that capture shards and reorders. After the
reorder the bodies are: 0 `<Tag as AaaFake>::fake_eq`, 1
`<Tag as PartialEq>::eq`, 2-19 `fake_caller_00` .. `fake_caller_17` (one
lemma, `fake_caller_correct`), and 20 `tag_ne`. `eq_run` steps body 1 under
arbitrary caller frames, so it serves both `eq` as an entry point and the
callee of `tag_ne`'s `callNe`. That `callNe` must name body 1: the step that
pushes the callee frame (`evalCallV2_ok_imm` with `calleeBody := eqBody`) does
not elaborate against any other body. -/

/-! ## Reference Helper -/

theorem checkValV2_ref_ptr_inv {reqMut : Mutability} {pt : MirTy}
    {hNonSlice : ∀ elem, pt ≠ .slice elem} {v : Val}
    (h : checkValV2 v (.ref reqMut pt) = true)
    (hNonStr : pt ≠ .str := by intro h; cases h) :
    ∃ p : PtrVal, v = .ptr p ∧ p.width = .isize := by
  cases pt with
  | slice elem => exact absurd rfl (hNonSlice elem)
  | str => exact absurd rfl hNonStr
  | _ =>
    cases v with
    | ptr p =>
      cases p with
      | mk aid off pw =>
        unfold checkValV2 at h
        dsimp only at h
        cases hW : IntWidth.beq pw .isize with
        | false =>
          rw [hW] at h
          cases h
        | true =>
          have hEqW : pw = .isize := by cases pw <;> first | rfl | cases hW
          exact ⟨⟨aid, off, pw⟩, rfl, hEqW⟩
    | _ => first | cases h | (rename_i o; cases o <;> cases h)

/-! ## `Tag` -/

abbrev tagE : EnumTy :=
  { id := 933338508
    discrWidth := .isize
    discrSigned := true
    tagRepr := .scalar .i8 false
    discriminants := [0, 1] }

abbrev tagTy : MirTy := .enum tagE

abbrev refTagTy : MirTy := .ref .shared tagTy

abbrev im (v : Val) : LocalSlot := .immediate (some v)
abbrev N : LocalSlot := .immediate none
abbrev D : LocalSlot := .dead

/-! ## Entry Argument Inversion -/

theorem checkValV2_tag_inv {v : Val} (h : checkValV2 v tagTy = true) :
    ∃ x : Nat, v = .enumVal tagE x ∧ (x = 0 ∨ x = 1) := by
  have h1 : checkVal v tagTy = true := by
    cases v with
    | enumVal e x => unfold checkValV2 at h; exact h
    | _ => first | cases h | (rename_i o; cases o <;> cases h)
  let ⟨_, idx, hv⟩ := checkVal_enum_iff.mp h1
  refine ⟨idx.val, hv, ?_⟩
  match idx with
  | ⟨0, _⟩ => exact .inl rfl
  | ⟨1, _⟩ => exact .inr rfl
  | ⟨n + 2, hn⟩ => exact absurd hn (Nat.not_lt.mpr (Nat.le_add_left 2 n))

theorem tag_val_args_inv {body : Body} {q : Query}
    (hParams : (body.locals.drop 1).take body.argumentCount = [tagTy, tagTy])
    (hValid : ValidEntryArgsV2 body q) :
    ∃ x y : Nat, q.args = [.enumVal tagE x, .enumVal tagE y] ∧
      (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) := by
  let ⟨_, hArgs, _, _⟩ := hValid
  change checkArgsMatchV2 q.args ((body.locals.drop 1).take body.argumentCount) = true at hArgs
  rw [hParams] at hArgs
  let ⟨v0, v1, hList, hV0, hV1⟩ := checkArgsMatchV2_pair_inv hArgs
  let ⟨x, hx, hx01⟩ := checkValV2_tag_inv hV0
  let ⟨y, hy, hy01⟩ := checkValV2_tag_inv hV1
  subst hx; subst hy
  exact ⟨x, y, hList, hx01, hy01⟩

theorem tag_ref_args_inv {body : Body} {q : Query}
    (hParams : (body.locals.drop 1).take body.argumentCount = [refTagTy, refTagTy])
    (hValid : ValidEntryArgsV2 body q) :
    ∃ pa pb : PtrVal,
      q.args = [.ptr pa, .ptr pb] ∧
      checkValV2 (.ptr pa) refTagTy = true ∧
      checkValV2 (.ptr pb) refTagTy = true ∧
      refValidInMem (entryMemoryWithCaller q.callerMem) .shared tagTy (.ptr pa) = .ok () ∧
      refValidInMem (entryMemoryWithCaller q.callerMem) .shared tagTy (.ptr pb) = .ok () := by
  let ⟨_, hArgs, hRefs, _⟩ := hValid
  change checkArgsMatchV2 q.args ((body.locals.drop 1).take body.argumentCount) = true at hArgs
  change refsValidInMemList (entryMemoryWithCaller q.callerMem)
    ((body.locals.drop 1).take body.argumentCount) q.args = true at hRefs
  rw [hParams] at hArgs hRefs
  let ⟨v0, v1, hList, hV0, hV1⟩ := checkArgsMatchV2_pair_inv hArgs
  let ⟨pa, hva, _⟩ := checkValV2_ref_ptr_inv (hNonSlice := fun _ h => by cases h) hV0
  let ⟨pb, hvb, _⟩ := checkValV2_ref_ptr_inv (hNonSlice := fun _ h => by cases h) hV1
  subst hva; subst hvb
  rw [hList] at hRefs
  dsimp only [refsValidInMemList, refsValidInMem] at hRefs
  cases hRA : refValidInMem (entryMemoryWithCaller q.callerMem) .shared tagTy (.ptr pa) with
  | error _ => rw [hRA] at hRefs; cases hRefs
  | ok u =>
    rw [hRA] at hRefs
    cases hRB : refValidInMem (entryMemoryWithCaller q.callerMem) .shared tagTy (.ptr pb) with
    | error _ => rw [hRB] at hRefs; cases hRefs
    | ok u' => cases u; cases u'; exact ⟨pa, pb, hList, hV0, hV1, hRA, hRB⟩

/-! ## `Tag` Pointee Reads -/

noncomputable def tagValB : Val → Bool
  | .enumVal e x => EnumTy.beq e tagE && (Nat.beq x 0 || Nat.beq x 1)
  | _ => false

theorem decode_tag_byte_all : ∀ n, n < 256 →
    (match decodeValV2 profileV2TargetEndian tagTy [.init (UInt8.ofNat n) none] with
     | .ok (some v) => tagValB v
     | _ => true) = true := by
  decide +kernel

theorem tagValB_true {v : Val} (h : tagValB v = true) :
    v = .enumVal tagE 0 ∨ v = .enumVal tagE 1 := by
  cases v
  case enumVal e x =>
    change (EnumTy.beq e tagE && (Nat.beq x 0 || Nat.beq x 1)) = true at h
    cases hE : EnumTy.beq e tagE with
    | false => rw [hE] at h; cases h
    | true =>
      rw [hE] at h
      have he := EnumTy.beq_iff.mp hE
      subst he
      cases h0 : Nat.beq x 0 with
      | true => exact .inl (by rw [Nat.eq_of_beq_eq_true h0])
      | false =>
        rw [h0] at h
        change Nat.beq x 1 = true at h
        exact .inr (by rw [Nat.eq_of_beq_eq_true h])
  all_goals cases h

theorem uint8_eq_ofNat_toNat (b : UInt8) : b = UInt8.ofNat b.toNat := by
  cases b with
  | ofBitVec bv =>
    change UInt8.ofBitVec bv = UInt8.ofBitVec (BitVec.ofNat 8 bv.toNat)
    apply congrArg UInt8.ofBitVec
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt bv.isLt).symm

theorem decode_tag_single {x : AllocByte} {v : Val}
    (h : decodeValV2 profileV2TargetEndian tagTy [x] = .ok (some v)) :
    v = .enumVal tagE 0 ∨ v = .enumVal tagE 1 := by
  cases x with
  | uninit => cases h
  | init b prov =>
    have hN := decode_tag_byte_all b.toNat b.toBitVec.isLt
    have h' : decodeValV2 profileV2TargetEndian tagTy
        [.init (UInt8.ofNat b.toNat) none] = .ok (some v) := by
      rw [← uint8_eq_ofNat_toNat b]
      exact h
    rw [h'] at hN
    exact tagValB_true hN

theorem layoutOfTyV2_tag : layoutOfTyV2 tagTy = some ⟨1, 0⟩ := rfl

theorem drop_take_one_of_lt {α : Type} :
    ∀ (off : Nat) (bs : List α), off < bs.length →
      ∃ x, (bs.drop off).take 1 = [x]
  | 0, [], h => absurd h (Nat.not_lt_zero _)
  | 0, x :: _, _ => ⟨x, rfl⟩
  | _ + 1, [], h => absurd h (Nat.not_lt_zero _)
  | k + 1, _ :: tl, h => drop_take_one_of_lt k tl (Nat.lt_of_succ_lt_succ h)

/-- A valid shared `&Tag` points at a live byte that loads as one of the two
`Tag` variants. -/
theorem tag_load_of_refValid {m : MemoryState} {p : PtrVal}
    (hRef : refValidInMem m .shared tagTy (.ptr p) = .ok ()) :
    ∃ (aid : AllocId) (v : Val), p.allocId = some aid ∧
      loadIndirectV2 m tagTy ⟨aid, p.offsetBytes.toNat⟩ = .ok (some v) ∧
      (v = .enumVal tagE 0 ∨ v = .enumVal tagE 1) := by
  unfold refValidInMem at hRef
  rw [layoutOfTyV2_tag] at hRef
  dsimp only at hRef
  cases hAid : p.allocId with
  | none =>
    rw [hAid] at hRef
    dsimp only at hRef
    have hZ : (Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 1) = true := by
      cases Nat.beq p.offsetBytes.toNat 0 <;> rfl
    rw [hZ] at hRef
    cases hRef
  | some aid =>
    rw [hAid] at hRef
    dsimp only at hRef
    cases hFind : findAllocation aid m.allocations with
    | none => rw [hFind] at hRef; cases hRef
    | some a =>
      rw [hFind] at hRef
      dsimp only at hRef
      cases hBad : (!a.live || !isInBounds a p.offsetBytes.toNat 1 ||
          !isAligned a p.offsetBytes.toNat 0) with
      | true => rw [hBad] at hRef; cases hRef
      | false =>
        rw [hBad] at hRef
        rw [ite_bool_false] at hRef; rotate_left; rfl
        dsimp only [Mutability.beq] at hRef
        cases hDec : decodeValV2 profileV2TargetEndian tagTy
            ((a.bytes.drop p.offsetBytes.toNat).take 1) with
        | error k => rw [hDec] at hRef; cases hRef
        | ok ov =>
          cases ov with
          | none => rw [hDec] at hRef; cases hRef
          | some v =>
            refine ⟨aid, v, rfl, ?_, ?_⟩
            · unfold loadIndirectV2
              rw [layoutOfTyV2_tag]
              dsimp only
              unfold readBytes
              rw [hFind]
              dsimp only
              rw [ite_bool_false (rfl : Nat.beq 1 0 = false), ite_bool_false hBad]
              exact hDec
            · have hInB : isInBounds a p.offsetBytes.toNat 1 = true := by
                cases hI : isInBounds a p.offsetBytes.toNat 1 with
                | true => rfl
                | false =>
                  rw [hI, Bool.not_false, Bool.or_true, Bool.true_or] at hBad
                  cases hBad
              have hLt : p.offsetBytes.toNat < a.bytes.length :=
                Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_ble_eq_true hInB)
              let ⟨x, hx⟩ := drop_take_one_of_lt _ _ hLt
              rw [hx] at hDec
              exact decode_tag_single hDec

/-! ## Body 1: `<Tag as PartialEq>::eq` -/

abbrev eqBody : Body := Captured.Shard_000.body_1

abbrev eqFr (b i : Nat) (l : List LocalSlot) (rd : Option Place)
    (rt : Option BasicBlockId) : FrameState :=
  { defId := 1, blockIdx := b, stmtIdx := i, locals := l,
    retDst? := rd, retTarget? := rt }

theorem eq_stmt {e b i : Nat} {l : List LocalSlot} {rd : Option Place}
    {rt : Option BasicBlockId} {f' : FrameState} {callers : List FrameState}
    {cm cm' : CallerMemory} {m m' : MemoryState} {bb : BasicBlock} {stmt : StatementKind}
    (hBB : Trusted.MirSemantics.getElem? eqBody.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = some stmt)
    (hEval : evalStatementV2 eqBody (eqFr b i l rd rt) m cm stmt = .step (stateV2 f' cm' m')) :
    evalStepV2 (entryProgForBody Captured.program e) (stackStateV2 (eqFr b i l rd rt :: callers) cm m) =
      .step (stackStateV2 (f' :: callers) cm' m') :=
  evalStepV2_stmt_callers rfl hBB hStmt hEval

theorem eq_term {e b i : Nat} {l : List LocalSlot} {rd : Option Place}
    {rt : Option BasicBlockId} {f' : FrameState} {callers : List FrameState}
    {cm cm' : CallerMemory} {m m' : MemoryState} {bb : BasicBlock}
    (hBB : Trusted.MirSemantics.getElem? eqBody.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hLen : Nat.beq i bb.statements.length = true)
    (hT : (∃ t, bb.terminator = .goto t) ∨ (∃ o ts, bb.terminator = .switchInt o ts))
    (hEval : evalTerminatorV2 eqBody bb (eqFr b i l rd rt) m cm .unwind false false =
      .step (stateV2 f' cm' m')) :
    evalStepV2 (entryProgForBody Captured.program e) (stackStateV2 (eqFr b i l rd rt :: callers) cm m) =
      .step (stackStateV2 (f' :: callers) cm' m') :=
  evalStepV2_term_callers rfl hBB hStmt hLen hT hEval

/-- Runs `<Tag as PartialEq>::eq` from its entry locals, in any caller context,
to its final `return` with `_0 = (va == vb)`. -/
theorem eq_run (e : Nat) {callers : List FrameState} {cm : CallerMemory} {mem : MemoryState}
    {rd : Option Place} {rt : Option BasicBlockId}
    {pa pb : PtrVal} {ida idb : AllocId} {va vb : Nat}
    (hV0 : checkValV2 (.ptr pa) refTagTy = true)
    (hV1 : checkValV2 (.ptr pb) refTagTy = true)
    (hRA : refValidInMem mem .shared tagTy (.ptr pa) = .ok ())
    (hRB : refValidInMem mem .shared tagTy (.ptr pb) = .ok ())
    (hPaId : pa.allocId = some ida) (hPbId : pb.allocId = some idb)
    (hLoadA : loadIndirectV2 mem tagTy ⟨ida, pa.offsetBytes.toNat⟩ = .ok (some (.enumVal tagE va)))
    (hLoadB : loadIndirectV2 mem tagTy ⟨idb, pb.offsetBytes.toNat⟩ = .ok (some (.enumVal tagE vb)))
    (hva : va = 0 ∨ va = 1) (hvb : vb = 0 ∨ vb = 1)
    {post : TerminalOut → Prop}
    (hK : ∀ l : List LocalSlot,
      Trusted.MirSemantics.getElem? l 0 = some (im (.bool (Nat.beq va vb))) →
      deallocateFrameLocalsV2 mem l = .ok mem →
      RunsV2 (entryProgForBody Captured.program e) post
        (stackStateV2 (eqFr 5 1 l rd rt :: callers) cm mem)) :
    RunsV2 (entryProgForBody Captured.program e) post
      (stackStateV2 (eqFr 0 0 [N, im (.ptr pa), im (.ptr pb), D, D, D, N, N, N, N, N, N] rd rt :: callers)
        cm mem) := by
  -- bb0 stmt 0..1: storageLive 3, storageLive 4
  refine runsV2_step (eq_stmt rfl rfl rfl) ?_
  refine runsV2_step (eq_stmt rfl rfl rfl) ?_
  -- bb0 stmt 2: _4 = useRetag (copy _1)
  refine runsV2_step (eq_stmt rfl rfl (by
    dsimp only [evalStatementV2, resolvePlaceDestV2,
      resolveIndexProjsV2, consResolvedProjV2, placeStaticTyV2,
      stepProjectedTyV2, placeProjectedTyV2, evalRvalueV2, evalOperandToSlotV2,
      eqBody, Captured.Shard_000.body_1, Trusted.MirSemantics.getElem?]
    rw [readPlaceV2_copy_local (by rfl) (by rfl) (by decide)]
    try dsimp only
    have hRV : refsValidInMem mem refTagTy (.ptr pa) = true := by
      dsimp only [refsValidInMem]; rw [hRA]
    repeat (first
      | rw [ite_bool_false (by rw [hRV]; rfl)]
      | (rw [ite_bool_false]; rotate_left; first | rfl | decide)
      | dsimp only)
    rw [writePlaceDestV2_immediate_ok hV0 (by rfl) (by rfl)]; rfl)) ?_
  -- bb0 stmt 3: storageLive 5
  refine runsV2_step (eq_stmt rfl rfl rfl) ?_
  -- bb0 stmt 4: _5 = useRetag (copy _2)
  refine runsV2_step (eq_stmt rfl rfl (by
    dsimp only [evalStatementV2, resolvePlaceDestV2,
      resolveIndexProjsV2, consResolvedProjV2, placeStaticTyV2,
      stepProjectedTyV2, placeProjectedTyV2, evalRvalueV2, evalOperandToSlotV2,
      eqBody, Captured.Shard_000.body_1, Trusted.MirSemantics.getElem?]
    rw [readPlaceV2_copy_local (by rfl) (by rfl) (by decide)]
    try dsimp only
    have hRV : refsValidInMem mem refTagTy (.ptr pb) = true := by
      dsimp only [refsValidInMem]; rw [hRB]
    repeat (first
      | rw [ite_bool_false (by rw [hRV]; rfl)]
      | (rw [ite_bool_false]; rotate_left; first | rfl | decide)
      | dsimp only)
    rw [writePlaceDestV2_immediate_ok hV1 (by rfl) (by rfl)]; rfl)) ?_
  -- bb0 stmt 5: _3 = (move _4, move _5)
  refine runsV2_step (eq_stmt rfl rfl (by
    dsimp only [evalStatementV2, resolvePlaceDestV2,
      resolveIndexProjsV2, consResolvedProjV2, placeStaticTyV2,
      stepProjectedTyV2, placeProjectedTyV2, evalRvalueV2, evalOperandToSlotV2,
      eqBody, Captured.Shard_000.body_1, Trusted.MirSemantics.getElem?, evalArgOperandsV2]
    rw [readPlaceV2_move_local (by rfl) (by rfl) (by decide) (by rfl)]
    dsimp only [evalArgOperandsV2, evalOperandToSlotV2]
    rw [readPlaceV2_move_local (by rfl) (by rfl) (by decide) (by rfl)]
    dsimp only [argValues]
    have hCL : checkValV2List [.ptr pa, .ptr pb] [refTagTy, refTagTy] = true := by
      dsimp only [checkValV2List]; rw [hV0, hV1]; rfl
    have hChkTuple : checkValV2 (.tuple [.ptr pa, .ptr pb]) (.tuple [refTagTy, refTagTy]) = true := by
      unfold checkValV2; exact hCL
    simp only [hCL]
    repeat (first
      | (rw [ite_bool_false]; rotate_left; first | rfl | decide)
      | dsimp only)
    rw [writePlaceDestV2_immediate_ok hChkTuple (by rfl) (by rfl)]; rfl)) ?_
  -- bb0 stmt 6..8: storageDead 5, storageDead 4, nop
  refine runsV2_step (eq_stmt rfl rfl rfl) ?_
  refine runsV2_step (eq_stmt rfl rfl rfl) ?_
  refine runsV2_step (eq_stmt rfl rfl rfl) ?_
  -- bb0 stmt 9: _9 = copy (_3.0)
  refine runsV2_step (eq_stmt rfl rfl (by
      dsimp only [evalStatementV2, resolvePlaceDestV2,
      resolveIndexProjsV2, consResolvedProjV2, placeStaticTyV2,
      stepProjectedTyV2, placeProjectedTyV2, evalRvalueV2, evalOperandToSlotV2,
      eqBody, Captured.Shard_000.body_1, Trusted.MirSemantics.getElem?, readPlaceV2, projectValFieldV2, projectOneElemV2]
      repeat (first
        | (rw [ite_bool_false]; rotate_left; first | rfl | decide)
        | dsimp only)
      rw [writePlaceDestV2_immediate_ok hV0 (by rfl) (by rfl)]; rfl)) ?_
  rcases hva with rfl | rfl <;> rcases hvb with rfl | rfl
  · -- (A, A): bb0 -> bb2 -> bb4 -> bb5
    refine runsV2_step (eq_stmt rfl rfl (by
      dsimp only [evalStatementV2, resolvePlaceDestV2,
      resolveIndexProjsV2, consResolvedProjV2, placeStaticTyV2,
      stepProjectedTyV2, placeProjectedTyV2, evalRvalueV2, evalOperandToSlotV2,
      eqBody, Captured.Shard_000.body_1, Trusted.MirSemantics.getElem?, readPlaceV2]
      repeat (first
        | (rw [ite_bool_false]; rotate_left; first | rfl | decide)
        | (rw [ite_bool_true]; rotate_left; first | rfl | decide)
        | rw [layoutOfTyV2_tag]
        | rw [hPaId]
        | rw [hLoadA]
        | dsimp only [evalDiscriminantOfVal]
        | dsimp only)
      try (first | rw [ite_prop_true (by decide)] | rw [ite_prop_false (by decide)])
      try dsimp only [Trusted.MirSemantics.getElem?]
      rw [writePlaceDestV2_immediate_ok (by decide) (by rfl) (by rfl)]; rfl)) ?_
    refine runsV2_step (eq_term rfl rfl rfl (.inr ⟨_, _, rfl⟩) rfl) ?_
    refine runsV2_step (eq_stmt rfl rfl (by
      dsimp only [evalStatementV2, resolvePlaceDestV2,
      resolveIndexProjsV2, consResolvedProjV2, placeStaticTyV2,
      stepProjectedTyV2, placeProjectedTyV2, evalRvalueV2, evalOperandToSlotV2,
      eqBody, Captured.Shard_000.body_1, Trusted.MirSemantics.getElem?, readPlaceV2, projectValFieldV2, projectOneElemV2]
      repeat (first
        | (rw [ite_bool_false]; rotate_left; first | rfl | decide)
        | dsimp only)
      rw [writePlaceDestV2_immediate_ok hV1 (by rfl) (by rfl)]; rfl)) ?_
    refine runsV2_step (eq_stmt rfl rfl (by
      dsimp only [evalStatementV2, resolvePlaceDestV2,
      resolveIndexProjsV2, consResolvedProjV2, placeStaticTyV2,
      stepProjectedTyV2, placeProjectedTyV2, evalRvalueV2, evalOperandToSlotV2,
      eqBody, Captured.Shard_000.body_1, Trusted.MirSemantics.getElem?, readPlaceV2]
      repeat (first
        | (rw [ite_bool_false]; rotate_left; first | rfl | decide)
        | (rw [ite_bool_true]; rotate_left; first | rfl | decide)
        | rw [layoutOfTyV2_tag]
        | rw [hPbId]
        | rw [hLoadB]
        | dsimp only [evalDiscriminantOfVal]
        | dsimp only)
      try (first | rw [ite_prop_true (by decide)] | rw [ite_prop_false (by decide)])
      try dsimp only [Trusted.MirSemantics.getElem?]
      rw [writePlaceDestV2_immediate_ok (by decide) (by rfl) (by rfl)]; rfl)) ?_
    refine runsV2_step (eq_term rfl rfl rfl (.inr ⟨_, _, rfl⟩) rfl) ?_
    refine runsV2_step (eq_stmt rfl rfl rfl) ?_
    refine runsV2_step (eq_term rfl rfl rfl (.inl ⟨_, rfl⟩) rfl) ?_
    refine runsV2_step (eq_stmt rfl rfl rfl) ?_
    exact hK _ rfl rfl
  · -- (A, B): bb0 -> bb2 -> bb1 -> bb5
    refine runsV2_step (eq_stmt rfl rfl (by
      dsimp only [evalStatementV2, resolvePlaceDestV2,
      resolveIndexProjsV2, consResolvedProjV2, placeStaticTyV2,
      stepProjectedTyV2, placeProjectedTyV2, evalRvalueV2, evalOperandToSlotV2,
      eqBody, Captured.Shard_000.body_1, Trusted.MirSemantics.getElem?, readPlaceV2]
      repeat (first
        | (rw [ite_bool_false]; rotate_left; first | rfl | decide)
        | (rw [ite_bool_true]; rotate_left; first | rfl | decide)
        | rw [layoutOfTyV2_tag]
        | rw [hPaId]
        | rw [hLoadA]
        | dsimp only [evalDiscriminantOfVal]
        | dsimp only)
      try (first | rw [ite_prop_true (by decide)] | rw [ite_prop_false (by decide)])
      try dsimp only [Trusted.MirSemantics.getElem?]
      rw [writePlaceDestV2_immediate_ok (by decide) (by rfl) (by rfl)]; rfl)) ?_
    refine runsV2_step (eq_term rfl rfl rfl (.inr ⟨_, _, rfl⟩) rfl) ?_
    refine runsV2_step (eq_stmt rfl rfl (by
      dsimp only [evalStatementV2, resolvePlaceDestV2,
      resolveIndexProjsV2, consResolvedProjV2, placeStaticTyV2,
      stepProjectedTyV2, placeProjectedTyV2, evalRvalueV2, evalOperandToSlotV2,
      eqBody, Captured.Shard_000.body_1, Trusted.MirSemantics.getElem?, readPlaceV2, projectValFieldV2, projectOneElemV2]
      repeat (first
        | (rw [ite_bool_false]; rotate_left; first | rfl | decide)
        | dsimp only)
      rw [writePlaceDestV2_immediate_ok hV1 (by rfl) (by rfl)]; rfl)) ?_
    refine runsV2_step (eq_stmt rfl rfl (by
      dsimp only [evalStatementV2, resolvePlaceDestV2,
      resolveIndexProjsV2, consResolvedProjV2, placeStaticTyV2,
      stepProjectedTyV2, placeProjectedTyV2, evalRvalueV2, evalOperandToSlotV2,
      eqBody, Captured.Shard_000.body_1, Trusted.MirSemantics.getElem?, readPlaceV2]
      repeat (first
        | (rw [ite_bool_false]; rotate_left; first | rfl | decide)
        | (rw [ite_bool_true]; rotate_left; first | rfl | decide)
        | rw [layoutOfTyV2_tag]
        | rw [hPbId]
        | rw [hLoadB]
        | dsimp only [evalDiscriminantOfVal]
        | dsimp only)
      try (first | rw [ite_prop_true (by decide)] | rw [ite_prop_false (by decide)])
      try dsimp only [Trusted.MirSemantics.getElem?]
      rw [writePlaceDestV2_immediate_ok (by decide) (by rfl) (by rfl)]; rfl)) ?_
    refine runsV2_step (eq_term rfl rfl rfl (.inr ⟨_, _, rfl⟩) rfl) ?_
    refine runsV2_step (eq_stmt rfl rfl rfl) ?_
    refine runsV2_step (eq_term rfl rfl rfl (.inl ⟨_, rfl⟩) rfl) ?_
    refine runsV2_step (eq_stmt rfl rfl rfl) ?_
    exact hK _ rfl rfl
  · -- (B, A): bb0 -> bb3 -> bb1 -> bb5
    refine runsV2_step (eq_stmt rfl rfl (by
      dsimp only [evalStatementV2, resolvePlaceDestV2,
      resolveIndexProjsV2, consResolvedProjV2, placeStaticTyV2,
      stepProjectedTyV2, placeProjectedTyV2, evalRvalueV2, evalOperandToSlotV2,
      eqBody, Captured.Shard_000.body_1, Trusted.MirSemantics.getElem?, readPlaceV2]
      repeat (first
        | (rw [ite_bool_false]; rotate_left; first | rfl | decide)
        | (rw [ite_bool_true]; rotate_left; first | rfl | decide)
        | rw [layoutOfTyV2_tag]
        | rw [hPaId]
        | rw [hLoadA]
        | dsimp only [evalDiscriminantOfVal]
        | dsimp only)
      try (first | rw [ite_prop_true (by decide)] | rw [ite_prop_false (by decide)])
      try dsimp only [Trusted.MirSemantics.getElem?]
      rw [writePlaceDestV2_immediate_ok (by decide) (by rfl) (by rfl)]; rfl)) ?_
    refine runsV2_step (eq_term rfl rfl rfl (.inr ⟨_, _, rfl⟩) rfl) ?_
    refine runsV2_step (eq_stmt rfl rfl (by
      dsimp only [evalStatementV2, resolvePlaceDestV2,
      resolveIndexProjsV2, consResolvedProjV2, placeStaticTyV2,
      stepProjectedTyV2, placeProjectedTyV2, evalRvalueV2, evalOperandToSlotV2,
      eqBody, Captured.Shard_000.body_1, Trusted.MirSemantics.getElem?, readPlaceV2, projectValFieldV2, projectOneElemV2]
      repeat (first
        | (rw [ite_bool_false]; rotate_left; first | rfl | decide)
        | dsimp only)
      rw [writePlaceDestV2_immediate_ok hV1 (by rfl) (by rfl)]; rfl)) ?_
    refine runsV2_step (eq_stmt rfl rfl (by
      dsimp only [evalStatementV2, resolvePlaceDestV2,
      resolveIndexProjsV2, consResolvedProjV2, placeStaticTyV2,
      stepProjectedTyV2, placeProjectedTyV2, evalRvalueV2, evalOperandToSlotV2,
      eqBody, Captured.Shard_000.body_1, Trusted.MirSemantics.getElem?, readPlaceV2]
      repeat (first
        | (rw [ite_bool_false]; rotate_left; first | rfl | decide)
        | (rw [ite_bool_true]; rotate_left; first | rfl | decide)
        | rw [layoutOfTyV2_tag]
        | rw [hPbId]
        | rw [hLoadB]
        | dsimp only [evalDiscriminantOfVal]
        | dsimp only)
      try (first | rw [ite_prop_true (by decide)] | rw [ite_prop_false (by decide)])
      try dsimp only [Trusted.MirSemantics.getElem?]
      rw [writePlaceDestV2_immediate_ok (by decide) (by rfl) (by rfl)]; rfl)) ?_
    refine runsV2_step (eq_term rfl rfl rfl (.inr ⟨_, _, rfl⟩) rfl) ?_
    refine runsV2_step (eq_stmt rfl rfl rfl) ?_
    refine runsV2_step (eq_term rfl rfl rfl (.inl ⟨_, rfl⟩) rfl) ?_
    refine runsV2_step (eq_stmt rfl rfl rfl) ?_
    exact hK _ rfl rfl
  · -- (B, B): bb0 -> bb3 -> bb4 -> bb5
    refine runsV2_step (eq_stmt rfl rfl (by
      dsimp only [evalStatementV2, resolvePlaceDestV2,
      resolveIndexProjsV2, consResolvedProjV2, placeStaticTyV2,
      stepProjectedTyV2, placeProjectedTyV2, evalRvalueV2, evalOperandToSlotV2,
      eqBody, Captured.Shard_000.body_1, Trusted.MirSemantics.getElem?, readPlaceV2]
      repeat (first
        | (rw [ite_bool_false]; rotate_left; first | rfl | decide)
        | (rw [ite_bool_true]; rotate_left; first | rfl | decide)
        | rw [layoutOfTyV2_tag]
        | rw [hPaId]
        | rw [hLoadA]
        | dsimp only [evalDiscriminantOfVal]
        | dsimp only)
      try (first | rw [ite_prop_true (by decide)] | rw [ite_prop_false (by decide)])
      try dsimp only [Trusted.MirSemantics.getElem?]
      rw [writePlaceDestV2_immediate_ok (by decide) (by rfl) (by rfl)]; rfl)) ?_
    refine runsV2_step (eq_term rfl rfl rfl (.inr ⟨_, _, rfl⟩) rfl) ?_
    refine runsV2_step (eq_stmt rfl rfl (by
      dsimp only [evalStatementV2, resolvePlaceDestV2,
      resolveIndexProjsV2, consResolvedProjV2, placeStaticTyV2,
      stepProjectedTyV2, placeProjectedTyV2, evalRvalueV2, evalOperandToSlotV2,
      eqBody, Captured.Shard_000.body_1, Trusted.MirSemantics.getElem?, readPlaceV2, projectValFieldV2, projectOneElemV2]
      repeat (first
        | (rw [ite_bool_false]; rotate_left; first | rfl | decide)
        | dsimp only)
      rw [writePlaceDestV2_immediate_ok hV1 (by rfl) (by rfl)]; rfl)) ?_
    refine runsV2_step (eq_stmt rfl rfl (by
      dsimp only [evalStatementV2, resolvePlaceDestV2,
      resolveIndexProjsV2, consResolvedProjV2, placeStaticTyV2,
      stepProjectedTyV2, placeProjectedTyV2, evalRvalueV2, evalOperandToSlotV2,
      eqBody, Captured.Shard_000.body_1, Trusted.MirSemantics.getElem?, readPlaceV2]
      repeat (first
        | (rw [ite_bool_false]; rotate_left; first | rfl | decide)
        | (rw [ite_bool_true]; rotate_left; first | rfl | decide)
        | rw [layoutOfTyV2_tag]
        | rw [hPbId]
        | rw [hLoadB]
        | dsimp only [evalDiscriminantOfVal]
        | dsimp only)
      try (first | rw [ite_prop_true (by decide)] | rw [ite_prop_false (by decide)])
      try dsimp only [Trusted.MirSemantics.getElem?]
      rw [writePlaceDestV2_immediate_ok (by decide) (by rfl) (by rfl)]; rfl)) ?_
    refine runsV2_step (eq_term rfl rfl rfl (.inr ⟨_, _, rfl⟩) rfl) ?_
    refine runsV2_step (eq_stmt rfl rfl rfl) ?_
    refine runsV2_step (eq_term rfl rfl rfl (.inl ⟨_, rfl⟩) rfl) ?_
    refine runsV2_step (eq_stmt rfl rfl rfl) ?_
    exact hK _ rfl rfl

/-! ## Calls and Returns -/

/-- `<Tag as PartialEq>::eq` returning from the outermost frame. -/
theorem eq_return_top {e : Nat} {l : List LocalSlot} {cm : CallerMemory} {r : Bool}
    (hCM : validCallerMemory cm = true)
    (hl0 : Trusted.MirSemantics.getElem? l 0 = some (im (.bool r))) :
    evalStepV2 (entryProgForBody Captured.program e)
      (stateV2 (eqFr 5 1 l none none) cm (entryMemoryWithCaller cm)) =
      .done (.returned ⟨.bool r, cm⟩) := by
  refine evalStepV2_return_top rfl rfl rfl rfl rfl ?_
  rw [evalTerminatorV2_return_ok rfl rfl rfl hl0 rfl rfl rfl,
    extractReturnMemoryV2_entry_eq _ hCM]

theorem eq_correct (q : Query) (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q := by
  rcases tag_ref_args_inv (body := Captured.body_1) rfl hValid with
    ⟨pa, pb, hList, hV0, hV1, hRA, hRB⟩
  let ⟨hCM, _, _, _⟩ := hValid
  rcases tag_load_of_refValid hRA with ⟨ida, va, hPaId, hLoadA, hva⟩
  rcases tag_load_of_refValid hRB with ⟨idb, vb, hPbId, hLoadB, hvb⟩
  have hIdx : ∀ {v : Val}, (v = .enumVal tagE 0 ∨ v = .enumVal tagE 1) →
      ∃ i, v = .enumVal tagE i ∧ (i = 0 ∨ i = 1) := by
    intro v hv
    rcases hv with rfl | rfl
    · exact ⟨0, rfl, .inl rfl⟩
    · exact ⟨1, rfl, .inr rfl⟩
  rcases hIdx hva with ⟨ia, rfl, hia⟩
  rcases hIdx hvb with ⟨ib, rfl, hib⟩
  have hInit : initStateV2 (entryProgForBody Captured.program 1) q =
      .ok (stateV2 (frameV2 1 0 0 (initLocalsLoop Captured.body_1 q.args 0 Captured.body_1.locals))
        q.callerMem (entryMemoryWithCaller q.callerMem)) :=
    BodyCtx.initStateV2_ok_frameV2 ⟨Captured.program, 1, Captured.body_1⟩ rfl (by decide) hValid
  have hLocs : initLocalsLoop Captured.body_1 q.args 0 Captured.body_1.locals =
      [N, im (.ptr pa), im (.ptr pb), D, D, D, N, N, N, N, N, N] := by
    rw [hList]; rfl
  rw [hLocs] at hInit
  have hRuns : RunsV2 (entryProgForBody Captured.program 1)
      (fun o => o = .returned ⟨.bool (Nat.beq ia ib), q.callerMem⟩)
      (stateV2 (eqFr 0 0 [N, im (.ptr pa), im (.ptr pb), D, D, D, N, N, N, N, N, N] none none)
        q.callerMem (entryMemoryWithCaller q.callerMem)) :=
    eq_run 1 (callers := []) hV0 hV1 hRA hRB hPaId hPbId hLoadA hLoadB hia hib
      (fun _ hl0 _ => runsV2_done (eq_return_top hCM hl0) rfl)
  exact (wellFormed_and_behaviorV2_of_runsV2 hInit hRuns).1

/-! ## Body 0: `<Tag as AaaFake>::fake_eq` -/

theorem fake_eq_correct (q : Query) (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q := by
  rcases tag_ref_args_inv (body := Captured.body_0) rfl hValid with
    ⟨pa, pb, hList, _, _, _, _⟩
  let ⟨hCM, _, _, _⟩ := hValid
  have hB0 : Trusted.MirSemantics.getElem? (entryProgForBody Captured.program 0).bodies 0 =
      some Captured.body_0 := rfl
  have hInit : initStateV2 (entryProgForBody Captured.program 0) q =
      .ok (stateV2 (frameV2 0 0 0 (initLocalsLoop Captured.body_0 q.args 0 Captured.body_0.locals))
        q.callerMem (entryMemoryWithCaller q.callerMem)) :=
    BodyCtx.initStateV2_ok_frameV2 ⟨Captured.program, 0, Captured.body_0⟩ rfl (by decide) hValid
  have hLocs : initLocalsLoop Captured.body_0 q.args 0 Captured.body_0.locals =
      [N, im (.ptr pa), im (.ptr pb)] := by
    rw [hList]; rfl
  rw [hLocs] at hInit
  let out : TerminalOut := .returned ⟨.bool false, q.callerMem⟩
  have hRuns : RunsV2 (entryProgForBody Captured.program 0) (fun o => o = out)
      (stateV2 (frameV2 0 0 0 [N, im (.ptr pa), im (.ptr pb)])
        q.callerMem (entryMemoryWithCaller q.callerMem)) := by
    -- bb0 stmt 0: `_0 = const false`
    apply runsV2_step (by rfl)
    -- bb0 terminator: `return`
    exact runsV2_done
      (evalStepV2_return_entry_ok hCM hB0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl
  exact (wellFormed_and_behaviorV2_of_runsV2 hInit hRuns).1

/-! ## Bodies 2-19: `fake_caller_00` .. `fake_caller_17` -/

/-- The 18 `fake_caller_*` bodies differ only in their identities. -/
def fcBody (id : String) : Body := { Captured.body_2 with identity := id }

theorem fake_caller_correct (k : Nat) (id : String)
    (hB : Trusted.MirSemantics.getElem? Captured.program.bodies k = some (fcBody id))
    (q : Query) (hValid : ValidEntryArgsV2 (fcBody id) q) :
    WellFormedV2 (entryProgForBody Captured.program k) q := by
  rcases tag_ref_args_inv (body := fcBody id) rfl hValid with
    ⟨pa, pb, hList, hV0, hV1, hRA, hRB⟩
  let ⟨hCM, hArgs, hRefs, hDisj⟩ := hValid
  have hBk : Trusted.MirSemantics.getElem? (entryProgForBody Captured.program k).bodies k =
      some (fcBody id) := hB
  have hB0 : Trusted.MirSemantics.getElem? (entryProgForBody Captured.program k).bodies 0 =
      some Captured.body_0 := rfl
  have hInit : initStateV2 (entryProgForBody Captured.program k) q =
      .ok (stateV2 (frameV2 k 0 0 (initLocalsLoop (fcBody id) q.args 0 (fcBody id).locals))
        q.callerMem (entryMemoryWithCaller q.callerMem)) :=
    initStateV2_ok_of (p := entryProgForBody Captured.program k) (q := q)
      (body := fcBody id) rfl rfl hCM hBk rfl rfl rfl rfl rfl rfl rfl
      hArgs hRefs hDisj
  have hLocs : initLocalsLoop (fcBody id) q.args 0 (fcBody id).locals =
      [N, im (.ptr pa), im (.ptr pb), D, D] := by
    rw [hList]; rfl
  rw [hLocs] at hInit
  have hChk : checkArgsMatchV2 [.ptr pa, .ptr pb]
      (List.take Captured.body_0.argumentCount (List.drop 1 Captured.body_0.locals)) = true := by
    rw [hList] at hArgs; exact hArgs
  have hRefsC : refsValidInMemList (entryMemoryWithCaller q.callerMem)
      (List.take Captured.body_0.argumentCount (List.drop 1 Captured.body_0.locals))
      [.ptr pa, .ptr pb] = true := by
    rw [hList] at hRefs; exact hRefs
  have hDisjC : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller q.callerMem)
      (List.take Captured.body_0.argumentCount (List.drop 1 Captured.body_0.locals))
      [.ptr pa, .ptr pb]) = true := by
    rw [hList] at hDisj; exact hDisj
  have hTyped : typedArgsMatchV2 [(refTagTy, .ptr pa), (refTagTy, .ptr pb)]
      (List.take Captured.body_0.argumentCount (List.drop 1 Captured.body_0.locals)) = true := by
    rfl
  have hEvalArgs : evalArgOperandsV2 (fcBody id).locals
      [N, im (.ptr pa), im (.ptr pb), im (.ptr pa), im (.ptr pb)]
      (entryMemoryWithCaller q.callerMem)
      [.move ⟨3, []⟩, .move ⟨4, []⟩] =
      .ok ([(refTagTy, .ptr pa), (refTagTy, .ptr pb)],
        [N, im (.ptr pa), im (.ptr pb), liveUninitSlot refTagTy, liveUninitSlot refTagTy],
        entryMemoryWithCaller q.callerMem) := by
    dsimp only [evalArgOperandsV2, evalOperandToSlotV2]
    rw [readPlaceV2_move_local (by rfl) (by rfl) (by decide) (by rfl)]
    dsimp only [evalArgOperandsV2, evalOperandToSlotV2]
    rw [readPlaceV2_move_local (by rfl) (by rfl) (by decide) (by rfl)]
  have hLocs0 : initLocalsLoop Captured.body_0 [.ptr pa, .ptr pb] 0 Captured.body_0.locals =
      [N, im (.ptr pa), im (.ptr pb)] := rfl
  let out : TerminalOut := .returned ⟨.bool false, q.callerMem⟩
  have hRuns : RunsV2 (entryProgForBody Captured.program k) (fun o => o = out)
      (stateV2 (frameV2 k 0 0 [N, im (.ptr pa), im (.ptr pb), D, D])
        q.callerMem (entryMemoryWithCaller q.callerMem)) := by
    -- bb0 stmt 0: `StorageLive(_3)`
    apply runsV2_step (by
      dsimp only [evalStepV2, activeFrameBody, List.cons_append, List.nil_append]
      rw [hBk]
      dsimp only [fcBody, Captured.body_2, Captured.Shard_000.body_2]
      rfl)
    -- bb0 stmt 1: `_3 = &(*_1)`
    apply runsV2_step (by
      dsimp only [evalStepV2, activeFrameBody, List.cons_append, List.nil_append]
      rw [hBk]
      dsimp only [fcBody, Captured.body_2, Captured.Shard_000.body_2, attachCallers,
        Trusted.MirSemantics.getElem?, evalStatementV2, resolvePlaceDestV2,
        resolveIndexProjsV2, consResolvedProjV2, placeStaticTyV2, evalRvalueV2, evalRefRvalueV2]
      rw [ite_bool_false]; rotate_left; rfl
      rw [ite_bool_false]; rotate_left; decide
      rw [hRA]
      dsimp only
      rw [writePlaceDestV2_immediate_ok hV0 (by rfl) (by rfl)]; rfl)
    -- bb0 stmt 2: `StorageLive(_4)`
    apply runsV2_step (by
      dsimp only [evalStepV2, activeFrameBody, List.cons_append, List.nil_append]
      rw [hBk]
      dsimp only [fcBody, Captured.body_2, Captured.Shard_000.body_2]
      rfl)
    -- bb0 stmt 3: `_4 = &(*_2)`
    apply runsV2_step (by
      dsimp only [evalStepV2, activeFrameBody, List.cons_append, List.nil_append]
      rw [hBk]
      dsimp only [fcBody, Captured.body_2, Captured.Shard_000.body_2, attachCallers,
        Trusted.MirSemantics.getElem?, evalStatementV2, resolvePlaceDestV2,
        resolveIndexProjsV2, consResolvedProjV2, placeStaticTyV2, evalRvalueV2, evalRefRvalueV2]
      rw [ite_bool_false]; rotate_left; rfl
      rw [ite_bool_false]; rotate_left; decide
      rw [hRB]
      dsimp only
      rw [writePlaceDestV2_immediate_ok hV1 (by rfl) (by rfl)]; rfl)
    -- bb0 terminator: `_0 = <Tag as AaaFake>::fake_eq(move _3, move _4) -> bb1`
    apply runsV2_step (by
      dsimp only [evalStepV2, activeFrameBody, List.cons_append, List.nil_append]
      rw [hBk]
      dsimp only [fcBody, Captured.body_2, Captured.Shard_000.body_2,
        Trusted.MirSemantics.getElem?]
      rw [ite_bool_true]; rotate_left; decide
      rw [evalCallV2_ok_imm (calleeBody := Captured.body_0) rfl hB0 (by decide) rfl
        rfl hEvalArgs rfl hTyped hChk hRefsC hDisjC hLocs0 rfl rfl rfl rfl rfl])
    -- callee bb0 stmt 0: `_0 = const false`
    apply runsV2_step (by
      dsimp only [evalStepV2, activeFrameBody, List.cons_append, List.nil_append]
      rw [hB0]
      dsimp only [Captured.body_0, Captured.Shard_000.body_0]
      rfl)
    -- callee bb0 terminator: `return` into the caller's `_0`
    apply runsV2_step (by
      dsimp only [evalStepV2, activeFrameBody, List.cons_append, List.nil_append]
      rw [hB0]
      dsimp only [Captured.body_0, Captured.Shard_000.body_0, Trusted.MirSemantics.getElem?,
        evalReturnToCallerV2, deallocateFrameLocalsV2, deallocateLocal, activeFrameBody]
      rw [hBk]
      dsimp only [fcBody, Captured.body_2, Captured.Shard_000.body_2]
      rfl)
    -- bb1 stmt 0: `StorageDead(_4)`
    apply runsV2_step (by
      dsimp only [evalStepV2, activeFrameBody, List.cons_append, List.nil_append]
      rw [hBk]
      dsimp only [fcBody, Captured.body_2, Captured.Shard_000.body_2]
      rfl)
    -- bb1 stmt 1: `StorageDead(_3)`
    apply runsV2_step (by
      dsimp only [evalStepV2, activeFrameBody, List.cons_append, List.nil_append]
      rw [hBk]
      dsimp only [fcBody, Captured.body_2, Captured.Shard_000.body_2]
      rfl)
    -- bb1 terminator: `return`
    exact runsV2_done
      (evalStepV2_return_entry_ok hCM hBk rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl
  exact (wellFormed_and_behaviorV2_of_runsV2 hInit hRuns).1

/-! ## Promoting a `Tag` Local to Memory -/

/-- The one-byte stack allocation holding `Tag` variant `x`. -/
noncomputable def tagAlloc (id x : Nat) : Allocation :=
  { allocId := id, alignLog2 := 0, mutability := .mut,
    bytes := [.init (UInt8.ofNat x) none], live := true }

theorem encode_tag {x : Nat} (hx : x = 0 ∨ x = 1) :
    encodeValV2 profileV2TargetEndian tagTy (.enumVal tagE x) =
      .ok [.init (UInt8.ofNat x) none] := by
  rcases hx with rfl | rfl <;> rfl

/-- `promoteLocalToMemory` of an immediate `Tag` local allocates the next
allocation id and stores the variant byte there. -/
theorem promote_tag {bodyLocals : List MirTy} {locals locals' : List LocalSlot}
    {mem : MemoryState} {lid x : Nat}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some tagTy)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some (im (.enumVal tagE x)))
    (hSet : Trusted.MirSemantics.setElem? locals lid (.indirect ⟨mem.nextAllocId, 0⟩) =
      some locals')
    (hLt : ∀ a, a ∈ mem.allocations → a.allocId < mem.nextAllocId)
    (hx : x = 0 ∨ x = 1) :
    promoteLocalToMemory bodyLocals locals mem lid =
      .ok (tagTy, ⟨mem.nextAllocId, 0⟩, locals',
        ⟨mem.nextAllocId + 1, mem.allocations ++ [tagAlloc mem.nextAllocId x]⟩) := by
  have hFresh : ∀ a, a ∈ mem.allocations → a.allocId ≠ mem.nextAllocId :=
    fun a ha => Nat.ne_of_lt (hLt a ha)
  let u : Allocation :=
    { allocId := mem.nextAllocId, alignLog2 := 0, mutability := .mut,
      bytes := List.replicate 1 .uninit, live := true }
  have hFind : findAllocation mem.nextAllocId (mem.allocations ++ [u]) = some u :=
    findAllocation_append_single_fresh (x := u) hFresh
  have hRepl : replaceAllocation (tagAlloc mem.nextAllocId x) (mem.allocations ++ [u]) =
      mem.allocations ++ [tagAlloc mem.nextAllocId x] :=
    replaceAllocation_append_fresh (u := u) (a' := tagAlloc mem.nextAllocId x) rfl _ hFresh
  unfold promoteLocalToMemory
  rw [hTy, hSlot]
  dsimp only
  rw [layoutOfTyV2_tag]
  dsimp only [allocateStack, MemoryState.reserveAllocId]
  unfold storeIndirectV2
  rw [layoutOfTyV2_tag]
  dsimp only
  rw [encode_tag hx]
  dsimp only
  unfold writeBytes
  rw [hFind]
  dsimp only
  rw [ite_bool_false]; rotate_left; rfl
  rw [ite_bool_false]; rotate_left; rfl
  try dsimp only
  erw [hRepl]
  try dsimp only
  rw [hSet]

theorem refValid_tagAlloc {n : Nat} {allocs : List Allocation} {id x : Nat}
    (hFind : findAllocation id allocs = some (tagAlloc id x)) (hx : x = 0 ∨ x = 1) :
    refValidInMem ⟨n, allocs⟩ .shared tagTy (.ptr ⟨some id, UInt64.ofNat 0, .isize⟩) =
      .ok () := by
  unfold refValidInMem
  rw [layoutOfTyV2_tag]
  dsimp only
  rw [hFind]
  rcases hx with rfl | rfl <;> rfl

theorem load_tagAlloc {n : Nat} {allocs : List Allocation} {id x : Nat}
    (hFind : findAllocation id allocs = some (tagAlloc id x)) (hx : x = 0 ∨ x = 1) :
    loadIndirectV2 ⟨n, allocs⟩ tagTy ⟨id, (UInt64.ofNat 0).toNat⟩ =
      .ok (some (.enumVal tagE x)) := by
  unfold loadIndirectV2
  rw [layoutOfTyV2_tag]
  dsimp only
  unfold readBytes
  rw [hFind]
  rcases hx with rfl | rfl <;> rfl

/-! ## Body 20: `tag_ne` -/

abbrev neBody : Body := Captured.Shard_001.body_0

abbrev neFr (b i : Nat) (l : List LocalSlot) : FrameState :=
  frameV2 20 b i l

theorem ne_stmt {b i : Nat} {l : List LocalSlot} {f' : FrameState}
    {callers : List FrameState} {cm cm' : CallerMemory} {m m' : MemoryState}
    {bb : BasicBlock} {stmt : StatementKind}
    (hBB : Trusted.MirSemantics.getElem? neBody.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = some stmt)
    (hEval : evalStatementV2 neBody (neFr b i l) m cm stmt = .step (stateV2 f' cm' m')) :
    evalStepV2 (entryProgForBody Captured.program 20) (stackStateV2 (neFr b i l :: callers) cm m) =
      .step (stackStateV2 (f' :: callers) cm' m') :=
  evalStepV2_stmt_callers rfl hBB hStmt hEval

theorem bodyCallAdmitted_eq : bodyCallAdmittedV2 eqBody = true := by decide

theorem tag_ne_correct (q : Query) (hValid : ValidEntryArgsV2 Captured.body_20 q) :
    WellFormedV2 (entryProgForBody Captured.program 20) q ∧
    match q.args with
    | [.enumVal _ x, .enumVal _ y] =>
      BehaviorV2 (entryProgForBody Captured.program 20) q
        (TerminalOut.returned ⟨.bool (!(Nat.beq x y)), q.callerMem⟩)
    | _ => False := by
  rcases tag_val_args_inv (body := Captured.body_20) rfl hValid with ⟨x, y, hList, hx, hy⟩
  let ⟨hCM, _, _, _⟩ := hValid
  have hInit : initStateV2 (entryProgForBody Captured.program 20) q =
      .ok (stateV2 (frameV2 20 0 0 (initLocalsLoop Captured.body_20 q.args 0 Captured.body_20.locals))
        q.callerMem (entryMemoryWithCaller q.callerMem)) :=
    BodyCtx.initStateV2_ok_frameV2 ⟨Captured.program, 20, Captured.body_20⟩ rfl (by decide) hValid
  have hLocs : initLocalsLoop Captured.body_20 q.args 0 Captured.body_20.locals =
      [N, im (.enumVal tagE x), im (.enumVal tagE y), D, D] := by
    rw [hList]; rfl
  rw [hLocs] at hInit
  have hLt0 := entry_allocId_lt q.callerMem
  have hLt1 := allocId_lt_append_single (x := tagAlloc _ x) hLt0 rfl
  have hFind1 : findAllocation (entryMemoryWithCaller q.callerMem).nextAllocId
      ((entryMemoryWithCaller q.callerMem).allocations ++
        [tagAlloc (entryMemoryWithCaller q.callerMem).nextAllocId x]) =
      some (tagAlloc (entryMemoryWithCaller q.callerMem).nextAllocId x) :=
    findAllocation_append_single_fresh (x := tagAlloc _ x) (fun a ha => Nat.ne_of_lt (hLt0 a ha))
  have hFind2 : findAllocation ((entryMemoryWithCaller q.callerMem).nextAllocId + 1)
      (((entryMemoryWithCaller q.callerMem).allocations ++
        [tagAlloc (entryMemoryWithCaller q.callerMem).nextAllocId x]) ++
        [tagAlloc ((entryMemoryWithCaller q.callerMem).nextAllocId + 1) y]) =
      some (tagAlloc ((entryMemoryWithCaller q.callerMem).nextAllocId + 1) y) :=
    findAllocation_append_single_fresh (x := tagAlloc _ y) (fun a ha => Nat.ne_of_lt (hLt1 a ha))
  have hFind1' : findAllocation (entryMemoryWithCaller q.callerMem).nextAllocId
      (((entryMemoryWithCaller q.callerMem).allocations ++
        [tagAlloc (entryMemoryWithCaller q.callerMem).nextAllocId x]) ++
        [tagAlloc ((entryMemoryWithCaller q.callerMem).nextAllocId + 1) y]) =
      some (tagAlloc (entryMemoryWithCaller q.callerMem).nextAllocId x) :=
    findAllocation_append_left hFind1
  have hRuns : RunsV2 (entryProgForBody Captured.program 20)
      (fun o => o = .returned ⟨.bool (!(Nat.beq x y)), q.callerMem⟩)
      (stateV2 (neFr 0 0 [N, im (.enumVal tagE x), im (.enumVal tagE y), D, D])
        q.callerMem (entryMemoryWithCaller q.callerMem)) := by
    -- bb0 stmt 0: storageLive 3
    refine runsV2_step (ne_stmt rfl rfl rfl) ?_
    -- bb0 stmt 1: _3 = &_1 (promotes `x` to a fresh stack allocation)
    refine runsV2_step (ne_stmt rfl rfl (by
      dsimp only [evalStatementV2, resolvePlaceDestV2, resolveIndexProjsV2,
        consResolvedProjV2, placeStaticTyV2, stepProjectedTyV2, placeProjectedTyV2,
        evalRvalueV2, evalRefRvalueV2, neBody, Captured.Shard_001.body_0,
        Trusted.MirSemantics.getElem?]
      rw [promote_tag (by rfl) (by rfl) (by rfl) hLt0 hx]
      repeat (first | (rw [ite_bool_false]; rotate_left; first | rfl | decide) | dsimp only)
      rw [refValid_tagAlloc hFind1 hx]
      repeat (first | (rw [ite_bool_false]; rotate_left; first | rfl | decide) | dsimp only)
      rw [writePlaceDestV2_immediate_ok (by rfl) (by rfl) (by rfl)]; rfl)) ?_
    -- bb0 stmt 2: storageLive 4
    refine runsV2_step (ne_stmt rfl rfl rfl) ?_
    -- bb0 stmt 3: _4 = &_2 (promotes `y` to the next stack allocation)
    refine runsV2_step (ne_stmt rfl rfl (by
      dsimp only [evalStatementV2, resolvePlaceDestV2, resolveIndexProjsV2,
        consResolvedProjV2, placeStaticTyV2, stepProjectedTyV2, placeProjectedTyV2,
        evalRvalueV2, evalRefRvalueV2, neBody, Captured.Shard_001.body_0,
        Trusted.MirSemantics.getElem?]
      rw [promote_tag (mem := ⟨(entryMemoryWithCaller q.callerMem).nextAllocId + 1,
        (entryMemoryWithCaller q.callerMem).allocations ++
          [tagAlloc (entryMemoryWithCaller q.callerMem).nextAllocId x]⟩)
        (by rfl) (by rfl) (by rfl) hLt1 hy]
      repeat (first | (rw [ite_bool_false]; rotate_left; first | rfl | decide) | dsimp only)
      rw [refValid_tagAlloc hFind2 hy]
      repeat (first | (rw [ite_bool_false]; rotate_left; first | rfl | decide) | dsimp only)
      rw [writePlaceDestV2_immediate_ok (by rfl) (by rfl) (by rfl)]; rfl)) ?_
    -- bb0 terminator: callNe 1 [move _3, move _4] -> _0, bb1
    have hRA : refValidInMem (⟨(entryMemoryWithCaller q.callerMem).nextAllocId + 1 + 1,
        ((entryMemoryWithCaller q.callerMem).allocations ++ [tagAlloc (entryMemoryWithCaller q.callerMem).nextAllocId x]) ++
          [tagAlloc ((entryMemoryWithCaller q.callerMem).nextAllocId + 1) y]⟩ : MemoryState) .shared tagTy (.ptr (⟨some (entryMemoryWithCaller q.callerMem).nextAllocId, UInt64.ofNat 0, .isize⟩ : PtrVal)) = .ok () :=
      refValid_tagAlloc hFind1' hx
    have hRB : refValidInMem (⟨(entryMemoryWithCaller q.callerMem).nextAllocId + 1 + 1,
        ((entryMemoryWithCaller q.callerMem).allocations ++ [tagAlloc (entryMemoryWithCaller q.callerMem).nextAllocId x]) ++
          [tagAlloc ((entryMemoryWithCaller q.callerMem).nextAllocId + 1) y]⟩ : MemoryState) .shared tagTy (.ptr (⟨some ((entryMemoryWithCaller q.callerMem).nextAllocId + 1), UInt64.ofNat 0, .isize⟩ : PtrVal)) = .ok () :=
      refValid_tagAlloc hFind2 hy
    have hEvalArgs : evalArgOperandsV2 neBody.locals [N, .indirect ⟨(entryMemoryWithCaller q.callerMem).nextAllocId, 0⟩, .indirect ⟨(entryMemoryWithCaller q.callerMem).nextAllocId + 1, 0⟩,
          im (.ptr (⟨some (entryMemoryWithCaller q.callerMem).nextAllocId, UInt64.ofNat 0, .isize⟩ : PtrVal)), im (.ptr (⟨some ((entryMemoryWithCaller q.callerMem).nextAllocId + 1), UInt64.ofNat 0, .isize⟩ : PtrVal))] (⟨(entryMemoryWithCaller q.callerMem).nextAllocId + 1 + 1,
        ((entryMemoryWithCaller q.callerMem).allocations ++ [tagAlloc (entryMemoryWithCaller q.callerMem).nextAllocId x]) ++
          [tagAlloc ((entryMemoryWithCaller q.callerMem).nextAllocId + 1) y]⟩ : MemoryState)
        [.move ⟨3, []⟩, .move ⟨4, []⟩] =
        .ok ([(refTagTy, .ptr (⟨some (entryMemoryWithCaller q.callerMem).nextAllocId, UInt64.ofNat 0, .isize⟩ : PtrVal)), (refTagTy, .ptr (⟨some ((entryMemoryWithCaller q.callerMem).nextAllocId + 1), UInt64.ofNat 0, .isize⟩ : PtrVal))],
          [N, .indirect ⟨(entryMemoryWithCaller q.callerMem).nextAllocId, 0⟩, .indirect ⟨(entryMemoryWithCaller q.callerMem).nextAllocId + 1, 0⟩,
            liveUninitSlot refTagTy, liveUninitSlot refTagTy], (⟨(entryMemoryWithCaller q.callerMem).nextAllocId + 1 + 1,
        ((entryMemoryWithCaller q.callerMem).allocations ++ [tagAlloc (entryMemoryWithCaller q.callerMem).nextAllocId x]) ++
          [tagAlloc ((entryMemoryWithCaller q.callerMem).nextAllocId + 1) y]⟩ : MemoryState)) := by
      dsimp only [evalArgOperandsV2, evalOperandToSlotV2]
      rw [readPlaceV2_move_local (by rfl) (by rfl) (by decide) (by rfl)]
      dsimp only [evalArgOperandsV2, evalOperandToSlotV2]
      rw [readPlaceV2_move_local (by rfl) (by rfl) (by decide) (by rfl)]
    have hRefsC : refsValidInMemList (⟨(entryMemoryWithCaller q.callerMem).nextAllocId + 1 + 1,
        ((entryMemoryWithCaller q.callerMem).allocations ++ [tagAlloc (entryMemoryWithCaller q.callerMem).nextAllocId x]) ++
          [tagAlloc ((entryMemoryWithCaller q.callerMem).nextAllocId + 1) y]⟩ : MemoryState)
        (List.take eqBody.argumentCount (List.drop 1 eqBody.locals))
        [.ptr (⟨some (entryMemoryWithCaller q.callerMem).nextAllocId, UInt64.ofNat 0, .isize⟩ : PtrVal), .ptr (⟨some ((entryMemoryWithCaller q.callerMem).nextAllocId + 1), UInt64.ofNat 0, .isize⟩ : PtrVal)] = true := by
      change refsValidInMemList (⟨(entryMemoryWithCaller q.callerMem).nextAllocId + 1 + 1,
        ((entryMemoryWithCaller q.callerMem).allocations ++ [tagAlloc (entryMemoryWithCaller q.callerMem).nextAllocId x]) ++
          [tagAlloc ((entryMemoryWithCaller q.callerMem).nextAllocId + 1) y]⟩ : MemoryState) [refTagTy, refTagTy] [.ptr (⟨some (entryMemoryWithCaller q.callerMem).nextAllocId, UInt64.ofNat 0, .isize⟩ : PtrVal), .ptr (⟨some ((entryMemoryWithCaller q.callerMem).nextAllocId + 1), UInt64.ofNat 0, .isize⟩ : PtrVal)] = true
      dsimp only [refsValidInMemList, refsValidInMem]
      rw [hRA, hRB]
      rfl
    refine runsV2_step (evalStepV2_call_callers rfl rfl rfl rfl (.inr rfl)
      (evalCallV2_ok_imm (calleeBody := eqBody) rfl rfl bodyCallAdmitted_eq rfl rfl hEvalArgs rfl
        rfl rfl hRefsC rfl rfl rfl rfl rfl rfl rfl)) ?_
    refine eq_run 20 rfl rfl hRA hRB rfl rfl (load_tagAlloc hFind1' hx) (load_tagAlloc hFind2 hy)
      hx hy ?_
    intro l hl0 hDealloc
    -- callee return: `_0 = !eq(..)` in `tag_ne`, resuming at bb1
    refine runsV2_step (evalStepV2_return_caller rfl rfl rfl rfl rfl (by
      unfold evalReturnToCallerV2
      dsimp only [eqBody, Captured.Shard_000.body_1, Trusted.MirSemantics.getElem?]
      rw [hl0]
      dsimp only
      rw [hDealloc]
      rfl)) ?_
    -- bb1: storageDead 4, storageDead 3
    refine runsV2_step (ne_stmt rfl rfl rfl) ?_
    refine runsV2_step (ne_stmt rfl rfl rfl) ?_
    -- bb1: return; the two promoted locals are frame-local, so the caller
    -- sees its own memory unchanged.
    refine runsV2_done (evalStepV2_return_top rfl rfl rfl rfl rfl
      (evalTerminatorV2_return_ok_of_retMem rfl rfl rfl rfl rfl rfl rfl rfl ?_)) rfl
    rw [extractReturnMemoryV2_of_sub_or_frame]
    · have hX : extractCallerMemory q.callerMem
          ⟨(entryMemoryWithCaller q.callerMem).nextAllocId + 1 + 1,
            ((entryMemoryWithCaller q.callerMem).allocations ++ [tagAlloc (entryMemoryWithCaller q.callerMem).nextAllocId x]) ++
              [tagAlloc ((entryMemoryWithCaller q.callerMem).nextAllocId + 1) y]⟩ = q.callerMem := by
        rw [List.append_assoc]
        exact extractCallerMemory_append _ hCM
      rw [hX]
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · rcases List.mem_append.mp h with h' | h'
        · exact .inl (mem_allocIdsOf h')
        · cases h' with
          | head _ => exact .inr (.head _)
          | tail _ h'' => cases h''
      · cases h with
        | head _ => exact .inr (.tail _ (.head _))
        | tail _ h'' => cases h''
  let ⟨hWf, hBeh⟩ := wellFormed_and_behaviorV2_of_runsV2 hInit hRuns
  refine ⟨hWf, ?_⟩
  rw [hList]
  exact hBeh

/-! ## Top-Level Crate Verification Theorem -/

theorem fake_case {k : Nat} {body : Body}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies k = some body)
    (hShape : body = fcBody body.identity)
    (hStatic : BodyStaticAdmittedV2 Captured.program body = true) :
    BodyVerifiedV2 Captured.program k body (Spec.specs.safety body.identity) := by
  refine ⟨hBody, hStatic, fun q hValid _ => ?_⟩
  refine fake_caller_correct k body.identity ?_ q ?_
  · rw [← hShape]; exact hBody
  · rw [← hShape]; exact hValid

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · intro defId body hBody
    match defId, hBody with
    | 0, hBody =>
      change some Captured.body_0 = some body at hBody
      cases hBody
      exact ⟨rfl, by decide, fun q hValid _ => fake_eq_correct q hValid⟩
    | 1, hBody =>
      change some Captured.body_1 = some body at hBody
      cases hBody
      exact ⟨rfl, by decide, fun q hValid _ => eq_correct q hValid⟩
    | 2, hBody =>
      change some Captured.body_2 = some body at hBody
      cases hBody; exact fake_case rfl rfl (by decide)
    | 3, hBody =>
      change some Captured.body_3 = some body at hBody
      cases hBody; exact fake_case rfl rfl (by decide)
    | 4, hBody =>
      change some Captured.body_4 = some body at hBody
      cases hBody; exact fake_case rfl rfl (by decide)
    | 5, hBody =>
      change some Captured.body_5 = some body at hBody
      cases hBody; exact fake_case rfl rfl (by decide)
    | 6, hBody =>
      change some Captured.body_6 = some body at hBody
      cases hBody; exact fake_case rfl rfl (by decide)
    | 7, hBody =>
      change some Captured.body_7 = some body at hBody
      cases hBody; exact fake_case rfl rfl (by decide)
    | 8, hBody =>
      change some Captured.body_8 = some body at hBody
      cases hBody; exact fake_case rfl rfl (by decide)
    | 9, hBody =>
      change some Captured.body_9 = some body at hBody
      cases hBody; exact fake_case rfl rfl (by decide)
    | 10, hBody =>
      change some Captured.body_10 = some body at hBody
      cases hBody; exact fake_case rfl rfl (by decide)
    | 11, hBody =>
      change some Captured.body_11 = some body at hBody
      cases hBody; exact fake_case rfl rfl (by decide)
    | 12, hBody =>
      change some Captured.body_12 = some body at hBody
      cases hBody; exact fake_case rfl rfl (by decide)
    | 13, hBody =>
      change some Captured.body_13 = some body at hBody
      cases hBody; exact fake_case rfl rfl (by decide)
    | 14, hBody =>
      change some Captured.body_14 = some body at hBody
      cases hBody; exact fake_case rfl rfl (by decide)
    | 15, hBody =>
      change some Captured.body_15 = some body at hBody
      cases hBody; exact fake_case rfl rfl (by decide)
    | 16, hBody =>
      change some Captured.body_16 = some body at hBody
      cases hBody; exact fake_case rfl rfl (by decide)
    | 17, hBody =>
      change some Captured.body_17 = some body at hBody
      cases hBody; exact fake_case rfl rfl (by decide)
    | 18, hBody =>
      change some Captured.body_18 = some body at hBody
      cases hBody; exact fake_case rfl rfl (by decide)
    | 19, hBody =>
      change some Captured.body_19 = some body at hBody
      cases hBody; exact fake_case rfl rfl (by decide)
    | 20, hBody =>
      change some Captured.body_20 = some body at hBody
      cases hBody
      exact ⟨rfl, by decide, fun q hValid _ => (tag_ne_correct q hValid).1⟩
    | _ + 21, hBody =>
      change none = some body at hBody
      cases hBody
  · exact ⟨by decide, fun q hValid => (tag_ne_correct q hValid).2⟩

end Proof
