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

/-! ## Part 1: Captured 90-Body Monomorphized MIR Verification -/

private theorem writePlace_slot0_of_checkVal {ty : MirTy} {v : Val}
    (mem : MemoryState) (hv : checkVal v ty = true) :
    writePlace [.immediate none, .immediate none] mem 0 ty v =
      .ok ([.immediate (some v), .immediate none], mem) := by
  unfold writePlace
  rw [hv]
  rfl

private theorem move_step1_of_checkVal {defId : DefId}
    {ty : MirTy} {v : Val}
    (h_eval : ∀ mem : MemoryState,
      evalStep Captured.program 0
        { frames := [⟨defId, 0, 0,
            [.immediate none, .immediate (some v)], none, none, none⟩],
          callerMem := ⟨[]⟩, mem := mem } =
      match writePlace [.immediate none, .immediate none] mem 0 ty v with
      | .error k => .fault k
      | .ok (l2, m2) =>
        .step
          { frames := [⟨defId, 0, 1, l2, none, none, none⟩],
            callerMem := ⟨[]⟩, mem := m2 })
    (hv : checkVal v ty = true) (mem : MemoryState) :
    evalStep Captured.program 0
      { frames := [⟨defId, 0, 0,
          [.immediate none, .immediate (some v)], none, none, none⟩],
        callerMem := ⟨[]⟩, mem := mem } =
    .step
      { frames := [⟨defId, 0, 1,
          [.immediate (some v), .immediate none], none, none, none⟩],
        callerMem := ⟨[]⟩, mem := mem } := by
  rw [h_eval mem, writePlace_slot0_of_checkVal mem hv]

private theorem move_body_executes {body : Body} {ty : MirTy} {v : Val}
    (h_loc : initLocalsLoop body [v] 0 body.locals =
      [.immediate none, .immediate (some v)])
    (h_step1 :
      evalStep (bodyProg body) 0
        (mkState 0 0 [.immediate none, .immediate (some v)]) =
      match writePlace [.immediate none, .immediate none]
          entryMemory 0 ty v with
      | .error k => .fault k
      | .ok (l2, m2) =>
        .step
          { frames := [⟨0, 0, 1, l2, none, none, none⟩],
            callerMem := ⟨[]⟩, mem := m2 })
    (h_step2 :
      evalStep (bodyProg body) 0
        (mkState 0 1 [.immediate (some v), .immediate none]) =
      .done (.returned ⟨v, ⟨[]⟩⟩))
    (hv : checkVal v ty = true) :
    Executes body
      (mkState 0 0 (initLocalsLoop body [v] 0 body.locals)) v := by
  refine .next ?_ (.ret h_step2)
  rw [h_loc, h_step1, writePlace_slot0_of_checkVal entryMemory hv]
  rfl

private theorem unary_move_identity_verified {α : Type}
    {defId : DefId} {body : Body} {identity : String} {ty : MirTy}
    {encode : α → Val}
    (h_body :
      Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (h_adm : BodyStaticAdmitted Captured.program body = true)
    (h_id : body.identity = identity)
    (h_safe : body.isUnsafe = false)
    (h_argc : body.argumentCount = 1)
    (h_locals : body.locals = [ty, ty])
    (h_encode_ok : ∀ x : α, checkVal (encode x) ty = true)
    (h_step1 : ∀ (v : Val), checkVal v ty = true → ∀ (mem : MemoryState),
      evalStep Captured.program 0
        { frames := [⟨defId, 0, 0,
            [.immediate none, .immediate (some v)], none, none, none⟩],
          callerMem := ⟨[]⟩, mem := mem } =
      .step
        { frames := [⟨defId, 0, 1,
            [.immediate (some v), .immediate none], none, none, none⟩],
          callerMem := ⟨[]⟩, mem := mem })
    (h_step2 : ∀ (v : Val) (mem : MemoryState),
      evalStep Captured.program 0
        { frames := [⟨defId, 0, 1,
            [.immediate (some v), .immediate none], none, none, none⟩],
          callerMem := ⟨[]⟩, mem := mem } =
      .done (.returned ⟨v, ⟨[]⟩⟩))
    (h_body_exec : ∀ {v : Val}, checkVal v ty = true →
      Executes body
        (mkState 0 0 (initLocalsLoop body [v] 0 body.locals)) v)
    (h_nocall : bodyHasAnyCall body = false) :
    BodyVerified Captured.program defId body
      (Spec.specs.safety body.identity) ∧
    Spec.UnaryMoveIdentityAt Captured.program defId identity ty encode := by
  have h_tys : (body.locals.drop 1).take body.argumentCount = [ty] := by
    rw [h_locals, h_argc]
    rfl
  refine ⟨?_, ⟨body, h_body, h_id, h_safe, h_argc, h_locals, fun x => ?_⟩⟩
  · refine bodyVerified_of_safe h_body h_adm (fun args valid _ => ?_)
    have hMatch : checkArgsMatch args [ty] = true := by
      unfold ValidEntryArgs at valid
      rw [h_tys] at valid
      exact valid
    let ⟨v, rest, hEq, hv, hRest⟩ := checkArgsMatch_cons_iff.mp hMatch
    have hNil : rest = [] := checkArgsMatch_nil_iff.mp hRest
    subst hEq; subst hNil
    exact executes_safe (h_body_exec hv)
  · have hv : checkVal (encode x) ty = true := h_encode_ok x
    have hArgs : ValidEntryArgs body [encode x] := by
      unfold ValidEntryArgs
      rw [h_tys]
      exact checkArgsMatch_cons_iff.mpr ⟨encode x, [], rfl, hv, rfl⟩
    refine ⟨total_of_executes h_body h_adm hArgs (h_body_exec hv) h_nocall rfl, fun mem =>
      ⟨{ frames := [⟨defId, 0, 1,
           [.immediate (some (encode x)), .immediate none], none, none, none⟩],
          callerMem := ⟨[]⟩, mem := mem },
       ⟨0, rfl, h_step1 (encode x) hv mem⟩,
       rfl,
       ⟨0, rfl, h_step2 (encode x) mem⟩⟩⟩

private theorem bool_valid (b : Bool) : checkVal (.bool b) .bool = true := by
  cases b <;> rfl

private theorem u8_valid (n : BitVec 8) :
    checkVal (Spec.u8Val n) (.int .i8 false) = true := by
  refine checkVal_scalar_of_toNat_lt ?_
  change Nat.mod n.toNat (Nat.pow 2 128) < intWidthModulus .i8
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) n.isLt

private theorem u32_valid (n : BitVec 32) :
    checkVal (Spec.u32Val n) (.int .i32 false) = true := by
  refine checkVal_scalar_of_toNat_lt ?_
  change Nat.mod n.toNat (Nat.pow 2 128) < intWidthModulus .i32
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) n.isLt

private theorem usize_valid (n : BitVec 64) :
    checkVal (Spec.usizeVal n) (.int .isize false) = true := by
  refine checkVal_scalar_of_toNat_lt ?_
  change Nat.mod n.toNat (Nat.pow 2 128) < intWidthModulus .isize
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) n.isLt

private theorem unary_move_bool_at {identity : String}
    (h_body :
      Trusted.MirSemantics.getElem? Captured.program.bodies 70 =
        some Captured.body_70)
    (h_adm : BodyStaticAdmitted Captured.program Captured.body_70 = true)
    (h_id : Captured.body_70.identity = identity)
    (h_safe : Captured.body_70.isUnsafe = false)
    (h_argc : Captured.body_70.argumentCount = 1)
    (h_locals : Captured.body_70.locals = [.bool, .bool])
    (h_step1 : ∀ (v : Val), checkVal v .bool = true → ∀ (mem : MemoryState),
      evalStep Captured.program 0
        { frames := [⟨70, 0, 0,
            [.immediate none, .immediate (some v)], none, none, none⟩],
          callerMem := ⟨[]⟩, mem := mem } =
      .step
        { frames := [⟨70, 0, 1,
            [.immediate (some v), .immediate none], none, none, none⟩],
          callerMem := ⟨[]⟩, mem := mem })
    (h_step2 : ∀ (v : Val) (mem : MemoryState),
      evalStep Captured.program 0
        { frames := [⟨70, 0, 1,
            [.immediate (some v), .immediate none], none, none, none⟩],
          callerMem := ⟨[]⟩, mem := mem } =
      .done (.returned ⟨v, ⟨[]⟩⟩)) :
    BodyVerified Captured.program 70 Captured.body_70
      (Spec.specs.safety Captured.body_70.identity) ∧
    Spec.UnaryMoveIdentityAt Captured.program 70 identity .bool Val.bool :=
  unary_move_identity_verified h_body h_adm h_id h_safe h_argc h_locals
    bool_valid h_step1 h_step2
    (fun hv => move_body_executes rfl rfl rfl hv) rfl

private theorem unary_move_u32_at {identity : String}
    (h_body :
      Trusted.MirSemantics.getElem? Captured.program.bodies 71 =
        some Captured.body_71)
    (h_adm : BodyStaticAdmitted Captured.program Captured.body_71 = true)
    (h_id : Captured.body_71.identity = identity)
    (h_safe : Captured.body_71.isUnsafe = false)
    (h_argc : Captured.body_71.argumentCount = 1)
    (h_locals :
      Captured.body_71.locals = [.int .i32 false, .int .i32 false])
    (h_step1 :
      ∀ (v : Val), checkVal v (.int .i32 false) = true → ∀ (mem : MemoryState),
        evalStep Captured.program 0
          { frames := [⟨71, 0, 0,
              [.immediate none, .immediate (some v)], none, none, none⟩],
            callerMem := ⟨[]⟩, mem := mem } =
        .step
          { frames := [⟨71, 0, 1,
              [.immediate (some v), .immediate none], none, none, none⟩],
            callerMem := ⟨[]⟩, mem := mem })
    (h_step2 : ∀ (v : Val) (mem : MemoryState),
      evalStep Captured.program 0
        { frames := [⟨71, 0, 1,
            [.immediate (some v), .immediate none], none, none, none⟩],
          callerMem := ⟨[]⟩, mem := mem } =
      .done (.returned ⟨v, ⟨[]⟩⟩)) :
    BodyVerified Captured.program 71 Captured.body_71
      (Spec.specs.safety Captured.body_71.identity) ∧
    Spec.UnaryMoveIdentityAt Captured.program 71 identity
      (.int .i32 false) Spec.u32Val :=
  unary_move_identity_verified h_body h_adm h_id h_safe h_argc h_locals
    u32_valid h_step1 h_step2
    (fun hv => move_body_executes rfl rfl rfl hv) rfl

private theorem unary_move_u8_at {identity : String}
    (h_body :
      Trusted.MirSemantics.getElem? Captured.program.bodies 72 =
        some Captured.body_72)
    (h_adm : BodyStaticAdmitted Captured.program Captured.body_72 = true)
    (h_id : Captured.body_72.identity = identity)
    (h_safe : Captured.body_72.isUnsafe = false)
    (h_argc : Captured.body_72.argumentCount = 1)
    (h_locals :
      Captured.body_72.locals = [.int .i8 false, .int .i8 false])
    (h_step1 :
      ∀ (v : Val), checkVal v (.int .i8 false) = true → ∀ (mem : MemoryState),
        evalStep Captured.program 0
          { frames := [⟨72, 0, 0,
              [.immediate none, .immediate (some v)], none, none, none⟩],
            callerMem := ⟨[]⟩, mem := mem } =
        .step
          { frames := [⟨72, 0, 1,
              [.immediate (some v), .immediate none], none, none, none⟩],
            callerMem := ⟨[]⟩, mem := mem })
    (h_step2 : ∀ (v : Val) (mem : MemoryState),
      evalStep Captured.program 0
        { frames := [⟨72, 0, 1,
            [.immediate (some v), .immediate none], none, none, none⟩],
          callerMem := ⟨[]⟩, mem := mem } =
      .done (.returned ⟨v, ⟨[]⟩⟩)) :
    BodyVerified Captured.program 72 Captured.body_72
      (Spec.specs.safety Captured.body_72.identity) ∧
    Spec.UnaryMoveIdentityAt Captured.program 72 identity
      (.int .i8 false) Spec.u8Val :=
  unary_move_identity_verified h_body h_adm h_id h_safe h_argc h_locals
    u8_valid h_step1 h_step2
    (fun hv => move_body_executes rfl rfl rfl hv) rfl

private theorem unary_move_usize_at {identity : String}
    (h_body :
      Trusted.MirSemantics.getElem? Captured.program.bodies 73 =
        some Captured.body_73)
    (h_adm : BodyStaticAdmitted Captured.program Captured.body_73 = true)
    (h_id : Captured.body_73.identity = identity)
    (h_safe : Captured.body_73.isUnsafe = false)
    (h_argc : Captured.body_73.argumentCount = 1)
    (h_locals :
      Captured.body_73.locals = [.int .isize false, .int .isize false])
    (h_step1 :
      ∀ (v : Val), checkVal v (.int .isize false) = true →
        ∀ (mem : MemoryState),
        evalStep Captured.program 0
          { frames := [⟨73, 0, 0,
              [.immediate none, .immediate (some v)], none, none, none⟩],
            callerMem := ⟨[]⟩, mem := mem } =
        .step
          { frames := [⟨73, 0, 1,
              [.immediate (some v), .immediate none], none, none, none⟩],
            callerMem := ⟨[]⟩, mem := mem })
    (h_step2 : ∀ (v : Val) (mem : MemoryState),
      evalStep Captured.program 0
        { frames := [⟨73, 0, 1,
            [.immediate (some v), .immediate none], none, none, none⟩],
          callerMem := ⟨[]⟩, mem := mem } =
      .done (.returned ⟨v, ⟨[]⟩⟩)) :
    BodyVerified Captured.program 73 Captured.body_73
      (Spec.specs.safety Captured.body_73.identity) ∧
    Spec.UnaryMoveIdentityAt Captured.program 73 identity
      (.int .isize false) Spec.usizeVal :=
  unary_move_identity_verified h_body h_adm h_id h_safe h_argc h_locals
    usize_valid h_step1 h_step2
    (fun hv => move_body_executes rfl rfl rfl hv) rfl

private def contractAt : Nat → List Spec.BodyContract → Spec.BodyContract
  | _, [] => Spec.bcSafeMarker ""
  | 0, c :: _ => c
  | n + 1, _ :: rest => contractAt n rest

private theorem m70 :
    BodyVerified Captured.program 70 Captured.body_70
      (Spec.specs.safety Captured.body_70.identity) ∧
    Spec.BodyContractAt Captured.program 70
      (contractAt 70 Spec.genericUnitCatalog) :=
  unary_move_bool_at rfl rfl
    (by
      dsimp only [Spec.genericUnitCatalog, contractAt,
        Spec.bcUnsafeFence, Spec.bcSafeMarker, Spec.bcMustUseBool,
        Spec.bcMustUseU32, Spec.bcMustUseU8, Spec.bcMustUseUsize]
      simp only [Captured.body_70, Captured.Shard_007.body_6,
        stringAppend_ofList, List.cons_append, List.nil_append])
    rfl rfl rfl
    (fun v hv mem =>
      move_step1_of_checkVal (defId := 70) (fun _ => rfl) hv mem)
    (fun v mem => rfl)

private theorem m71 :
    BodyVerified Captured.program 71 Captured.body_71
      (Spec.specs.safety Captured.body_71.identity) ∧
    Spec.BodyContractAt Captured.program 71
      (contractAt 71 Spec.genericUnitCatalog) :=
  unary_move_u32_at rfl rfl
    (by
      dsimp only [Spec.genericUnitCatalog, contractAt,
        Spec.bcUnsafeFence, Spec.bcSafeMarker, Spec.bcMustUseBool,
        Spec.bcMustUseU32, Spec.bcMustUseU8, Spec.bcMustUseUsize]
      simp only [Captured.body_71, Captured.Shard_007.body_7,
        stringAppend_ofList, List.cons_append, List.nil_append])
    rfl rfl rfl
    (fun v hv mem =>
      move_step1_of_checkVal (defId := 71) (fun _ => rfl) hv mem)
    (fun v mem => rfl)

private theorem m72 :
    BodyVerified Captured.program 72 Captured.body_72
      (Spec.specs.safety Captured.body_72.identity) ∧
    Spec.BodyContractAt Captured.program 72
      (contractAt 72 Spec.genericUnitCatalog) :=
  unary_move_u8_at rfl rfl
    (by
      dsimp only [Spec.genericUnitCatalog, contractAt,
        Spec.bcUnsafeFence, Spec.bcSafeMarker, Spec.bcMustUseBool,
        Spec.bcMustUseU32, Spec.bcMustUseU8, Spec.bcMustUseUsize]
      simp only [Captured.body_72, Captured.Shard_007.body_8,
        stringAppend_ofList, List.cons_append, List.nil_append])
    rfl rfl rfl
    (fun v hv mem =>
      move_step1_of_checkVal (defId := 72) (fun _ => rfl) hv mem)
    (fun v mem => rfl)

private theorem m73 :
    BodyVerified Captured.program 73 Captured.body_73
      (Spec.specs.safety Captured.body_73.identity) ∧
    Spec.BodyContractAt Captured.program 73
      (contractAt 73 Spec.genericUnitCatalog) :=
  unary_move_usize_at rfl rfl
    (by
      dsimp only [Spec.genericUnitCatalog, contractAt,
        Spec.bcUnsafeFence, Spec.bcSafeMarker, Spec.bcMustUseBool,
        Spec.bcMustUseU32, Spec.bcMustUseU8, Spec.bcMustUseUsize]
      simp only [Captured.body_73, Captured.Shard_007.body_9,
        stringAppend_ofList, List.cons_append, List.nil_append])
    rfl rfl rfl
    (fun v hv mem =>
      move_step1_of_checkVal (defId := 73) (fun _ => rfl) hv mem)
    (fun v mem => rfl)

private def catalogSpec (c : Spec.BodyContract) : String × Bool :=
  (c.2, Nat.beq c.1.val 0)

private def isZeroArgTag (c : Spec.BodyContract) : Bool :=
  Nat.beq c.1.val 0 || Nat.beq c.1.val 1

private def allZeroArgTags : List Spec.BodyContract → Bool
  | [] => true
  | c :: rest => isZeroArgTag c && allZeroArgTags rest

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

private theorem all_zero_arg_split (n : Nat) {bs : List Body}
    {es : List (String × Bool)}
    (h1 : allCanonicalZeroArgBodies (bs.take n) (es.take n) = true)
    (h2 : allCanonicalZeroArgBodies (bs.drop n) (es.drop n) = true) :
    allCanonicalZeroArgBodies bs es = true := by
  rw [← list_take_append_drop n bs, ← list_take_append_drop n es]
  exact allCanonicalZeroArgBodies_append h1 h2

private theorem all_zero_arg_split_drop (k n : Nat) {bs : List Body}
    {es : List (String × Bool)}
    (h1 : allCanonicalZeroArgBodies ((bs.drop k).take n) ((es.drop k).take n) = true)
    (h2 : allCanonicalZeroArgBodies (bs.drop (k + n)) (es.drop (k + n)) = true) :
    allCanonicalZeroArgBodies (bs.drop k) (es.drop k) = true := by
  refine all_zero_arg_split n h1 ?_
  rw [list_drop_drop, list_drop_drop]
  exact h2

private def bodiesPrefix : List Body :=
  Captured.program.bodies.take 70

private def specsPrefix : List (String × Bool) :=
  (Spec.genericUnitCatalog.take 70).map catalogSpec

private def bodiesSuffix : List Body :=
  Captured.program.bodies.drop 74

private def specsSuffix : List (String × Bool) :=
  (Spec.genericUnitCatalog.drop 74).map catalogSpec

private theorem prefix_chunk_0 :
    allCanonicalZeroArgBodies (bodiesPrefix.take 10)
      (specsPrefix.take 10) = true := rfl

private theorem prefix_chunk_1 :
    allCanonicalZeroArgBodies ((bodiesPrefix.drop 10).take 10)
      ((specsPrefix.drop 10).take 10) = true := rfl

private theorem prefix_chunk_2 :
    allCanonicalZeroArgBodies ((bodiesPrefix.drop 20).take 10)
      ((specsPrefix.drop 20).take 10) = true := rfl

private theorem prefix_chunk_3 :
    allCanonicalZeroArgBodies ((bodiesPrefix.drop 30).take 10)
      ((specsPrefix.drop 30).take 10) = true := rfl

private theorem prefix_chunk_4 :
    allCanonicalZeroArgBodies ((bodiesPrefix.drop 40).take 10)
      ((specsPrefix.drop 40).take 10) = true := rfl

private theorem prefix_chunk_5 :
    allCanonicalZeroArgBodies ((bodiesPrefix.drop 50).take 10)
      ((specsPrefix.drop 50).take 10) = true := rfl

private theorem prefix_chunk_6 :
    allCanonicalZeroArgBodies (bodiesPrefix.drop 60)
      (specsPrefix.drop 60) = true := rfl

private theorem all_prefix_70 :
    allCanonicalZeroArgBodies bodiesPrefix specsPrefix = true :=
  all_zero_arg_split 10 prefix_chunk_0 <|
  all_zero_arg_split_drop 10 10 prefix_chunk_1 <|
  all_zero_arg_split_drop 20 10 prefix_chunk_2 <|
  all_zero_arg_split_drop 30 10 prefix_chunk_3 <|
  all_zero_arg_split_drop 40 10 prefix_chunk_4 <|
  all_zero_arg_split_drop 50 10 prefix_chunk_5 prefix_chunk_6

private theorem suffix_chunk_0 :
    allCanonicalZeroArgBodies (bodiesSuffix.take 8)
      (specsSuffix.take 8) = true := rfl

private theorem suffix_chunk_1 :
    allCanonicalZeroArgBodies (bodiesSuffix.drop 8)
      (specsSuffix.drop 8) = true := rfl

private theorem all_suffix_16 :
    allCanonicalZeroArgBodies bodiesSuffix specsSuffix = true :=
  all_zero_arg_split 8 suffix_chunk_0 suffix_chunk_1

private theorem prefix_tags_ok :
    allZeroArgTags (Spec.genericUnitCatalog.take 70) = true := rfl

private theorem suffix_tags_ok :
    allZeroArgTags (Spec.genericUnitCatalog.drop 74) = true := rfl

private theorem bodies_unique_identities :
    bodiesHaveUniqueIdentities Captured.program.bodies = true := rfl

private theorem getElem?_take_of_lt {α : Type} :
    ∀ (n k : Nat) (xs : List α),
      k < n →
      Trusted.MirSemantics.getElem? (xs.take n) k =
        Trusted.MirSemantics.getElem? xs k
  | 0, _, _, h => by cases h
  | _ + 1, _, [], _ => rfl
  | _ + 1, 0, _ :: _, _ => rfl
  | n + 1, k + 1, _ :: xs, h =>
    getElem?_take_of_lt n k xs (Nat.lt_of_succ_lt_succ h)

private theorem getElem?_drop {α : Type} :
    ∀ (n k : Nat) (xs : List α),
      Trusted.MirSemantics.getElem? (xs.drop n) k =
        Trusted.MirSemantics.getElem? xs (n + k)
  | 0, k, xs => by rw [Nat.zero_add]; rfl
  | n + 1, k, [] => by
    rw [Nat.succ_add]
    change Trusted.MirSemantics.getElem? ([] : List α) k = none
    cases k <;> rfl
  | n + 1, k, _ :: xs => by
    rw [Nat.succ_add]
    exact getElem?_drop n k xs

private theorem getElem?_map {α β : Type} (f : α → β) :
    ∀ (xs : List α) (k : Nat) (x : α),
      Trusted.MirSemantics.getElem? xs k = some x →
      Trusted.MirSemantics.getElem? (xs.map f) k = some (f x)
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by injection h with hEq; subst hEq; rfl
  | _ :: xs, k + 1, x, h => getElem?_map f xs k x h

private theorem bool_and_split_local {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true => exact ⟨rfl, h⟩

private theorem getElem?_tag_of_allZeroArgTags :
    ∀ {cs : List Spec.BodyContract} {k : Nat} {c : Spec.BodyContract},
      allZeroArgTags cs = true →
      Trusted.MirSemantics.getElem? cs k = some c →
      isZeroArgTag c = true
  | [], _, _, _, h => by cases h
  | _ :: _, 0, _, hAll, hGet => by
    injection hGet with hEq
    subst hEq
    exact (bool_and_split_local hAll).1
  | _ :: rest, _ + 1, _, hAll, hGet =>
    getElem?_tag_of_allZeroArgTags (bool_and_split_local hAll).2 hGet

private theorem getElem?_pair_of_allZeroArg :
    ∀ {bs : List Body} {es : List (String × Bool)} {k : Nat} {b : Body},
      allCanonicalZeroArgBodies bs es = true →
      Trusted.MirSemantics.getElem? bs k = some b →
      ∃ e : String × Bool,
        Trusted.MirSemantics.getElem? es k = some e ∧
        isCanonicalUnitMarkerBody b e.1 e.2 = true
  | [], _, _, _, _, hGet => by cases hGet
  | _ :: _, [], _, _, hAll, _ => by nomatch hAll
  | _ :: _, (id, isUns) :: _, 0, _, hAll, hGet => by
    injection hGet with hEq
    subst hEq
    exact ⟨(id, isUns), rfl, (bool_and_split_local hAll).1⟩
  | _ :: bs, (_, _) :: es, _ + 1, _, hAll, hGet =>
    getElem?_pair_of_allZeroArg (bs := bs) (es := es)
      (bool_and_split_local hAll).2 hGet

private theorem getElem?_body_of_allZeroArg :
    ∀ {bs : List Body} {es : List (String × Bool)} {k : Nat}
      {e : String × Bool},
      allCanonicalZeroArgBodies bs es = true →
      Trusted.MirSemantics.getElem? es k = some e →
      ∃ b : Body,
        Trusted.MirSemantics.getElem? bs k = some b ∧
        isCanonicalUnitMarkerBody b e.1 e.2 = true
  | _, [], _, _, _, hGet => by cases hGet
  | [], _ :: _, _, _, hAll, _ => by nomatch hAll
  | b₀ :: _, (_, _) :: _, 0, _, hAll, hGet => by
    injection hGet with hEq
    subst hEq
    exact ⟨b₀, rfl, (bool_and_split_local hAll).1⟩
  | _ :: bs, (_, _) :: es, _ + 1, _, hAll, hGet =>
    getElem?_body_of_allZeroArg (bs := bs) (es := es)
      (bool_and_split_local hAll).2 hGet

private theorem bodyContractAt_of_zeroArg {p : Program} {defId : DefId}
    {c : Spec.BodyContract}
    (hTag : isZeroArgTag c = true)
    (hZero : ZeroArgUnitBodyAt p defId (catalogSpec c).1 (catalogSpec c).2) :
    Spec.BodyContractAt p defId c := by
  cases c with
  | mk fin id =>
    cases fin with
    | mk val hlt =>
      cases val with
      | zero => exact hZero
      | succ val' =>
        cases val' with
        | zero => exact hZero
        | succ _ => nomatch hTag

private theorem nat_lt_or_add :
    ∀ (n m : Nat), m < n ∨ ∃ d : Nat, m = n + d
  | 0, m => Or.inr ⟨m, (Nat.zero_add m).symm⟩
  | n + 1, 0 => Or.inl (Nat.zero_lt_succ n)
  | n + 1, m + 1 =>
    match nat_lt_or_add n m with
    | Or.inl h => Or.inl (Nat.succ_lt_succ h)
    | Or.inr ⟨d, hd⟩ => Or.inr ⟨d, by rw [hd, Nat.succ_add]⟩

private theorem all_bodies_verified :
    ∀ (defId : DefId) (body : Body),
      Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body →
      BodyVerified Captured.program defId body
        (Spec.specs.safety body.identity) := by
  intro defId body hBody
  cases nat_lt_or_add 70 defId with
  | inl hLt =>
    have hPre : Trusted.MirSemantics.getElem? bodiesPrefix defId = some body := by
      rw [bodiesPrefix, getElem?_take_of_lt 70 defId _ hLt]
      exact hBody
    let ⟨_, _, hChk⟩ := getElem?_pair_of_allZeroArg all_prefix_70 hPre
    have ⟨hCanon, hNonEmpty⟩ := eq_canonicalUnitMarkerBody_of_check hChk
    exact (canonical_body_verified_and_at rfl rfl rfl hBody hCanon hNonEmpty).1
  | inr hGe =>
    let ⟨d, hd⟩ := hGe
    subst hd
    cases d with
    | zero =>
      change Trusted.MirSemantics.getElem? Captured.program.bodies 70 =
        some body at hBody
      have hEq : some Captured.body_70 = some body := hBody
      injection hEq with hb
      subst hb
      exact m70.1
    | succ d1 =>
      cases d1 with
      | zero =>
        change Trusted.MirSemantics.getElem? Captured.program.bodies 71 =
          some body at hBody
        have hEq : some Captured.body_71 = some body := hBody
        injection hEq with hb
        subst hb
        exact m71.1
      | succ d2 =>
        cases d2 with
        | zero =>
          change Trusted.MirSemantics.getElem? Captured.program.bodies 72 =
            some body at hBody
          have hEq : some Captured.body_72 = some body := hBody
          injection hEq with hb
          subst hb
          exact m72.1
        | succ d3 =>
          cases d3 with
          | zero =>
            change Trusted.MirSemantics.getElem? Captured.program.bodies 73 =
              some body at hBody
            have hEq : some Captured.body_73 = some body := hBody
            injection hEq with hb
            subst hb
            exact m73.1
          | succ k =>
            have hIdx : 70 + k.succ.succ.succ.succ = 74 + k := by
              change 70 + (k + 4) = (70 + 4) + k
              rw [Nat.add_comm k 4, ← Nat.add_assoc]
            rw [hIdx] at hBody
            rw [hIdx]
            have hSuf :
                Trusted.MirSemantics.getElem? bodiesSuffix k = some body := by
              rw [bodiesSuffix, getElem?_drop 74 k]
              exact hBody
            let ⟨_, _, hChk⟩ := getElem?_pair_of_allZeroArg all_suffix_16 hSuf
            have ⟨hCanon, hNonEmpty⟩ := eq_canonicalUnitMarkerBody_of_check hChk
            exact (canonical_body_verified_and_at rfl rfl rfl hBody hCanon
              hNonEmpty).1

private theorem all_contracts_at :
    ∀ (defId : DefId) (c : Spec.BodyContract),
      Trusted.MirSemantics.getElem? Spec.genericUnitCatalog defId = some c →
      Spec.BodyContractAt Captured.program defId c := by
  intro defId c hGet
  cases nat_lt_or_add 70 defId with
  | inl hLt =>
    have hPreGet :
        Trusted.MirSemantics.getElem? (Spec.genericUnitCatalog.take 70) defId =
          some c := by
      rw [getElem?_take_of_lt 70 defId _ hLt]
      exact hGet
    have hTag := getElem?_tag_of_allZeroArgTags prefix_tags_ok hPreGet
    have hSpecGet := getElem?_map catalogSpec _ defId c hPreGet
    let ⟨b, hBodyPre, hChk⟩ :=
      getElem?_body_of_allZeroArg all_prefix_70 hSpecGet
    have hBody :
        Trusted.MirSemantics.getElem? Captured.program.bodies defId = some b := by
      rw [bodiesPrefix, getElem?_take_of_lt 70 defId _ hLt] at hBodyPre
      exact hBodyPre
    have ⟨hCanon, hNonEmpty⟩ := eq_canonicalUnitMarkerBody_of_check hChk
    exact bodyContractAt_of_zeroArg hTag
      (canonical_body_verified_and_at (safetyPre := fun _ => True)
        rfl rfl rfl hBody hCanon hNonEmpty).2
  | inr hGe =>
    let ⟨d, hd⟩ := hGe
    subst hd
    cases d with
    | zero =>
      have hEq : some (contractAt 70 Spec.genericUnitCatalog) = some c := hGet
      injection hEq with hc
      subst hc
      exact m70.2
    | succ d1 =>
      cases d1 with
      | zero =>
        have hEq : some (contractAt 71 Spec.genericUnitCatalog) = some c := hGet
        injection hEq with hc
        subst hc
        exact m71.2
      | succ d2 =>
        cases d2 with
        | zero =>
          have hEq : some (contractAt 72 Spec.genericUnitCatalog) = some c := hGet
          injection hEq with hc
          subst hc
          exact m72.2
        | succ d3 =>
          cases d3 with
          | zero =>
            have hEq : some (contractAt 73 Spec.genericUnitCatalog) = some c := hGet
            injection hEq with hc
            subst hc
            exact m73.2
          | succ k =>
            have hIdx : 70 + k.succ.succ.succ.succ = 74 + k := by
              change 70 + (k + 4) = (70 + 4) + k
              rw [Nat.add_comm k 4, ← Nat.add_assoc]
            rw [hIdx] at hGet
            rw [hIdx]
            have hSufGet :
                Trusted.MirSemantics.getElem?
                  (Spec.genericUnitCatalog.drop 74) k = some c := by
              rw [getElem?_drop 74 k]
              exact hGet
            have hTag := getElem?_tag_of_allZeroArgTags suffix_tags_ok hSufGet
            have hSpecGet := getElem?_map catalogSpec _ k c hSufGet
            let ⟨b, hBodySuf, hChk⟩ :=
              getElem?_body_of_allZeroArg all_suffix_16 hSpecGet
            have hBody :
                Trusted.MirSemantics.getElem? Captured.program.bodies (74 + k) =
                  some b := by
              rw [bodiesSuffix, getElem?_drop 74 k] at hBodySuf
              exact hBodySuf
            have ⟨hCanon, hNonEmpty⟩ := eq_canonicalUnitMarkerBody_of_check hChk
            exact bodyContractAt_of_zeroArg hTag
              (canonical_body_verified_and_at (safetyPre := fun _ => True)
                rfl rfl rfl hBody hCanon hNonEmpty).2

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

private theorem list_length_append {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: rest, ys => by
    dsimp only [List.cons_append, List.length_cons]
    rw [list_length_append rest ys, Nat.succ_add]

private theorem list_take_length_of_le {α : Type} :
    ∀ {n : Nat} {xs : List α}, n ≤ xs.length → (xs.take n).length = n
  | 0, _, _ => rfl
  | n + 1, [], h => False.elim (Nat.not_succ_le_zero n h)
  | _ + 1, _ :: _, h =>
    congrArg Nat.succ (list_take_length_of_le (Nat.le_of_succ_le_succ h))

private theorem list_drop_length {α : Type} :
    ∀ (n : Nat) (xs : List α), (xs.drop n).length = xs.length - n
  | 0, xs => (Nat.sub_zero xs.length).symm
  | n + 1, [] => (Nat.zero_sub (n + 1)).symm
  | n + 1, _ :: rest => by
    change (rest.drop n).length = (rest.length + 1) - (n + 1)
    rw [list_drop_length n rest, Nat.succ_sub_succ]

private theorem list_take_append_exact {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).take xs.length = xs
  | [], _ => rfl
  | x :: rest, ys => congrArg (List.cons x) (list_take_append_exact rest ys)

private theorem list_take_append_of_length {α : Type} {xs ys : List α}
    {k : Nat} (h : xs.length = k) : (xs ++ ys).take k = xs := by
  subst h
  exact list_take_append_exact xs ys

private theorem list_drop_append_exact {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).drop xs.length = ys
  | [], _ => rfl
  | _ :: rest, ys => list_drop_append_exact rest ys

private theorem list_drop_append_of_length {α : Type} {xs ys : List α}
    {k : Nat} (h : xs.length = k) : (xs ++ ys).drop k = ys := by
  subst h
  exact list_drop_append_exact xs ys

private theorem replicate_add {α : Type} :
    ∀ (m n : Nat) (a : α),
      List.replicate (m + n) a = List.replicate m a ++ List.replicate n a
  | 0, n, a => by rw [Nat.zero_add]; rfl
  | m + 1, n, a => by
    rw [Nat.succ_add]
    exact congrArg (List.cons a) (replicate_add m n a)

private theorem initBytes?_append_of_some :
    ∀ {xs ys : List AllocByte} {rx ry : List UInt8},
      initBytes? xs = some rx →
      initBytes? ys = some ry →
      initBytes? (xs ++ ys) = some (rx ++ ry)
  | [], _, _, _, hx, hy => by
    injection hx with hEq
    subst hEq
    exact hy
  | .uninit :: _, _, _, _, hx, _ => by cases hx
  | .init b _ :: rest, ys, _, ry, hx, hy => by
    unfold initBytes? at hx
    cases hRest : initBytes? rest with
    | none => rw [hRest] at hx; cases hx
    | some rs =>
      rw [hRest] at hx
      injection hx with hEq
      subst hEq
      dsimp only [List.cons_append, initBytes?]
      rw [initBytes?_append_of_some hRest hy]

private theorem initBytes?_split :
    ∀ {xs ys : List AllocByte} {raw : List UInt8},
      initBytes? (xs ++ ys) = some raw →
      ∃ (rx ry : List UInt8),
        initBytes? xs = some rx ∧ initBytes? ys = some ry
  | [], ys, raw, h => ⟨[], raw, rfl, h⟩
  | .uninit :: _, _, _, h => by cases h
  | .init b _ :: rest, ys, _, h => by
    dsimp only [List.cons_append, initBytes?] at h
    cases hTail : initBytes? (rest ++ ys) with
    | none => rw [hTail] at h; cases h
    | some rTail =>
      rw [hTail] at h
      let ⟨rx, ry, hx, hy⟩ := initBytes?_split hTail
      refine ⟨b :: rx, ry, ?_, hy⟩
      unfold initBytes?
      rw [hx]

private theorem checkVal_bool_inv {v : Val} (h : checkVal v .bool = true) :
    ∃ b : Bool, v = .bool b := by
  have hTy := checkVal_iff_ty?.mp h
  cases v with
  | bool b => exact ⟨b, rfl⟩
  | unit | char _ | ordering _ | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _
  | rangeTo _
  | rangeFrom _ | range _ _ | optionVal _ | array _ | bytes _ => cases hTy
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

private theorem checkVal_unit_inv {v : Val} (h : checkVal v .unit = true) :
    v = .unit :=
  checkVal_unit_iff.mp h

/-! ### Base Primitive `Bytes` Lemmas -/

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
    have hu := checkVal_unit_inv hv
    subst hu
    exact ⟨[], rfl⟩
  · intro v bs hEnc
    unfold encodeVal at hEnc
    cases hcv : checkVal v .unit with
    | false => rw [hcv] at hEnc; cases hEnc
    | true =>
      rw [hcv] at hEnc
      have hu := checkVal_unit_inv hcv
      subst hu
      dsimp only at hEnc
      injection hEnc with hBs
      subst hBs
      exact ⟨rfl, [], rfl, rfl⟩

private theorem unit_unaligned : Spec.IsUnaligned .unit :=
  ⟨⟨0, 0⟩, rfl, rfl⟩

private theorem bool_fromZeros (endian : TargetEndian) :
    Spec.IsFromZeros endian .bool :=
  ⟨⟨1, 0⟩, .bool false, rfl, by cases endian <;> rfl, rfl⟩

private theorem bool_intoBytes (endian : TargetEndian) :
    Spec.IsIntoBytes endian .bool := by
  refine ⟨⟨1, 0⟩, rfl, ?_, ?_⟩
  · intro v hv
    let ⟨b, hb⟩ := checkVal_bool_inv hv
    subst hb
    exact ⟨[AllocByte.init (if b then 1 else 0) none], rfl⟩
  · intro v bs hEnc
    unfold encodeVal at hEnc
    cases hcv : checkVal v .bool with
    | false => rw [hcv] at hEnc; cases hEnc
    | true =>
      rw [hcv] at hEnc
      let ⟨b, hb⟩ := checkVal_bool_inv hcv
      subst hb
      dsimp only at hEnc
      injection hEnc with hBs
      subst hBs
      exact ⟨rfl, [if b then 1 else 0], rfl, rfl⟩

private theorem int_fromBytes (endian : TargetEndian) (w : IntWidth)
    (s : Bool) : Spec.IsFromBytes endian (.int w s) := by
  refine ⟨intLayout w, rfl, fun bs raw hbs hraw => ?_⟩
  have hrawLen : raw.length = w.byteSize :=
    (initBytes?_length hraw).trans (hbs.trans (intLayout_size_eq_byteSize w))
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
    rw [hbs, Anneal.InitLemmas.nat_beq_refl]
    rfl
  unfold decodeVal
  dsimp only [layoutOfTy]
  rw [ite_bool_false hLenBeq, ite_bool_false (intLayout_size_beq_zero w),
    hraw]
  dsimp only [evalConstLit]
  rw [show BitVec.ofNat 128 (decodeUInt endian raw) = bits from rfl,
    hTrunc, ite_bool_false (bv128_bne_self_eq_false bits)]
  exact ⟨.scalar ⟨w, s, bits⟩, rfl, checkVal_scalar_of_toNat_lt hBitsLt⟩

private theorem int_fromZeros (endian : TargetEndian) (w : IntWidth)
    (s : Bool) : Spec.IsFromZeros endian (.int w s) := by
  let ⟨layout, hLay, hAll⟩ := int_fromBytes endian w s
  let ⟨v, hDec, hCv⟩ :=
    hAll (List.replicate layout.size (AllocByte.init 0 none))
      (List.replicate layout.size 0)
      (list_length_replicate layout.size (AllocByte.init 0 none))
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

/-! ### Part 2A: `UnalignMemorySound` -/

private theorem nat_beq_zero_of_pos {n : Nat} (h : 0 < n) :
    Nat.beq n 0 = false := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 h)
  | succ _ => rfl

private theorem isAligned_zero_eq_true (a : Allocation) (off : Nat) :
    isAligned a off 0 = true := by
  unfold isAligned
  have hBle : Nat.ble 0 a.alignLog2 = true :=
    Nat.ble_eq_true_of_le (Nat.zero_le a.alignLog2)
  have hMod : Nat.mod off (Nat.pow 2 0) = 0 := Nat.mod_one off
  rw [hBle, hMod]
  rfl

private theorem unalign_write_read_any
    (alloc : Allocation) (nextId off : Nat) (ty : MirTy)
    (layout : LayoutData) (v : Val) (bs : List AllocByte)
    (hLive : alloc.live = true)
    (hMut : alloc.mutability = .mut)
    (_hLay : layoutOfTy ty = some layout)
    (hPos : 0 < layout.size)
    (_hEnc : encodeVal profileTargetEndian ty v = .ok bs)
    (hBsLen : bs.length = layout.size)
    (hFit : off + layout.size ≤ alloc.bytes.length) :
    let m : MemoryState := { nextAllocId := nextId, allocations := [alloc] }
    let place : MemPlace := ⟨alloc.allocId, off⟩
    ∃ m' : MemoryState,
      writeBytes m place 0 bs = .ok m' ∧
      readBytes m' place layout.size 0 = .ok bs := by
  intro m place
  have hBsPos : 0 < bs.length := by rw [hBsLen]; exact hPos
  have hBsBeq0 : Nat.beq bs.length 0 = false := nat_beq_zero_of_pos hBsPos
  have hSizeBeq0 : Nat.beq layout.size 0 = false := nat_beq_zero_of_pos hPos
  have hIdRefl : Nat.beq alloc.allocId alloc.allocId = true :=
    Anneal.InitLemmas.nat_beq_refl alloc.allocId
  have hFitBs : off + bs.length ≤ alloc.bytes.length := by
    rw [hBsLen]; exact hFit
  have hInB : isInBounds alloc off bs.length = true :=
    Nat.ble_eq_true_of_le hFitBs
  have hAl : isAligned alloc off 0 = true := isAligned_zero_eq_true alloc off
  let bytes' := alloc.bytes.take off ++ bs ++
    alloc.bytes.drop (off + bs.length)
  let alloc' : Allocation := { alloc with bytes := bytes' }
  let m' : MemoryState := { nextAllocId := nextId, allocations := [alloc'] }
  refine ⟨m', ?_, ?_⟩
  · unfold writeBytes
    dsimp only [m, place, findAllocation]
    rw [ite_bool_true hIdRefl]
    dsimp only
    rw [ite_bool_false hBsBeq0]
    have hGuard :
        (!alloc.live || !isInBounds alloc off bs.length ||
          !isAligned alloc off 0) = false := by
      rw [hLive, hInB, hAl]; rfl
    rw [ite_bool_false hGuard, hMut]
    dsimp only [replaceAllocation, m', alloc', bytes']
    rw [ite_bool_true hIdRefl, hMut]
  · have hOffLe : off ≤ alloc.bytes.length :=
      Nat.le_trans (Nat.le_add_right off layout.size) hFit
    have hTakeLen : (alloc.bytes.take off).length = off :=
      list_take_length_of_le hOffLe
    have hBytes'Len : bytes'.length = alloc.bytes.length := by
      dsimp only [bytes']
      rw [list_length_append, list_length_append, hTakeLen,
        list_drop_length (off + bs.length) alloc.bytes,
        Nat.add_sub_of_le hFitBs]
    have hInB' : isInBounds alloc' off layout.size = true := by
      unfold isInBounds
      rw [hBytes'Len]
      exact Nat.ble_eq_true_of_le hFit
    have hAl' : isAligned alloc' off 0 = true :=
      isAligned_zero_eq_true alloc' off
    unfold readBytes
    dsimp only [m', place, findAllocation]
    have hIdRefl' : Nat.beq alloc'.allocId alloc.allocId = true := hIdRefl
    rw [ite_bool_true hIdRefl']
    dsimp only
    rw [ite_bool_false hSizeBeq0]
    have hGuard' :
        (!alloc'.live || !isInBounds alloc' off layout.size ||
          !isAligned alloc' off 0) = false := by
      change (!alloc.live || !isInBounds alloc' off layout.size ||
        !isAligned alloc' off 0) = false
      rw [hLive, hInB', hAl']; rfl
    rw [ite_bool_false hGuard']
    dsimp only [alloc']
    have hSlice : (bytes'.drop off).take layout.size = bs := by
      have hAssoc :
          bytes' = alloc.bytes.take off ++
            (bs ++ alloc.bytes.drop (off + bs.length)) :=
        List.append_assoc _ _ _
      rw [hAssoc, list_drop_append_of_length hTakeLen,
        list_take_append_of_length hBsLen]
    rw [hSlice]

private theorem writeBytes_misaligned_arena (bs : List AllocByte)
    (w : IntWidth) (hw : w ≠ .i8) (hLen : bs.length = w.byteSize) :
    writeBytes Spec.sampleUnalignedArena ⟨1, 1⟩ (intLayout w).alignLog2 bs =
      .error .undefined := by
  have hAlFalse :
      isAligned
        { allocId := 1, alignLog2 := 4, mutability := .mut,
          bytes := List.replicate 17 .uninit, live := true }
        1 (intLayout w).alignLog2 = false := by
    cases w with
    | i8 => exact False.elim (hw rfl)
    | i16 | i32 | i64 | i128 | isize => rfl
  have hBeq0 : Nat.beq bs.length 0 = false := by
    cases w with
    | i8 => exact False.elim (hw rfl)
    | i16 | i32 | i64 | i128 | isize => rw [hLen]; rfl
  unfold writeBytes
  dsimp only [Spec.sampleUnalignedArena, findAllocation]
  rw [ite_bool_true (rfl : Nat.beq 1 1 = true)]
  dsimp only
  rw [ite_bool_false hBeq0]
  have hGuard :
      (!true ||
        !isInBounds
          { allocId := 1, alignLog2 := 4, mutability := .mut,
            bytes := List.replicate 17 .uninit, live := true }
          1 bs.length ||
        !isAligned
          { allocId := 1, alignLog2 := 4, mutability := .mut,
            bytes := List.replicate 17 .uninit, live := true }
          1 (intLayout w).alignLog2) = true := by
    rw [hAlFalse]
    exact Bool.or_true _
  rw [ite_bool_true hGuard]

private theorem storeIndirect_misaligned_arena (w : IntWidth) (s : Bool)
    (hw : w ≠ .i8) (v : Val) (hv : checkVal v (.int w s) = true) :
    storeIndirect Spec.sampleUnalignedArena (.int w s) ⟨1, 1⟩ v =
      .error .undefined := by
  let ⟨bits, hvEq, _⟩ := checkVal_int_iff.mp hv
  subst hvEq
  unfold storeIndirect
  dsimp only [layoutOfTy]
  unfold encodeVal
  rw [hv, ite_bool_false (rfl : (!true) = false)]
  dsimp only
  refine writeBytes_misaligned_arena _ w hw ?_
  rw [list_length_map, encodeUInt_length]

private theorem unalign_u32_roundtrip (x : BitVec 32) :
    ∃ (bs : List AllocByte) (m' : MemoryState),
      encodeVal profileTargetEndian (.int .i32 false) (Spec.u32Val x) =
        .ok bs ∧
      writeBytes Spec.sampleUnalignedArena ⟨1, 1⟩ 0 bs = .ok m' ∧
      readBytes m' ⟨1, 1⟩ 4 0 = .ok bs ∧
      decodeVal profileTargetEndian (.int .i32 false) bs =
        .ok (some (Spec.u32Val x)) := by
  have hv : checkVal (Spec.u32Val x) (.int .i32 false) = true := u32_valid x
  have hBitsNat : (BitVec.ofNat 128 x.toNat).toNat = x.toNat :=
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))
  let raw := encodeUInt profileTargetEndian 4 (BitVec.ofNat 128 x.toNat).toNat
  let bs := raw.map (fun b => AllocByte.init b none)
  have hEnc :
      encodeVal profileTargetEndian (.int .i32 false) (Spec.u32Val x) =
        .ok bs := by
    unfold encodeVal
    rw [hv]
    rfl
  have hBsLen : bs.length = 4 := by
    dsimp only [bs, raw]
    rw [list_length_map, encodeUInt_length]
  have hArenaLen : 1 + 4 ≤ (List.replicate 17 AllocByte.uninit).length := by
    rw [list_length_replicate]
    decide
  let ⟨m', hWr, hRd⟩ :=
    unalign_write_read_any
      { allocId := 1, alignLog2 := 4, mutability := .mut,
        bytes := List.replicate 17 .uninit, live := true }
      2 1 (.int .i32 false) ⟨4, 2⟩ (Spec.u32Val x) bs
      rfl rfl rfl (by decide) hEnc hBsLen hArenaLen
  refine ⟨bs, m', hEnc, hWr, hRd, ?_⟩
  have hDecRaw : decodeUInt profileTargetEndian raw = x.toNat := by
    dsimp only [raw, profileTargetEndian, encodeUInt, decodeUInt]
    rw [list_reverse_reverse, hBitsNat, natOfLeBytes_leBytesOfNat 4 x.toNat]
    exact Nat.mod_eq_of_lt x.isLt
  have hLenBeq : (!Nat.beq bs.length 4) = false := by
    rw [hBsLen]; rfl
  let bits : BitVec 128 := BitVec.ofNat 128 x.toNat
  have hBitsLt : bits.toNat < intWidthModulus .i32 := by
    dsimp only [bits]
    rw [hBitsNat]
    exact x.isLt
  have hTrunc : truncateBits .i32 bits = bits :=
    truncateBits_of_toNat_lt hBitsLt
  unfold decodeVal
  dsimp only [layoutOfTy, intLayout]
  rw [ite_bool_false hLenBeq, ite_bool_false (rfl : Nat.beq 4 0 = false),
    initBytes?_map_init raw]
  dsimp only [evalConstLit]
  rw [hDecRaw]
  rw [show BitVec.ofNat 128 x.toNat = bits from rfl, hTrunc,
    ite_bool_false (bv128_bne_self_eq_false bits)]
  rfl

private theorem unalign_memory_sound : Spec.UnalignMemorySound := by
  refine ⟨unalign_write_read_any, ?_, unalign_u32_roundtrip⟩
  intro w s hw
  refine ⟨?_, storeIndirect_misaligned_arena w s hw⟩
  cases w with
  | i8 => exact False.elim (hw rfl)
  | i16 | i32 | i64 | i128 | isize => rfl

/-! ### Part 2B: `ArrayCodecSound` -/

private theorem array_fromZeros_lift (endian : TargetEndian) (ty : MirTy) :
    ∀ (n : Nat), Spec.IsFromZeros endian ty → Spec.ArrayFromZeros endian ty n
  | 0, ⟨layout, _, hLay, _, _⟩ => by
    refine ⟨layout, [], hLay, ?_, rfl, fun _ hMem => by cases hMem⟩
    rw [Nat.zero_mul]
    rfl
  | n + 1, hFz => by
    let ⟨layout, v0, hLay, hDec0, hCv0⟩ := hFz
    let ⟨layout', vs, hLay', hDecRest, hLenVs, hAllCv⟩ :=
      array_fromZeros_lift endian ty n hFz
    rw [hLay] at hLay'
    injection hLay' with hEqL
    subst hEqL
    refine ⟨layout, v0 :: vs, hLay, ?_, congrArg Nat.succ hLenVs, ?_⟩
    · have hMul : (n + 1) * layout.size = layout.size + n * layout.size := by
        rw [Nat.succ_mul, Nat.add_comm]
      let zElem := List.replicate layout.size (AllocByte.init 0 none)
      let zRest := List.replicate (n * layout.size) (AllocByte.init 0 none)
      have hRep :
          List.replicate ((n + 1) * layout.size) (AllocByte.init 0 none) =
            zElem ++ zRest := by
        rw [hMul]
        exact replicate_add layout.size (n * layout.size) _
      have hZElemLen : zElem.length = layout.size :=
        list_length_replicate layout.size _
      have hTotLen :
          (List.replicate ((n + 1) * layout.size)
            (AllocByte.init 0 none)).length = (n + 1) * layout.size :=
        list_length_replicate _ _
      have hLenBeq :
          (!Nat.beq
            (List.replicate ((n + 1) * layout.size)
              (AllocByte.init 0 none)).length
            ((n + 1) * layout.size)) = false := by
        rw [hTotLen, Anneal.InitLemmas.nat_beq_refl]; rfl
      unfold Spec.decodeArray
      rw [ite_bool_false hLenBeq, hRep, ← hZElemLen,
        list_take_append_exact zElem zRest,
        list_drop_append_exact zElem zRest,
        hZElemLen, hDec0, hDecRest]
    · intro v hMem
      cases hMem with
      | head => exact hCv0
      | tail _ hTail => exact hAllCv v hTail

private theorem array_fromBytes_lift (endian : TargetEndian) (ty : MirTy) :
    ∀ (n : Nat), Spec.IsFromBytes endian ty → Spec.ArrayFromBytes endian ty n
  | 0, ⟨layout, hLay, _⟩ => by
    refine ⟨layout, hLay, fun bs _ hbs _ => ?_⟩
    rw [Nat.zero_mul] at hbs
    cases bs with
    | nil => exact ⟨[], rfl, rfl, fun _ hMem => by cases hMem⟩
    | cons _ _ => cases hbs
  | n + 1, hFb => by
    let ⟨layout, hLay, hElemFb⟩ := hFb
    let ⟨layout', hLay', hRestFb⟩ := array_fromBytes_lift endian ty n hFb
    rw [hLay] at hLay'
    injection hLay' with hEqL
    subst hEqL
    refine ⟨layout, hLay, fun bs raw hbs hraw => ?_⟩
    have hMul : (n + 1) * layout.size = layout.size + n * layout.size := by
      rw [Nat.succ_mul, Nat.add_comm]
    have hSizeLe : layout.size ≤ bs.length := by
      rw [hbs, hMul]
      exact Nat.le_add_right layout.size (n * layout.size)
    have hTakeLen : (bs.take layout.size).length = layout.size :=
      list_take_length_of_le hSizeLe
    have hDropLen : (bs.drop layout.size).length = n * layout.size := by
      rw [list_drop_length, hbs, hMul, Nat.add_comm, Nat.add_sub_cancel]
    have hSplitEq : bs.take layout.size ++ bs.drop layout.size = bs :=
      list_take_append_drop layout.size bs
    have hrawSplit :
        initBytes? (bs.take layout.size ++ bs.drop layout.size) = some raw := by
      rw [hSplitEq]; exact hraw
    let ⟨rx, ry, hrx, hry⟩ := initBytes?_split hrawSplit
    let ⟨v0, hDec0, hCv0⟩ := hElemFb (bs.take layout.size) rx hTakeLen hrx
    let ⟨vs, hDecRest, hLenVs, hAllCv⟩ :=
      hRestFb (bs.drop layout.size) ry hDropLen hry
    have hLenBeq : (!Nat.beq bs.length ((n + 1) * layout.size)) = false := by
      rw [hbs, Anneal.InitLemmas.nat_beq_refl]; rfl
    refine ⟨v0 :: vs, ?_, congrArg Nat.succ hLenVs, ?_⟩
    · unfold Spec.decodeArray
      rw [ite_bool_false hLenBeq, hDec0, hDecRest]
    · intro v hMem
      cases hMem with
      | head => exact hCv0
      | tail _ hTail => exact hAllCv v hTail

private theorem list_map_append {α β : Type} (f : α → β) :
    ∀ (xs ys : List α), (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | x :: rest, ys => congrArg (List.cons (f x)) (list_map_append f rest ys)

private theorem array_intoBytes_lift (endian : TargetEndian) (ty : MirTy) :
    ∀ (n : Nat), Spec.IsIntoBytes endian ty → Spec.ArrayIntoBytes endian ty n
  | 0, ⟨layout, hLay, _, _⟩ => by
    refine ⟨layout, hLay, fun vs hLen _ => ?_⟩
    cases vs with
    | nil =>
      rw [Nat.zero_mul]
      exact ⟨[], [], rfl, rfl, rfl, rfl⟩
    | cons _ _ => cases hLen
  | n + 1, hIb => by
    let ⟨layout, hLay, hEncOk, hEncProp⟩ := hIb
    let ⟨layout', hLay', hRestIb⟩ := array_intoBytes_lift endian ty n hIb
    rw [hLay] at hLay'
    injection hLay' with hEqL
    subst hEqL
    refine ⟨layout, hLay, fun vs hLen hAllCv => ?_⟩
    cases vs with
    | nil => cases hLen
    | cons v0 rest =>
      have hRestLen : rest.length = n := Nat.succ.inj hLen
      have hCv0 : checkVal v0 ty = true := hAllCv v0 (.head _)
      let ⟨bs0, hEnc0⟩ := hEncOk v0 hCv0
      let ⟨hbs0Len, raw0, hraw0, hbs0Map⟩ := hEncProp v0 bs0 hEnc0
      let ⟨bsRest, rawRest, hEncRest, hbsRestLen, hrawRest, hbsRestMap⟩ :=
        hRestIb rest hRestLen (fun v hv => hAllCv v (.tail _ hv))
      refine ⟨bs0 ++ bsRest, raw0 ++ rawRest, ?_, ?_,
        initBytes?_append_of_some hraw0 hrawRest, ?_⟩
      · unfold Spec.encodeArray
        rw [hEnc0, hEncRest]
      · rw [list_length_append, hbs0Len, hbsRestLen, Nat.succ_mul, Nat.add_comm]
      · rw [list_map_append, ← hbs0Map, ← hbsRestMap]

private theorem array_codec_sound : Spec.ArrayCodecSound := by
  refine ⟨fun endian ty n =>
      ⟨array_fromZeros_lift endian ty n,
       array_fromBytes_lift endian ty n,
       array_intoBytes_lift endian ty n⟩,
    fun endian w s n =>
      ⟨array_fromZeros_lift endian (.int w s) n (int_fromZeros endian w s),
       array_fromBytes_lift endian (.int w s) n (int_fromBytes endian w s),
       array_intoBytes_lift endian (.int w s) n (int_intoBytes endian w s)⟩,
    fun endian => ?_⟩
  have hBad :
      Spec.decodeArray endian .bool 1 4
        [.init 0 none, .init 0 none, .init 2 none, .init 0 none] =
      .error .undefined := by
    cases endian <;> rfl
  refine ⟨array_fromZeros_lift endian .bool 4 (bool_fromZeros endian),
    array_intoBytes_lift endian .bool 4 (bool_intoBytes endian),
    hBad,
    fun ⟨layout, hLay, hAll⟩ => ?_⟩
  injection hLay with hEqL
  subst hEqL
  let ⟨_, hOk, _, _⟩ :=
    hAll [.init 0 none, .init 0 none, .init 2 none, .init 0 none]
      [0, 0, 2, 0] rfl rfl
  rw [hBad] at hOk
  cases hOk

/-! ### Part 2C: `MaybeUninitSound` -/

private theorem maybeUninit_sound : Spec.MaybeUninitSound := by
  intro endian w s
  let uninitBuf := List.replicate w.byteSize AllocByte.uninit
  have hInit : initBytes? uninitBuf = none := by
    cases w <;> rfl
  have hDec : decodeVal endian (.int w s) uninitBuf = .ok none := by
    cases endian <;> cases w <;> cases s <;> rfl
  refine ⟨hInit, hDec, fun v hEnc => ?_⟩
  let ⟨_, _, _, hEncProp⟩ := int_intoBytes endian w s
  have ⟨_, raw, hSome, _⟩ := hEncProp v uninitBuf hEnc
  rw [hInit] at hSome
  cases hSome

/-! ### Part 2D: `PointerAndZstSound` -/

private theorem uint8_eq_zero_of_toNat_eq_zero {b : UInt8}
    (h : b.toNat = 0) : b = 0 := by
  cases b with
  | ofBitVec bv =>
    cases bv with
    | ofFin f =>
      cases f with
      | mk val isLt =>
        cases h
        rfl

private theorem natOfLeBytes_eq_zero_iff_replicate :
    ∀ (xs : List UInt8),
      natOfLeBytes xs = 0 ↔ xs = List.replicate xs.length (0 : UInt8)
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | b :: rest => by
    constructor
    · intro hZero
      unfold natOfLeBytes at hZero
      have hb0 : b.toNat = 0 := by
        cases hb : b.toNat with
        | zero => rfl
        | succ k =>
          rw [hb, Nat.succ_add] at hZero
          cases hZero
      have hMul0 : 256 * natOfLeBytes rest = 0 := by
        rw [hb0, Nat.zero_add] at hZero
        exact hZero
      have hRest0 : natOfLeBytes rest = 0 := by
        cases hr : natOfLeBytes rest with
        | zero => rfl
        | succ k =>
          rw [hr, Nat.mul_succ] at hMul0
          cases hMul0
      have hbZ : b = 0 := uint8_eq_zero_of_toNat_eq_zero hb0
      have hRestRep : rest = List.replicate rest.length 0 :=
        (natOfLeBytes_eq_zero_iff_replicate rest).mp hRest0
      subst hbZ
      exact congrArg (List.cons 0) hRestRep
    · intro hRep
      injection hRep with hb hRest
      subst hb
      have hRest0 : natOfLeBytes rest = 0 :=
        (natOfLeBytes_eq_zero_iff_replicate rest).mpr hRest
      unfold natOfLeBytes
      rw [hRest0]
      rfl

private theorem decodeUInt_eight_zero_iff (endian : TargetEndian)
    (raw : List UInt8) (hLen : raw.length = 8) :
    decodeUInt endian raw = 0 ↔ raw = List.replicate 8 (0 : UInt8) := by
  cases endian with
  | little =>
    unfold decodeUInt
    rw [natOfLeBytes_eq_zero_iff_replicate raw, hLen]
  | big =>
    unfold decodeUInt
    rw [natOfLeBytes_eq_zero_iff_replicate raw.reverse,
      list_length_reverse, hLen]
    constructor
    · intro hRev
      have h1 := congrArg List.reverse hRev
      rw [list_reverse_reverse, reverse_replicate] at h1
      exact h1
    · intro hRaw
      rw [hRaw, reverse_replicate]

private theorem pointer_and_zst_sound : Spec.PointerAndZstSound := by
  refine ⟨⟨rfl, fun endian => ⟨?_, ?_, decodeUInt_eight_zero_iff endian⟩⟩,
    ⟨rfl,
      fun endian =>
        ⟨unit_fromZeros endian, unit_fromBytes endian,
         unit_intoBytes endian, unit_unaligned⟩,
      fun m place a hFound => ?_⟩⟩
  · cases endian <;> rfl
  · cases endian <;> (intro h; cases h)
  · refine ⟨?_, ?_⟩
    · unfold readBytes
      rw [hFound]
      dsimp only
      rw [isAligned_zero_eq_true a place.offset]
      rfl
    · unfold writeBytes
      rw [hFound]
      dsimp only
      rw [isAligned_zero_eq_true a place.offset]
      rfl

private theorem generic_wrapper_and_array_model_spec :
    Spec.GenericWrapperAndArrayModelSpec :=
  ⟨unalign_memory_sound,
   array_codec_sound,
   maybeUninit_sound,
   pointer_and_zst_sound⟩

/-! ## Top-Level Proof-Unit Theorem -/

theorem verify : Expected.claim :=
  ⟨rfl, rfl, rfl, rfl, rfl, bodies_unique_identities,
   all_bodies_verified,
   ⟨⟨rfl, all_contracts_at⟩, generic_wrapper_and_array_model_spec⟩⟩

end Proof
