-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.LoopInvV2
public import Anneal.LoopInvV2.CountCanary
public import Anneal.MirWp.Scalars
public import Anneal.MirWp.Reflection
public import Anneal.InitLemmas

public section

namespace Anneal.LoopInvV2.PushCanary

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.LoopInvV2
open Anneal.LoopInvV2.CountCanary

/-!
# Profile v2 Loop Canary: a Captured `Vec::push` Loop

`fillBody` is the Profile v2 MIR that `anneal-rustc-capture` (with
`--panic abort --overflow-checks`) produces for

```
pub fn fill(n: usize) -> Vec<u8> {
    let mut v = Vec::new();
    let mut i = 0;
    while i < n {
        v.push(7);
        i += 1;
    }
    v
}
```

written with the abbreviations `byteTy`, `vecTy`, `usizeTy`, `usizeConst`, and
`unitConst`. `Vec::new` and `Vec::push` are `coreCall` terminators, and the
loop body borrows `v` with `_10 = &mut v`, which moves `v` into a stack
allocation on the first iteration. `fill_spec` proves, for every valid query
whose argument `n` is at most `2^62`, that the program returns a vector of
length `n`; `fill_bytes_spec` adds that its buffer holds `n` bytes `7`. The
trip count is the symbolic argument.

The proof peels the first iteration, which moves `v` into memory and
allocates a buffer of capacity `8`, and then uses `wpLoopV2_countdown` with
the structural loop head `LoopHeadV2`. The loop-head memory invariant
(`HeapOk`) is the caller's allocations, the stack allocation of `v` holding
the handle of the live buffer, the retired buffers, and the live buffer of
capacity `cap ≥ i` holding `i` bytes `7`. A push either writes into spare
capacity (`push_inplace`) or retires the full buffer and copies it into a
fresh one of `grownCap cap` bytes (`push_grow`).

The bound `n ≤ 2^62` is exact for the model: once the capacity reaches
`2^62`, the next growth would exceed `isize::MAX`, which `vecGrowCap` rejects
as a capacity-overflow panic.
-/

/-! ## The Captured Program -/

/-- `u8`. -/
abbrev byteTy : MirTy := .int .i8 false

/-- `Vec<u8>`. -/
abbrev vecTy : MirTy := .vec byteTy

/-- Entry block `bb0`: `let mut v = Vec::new();`. -/
@[expose] def fillBb0 : BasicBlock := {
  statements := [.storageLive 2]
  terminator := .coreCall (.vecNew byteTy) [] ⟨2, []⟩ (some 1) .unreachable
}

/-- `bb1`: `let mut i = 0;`. -/
@[expose] def fillBb1 : BasicBlock := {
  statements := [.storageLive 3, .assign ⟨3, []⟩ (.use (usizeConst 0)),
    .storageLive 4]
  terminator := .goto 2
}

/-- Loop header `bb2`: `switchInt(i < n) -> [0: bb6, otherwise: bb3]`. -/
@[expose] def fillBb2 : BasicBlock := {
  statements := [.storageLive 6, .storageLive 7,
    .assign ⟨7, []⟩ (.use (.copy ⟨3, []⟩)), .storageLive 8,
    .assign ⟨8, []⟩ (.use (.copy ⟨1, []⟩)),
    .assign ⟨6, []⟩ (.binaryOp .lt (.move ⟨7, []⟩) (.move ⟨8, []⟩))]
  terminator := .switchInt (.move ⟨6, []⟩) ⟨[(BitVec.ofNat 128 0, 6)], 3⟩
}

/-- Loop body `bb3`: `v.push(7)` through `_10 = &mut v`. -/
@[expose] def fillBb3 : BasicBlock := {
  statements := [.storageDead 8, .storageDead 7, .storageLive 9,
    .storageLive 10, .assign ⟨10, []⟩ (.ref .mut ⟨2, []⟩)]
  terminator := .coreCall .vecPush [.move ⟨10, []⟩,
      .constant ⟨byteTy, .scalar (BitVec.ofNat 128 7)⟩]
    ⟨9, []⟩ (some 4) .unreachable
}

/-- Loop body `bb4`: `_11 = AddWithOverflow(i, 1)` and its overflow check. -/
@[expose] def fillBb4 : BasicBlock := {
  statements := [.storageDead 10, .storageDead 9,
    .assign ⟨11, []⟩
      (.binaryOp .addWithOverflow (.copy ⟨3, []⟩) (usizeConst 1))]
  terminator := .assert (.move ⟨11, [.field 1 .bool]⟩) false
    (.overflow .add) 5 .unreachable
}

/-- Loop body `bb5`: `i = move _11.0` and back to the header. -/
@[expose] def fillBb5 : BasicBlock := {
  statements := [.assign ⟨3, []⟩ (.use (.move ⟨11, [.field 0 usizeTy]⟩)),
    .assign ⟨5, []⟩ (.use unitConst), .storageDead 6]
  terminator := .goto 2
}

/-- Exit block `bb6`: return `v`. -/
@[expose] def fillBb6 : BasicBlock := {
  statements := [.storageDead 8, .storageDead 7, .storageLive 13,
    .assign ⟨4, []⟩ (.use unitConst), .storageDead 13, .storageDead 6,
    .storageDead 4, .assign ⟨0, []⟩ (.use (.move ⟨2, []⟩)), .storageDead 3,
    .storageDead 2]
  terminator := .return_
}

/-- Captured body of `fill`. -/
@[expose] def fillBody : Body := {
  argumentCount := 1
  locals := [vecTy, usizeTy, vecTy, usizeTy, .unit, .unit, .bool, usizeTy,
    usizeTy, .unit, .ref .mut vecTy, .tuple [usizeTy, .bool], .never, .unit,
    .never]
  basicBlocks := [fillBb0, fillBb1, fillBb2, fillBb3, fillBb4, fillBb5,
    fillBb6]
  identity := stringAppend
    (String.ofList [Char.ofNat 114, Char.ofNat 117, Char.ofNat 115,
      Char.ofNat 116, Char.ofNat 45, Char.ofNat 112, Char.ofNat 97,
      Char.ofNat 116, Char.ofNat 104, Char.ofNat 45, Char.ofNat 118,
      Char.ofNat 49, Char.ofNat 58, Char.ofNat 58, Char.ofNat 102,
      Char.ofNat 105])
    (String.ofList [Char.ofNat 108, Char.ofNat 108])
}

/-- Captured program of `fill`. -/
@[expose] def fillProg : Program := {
  pointerWidthBits := 64
  mirProfileVersion := 2
  scope := .unit
  entryDefId := 0
  bodies := [fillBody]
  overflowChecks := true
  panicStrategy := .abort
  hasLocalPanicHandler := false
}

theorem fillBody_get : Trusted.MirSemantics.getElem? fillProg.bodies 0 =
    some fillBody := rfl

/-- `fill` is statically admitted. -/
theorem fill_admitted : BodyStaticAdmittedV2 fillProg fillBody = true :=
  rfl

/-! ## List and Arithmetic Helpers -/

theorem list_take_zero (l : List AllocByte) : l.take 0 = [] := rfl

theorem list_replicate_succ' (x : AllocByte) :
    ∀ k : Nat, List.replicate (k + 1) x = List.replicate k x ++ [x]
  | 0 => rfl
  | k + 1 => congrArg (x :: ·) (list_replicate_succ' x k)

theorem list_length_replicate (x : AllocByte) :
    ∀ k : Nat, (List.replicate k x).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (list_length_replicate x k)

theorem list_take_append_eq (A B : List AllocByte) :
    ∀ n : Nat, A.length = n → (A ++ B).take n = A := by
  induction A with
  | nil => intro n hn; subst hn; rfl
  | cons a as ih =>
    intro n hn
    cases n with
    | zero => cases hn
    | succ k =>
      injection hn with hk
      exact congrArg (a :: ·) (ih k hk)

theorem list_drop_append_eq (A B : List AllocByte) :
    ∀ n : Nat, A.length = n → (A ++ B).drop n = B := by
  induction A with
  | nil => intro n hn; subst hn; rfl
  | cons a as ih =>
    intro n hn
    cases n with
    | zero => cases hn
    | succ k =>
      injection hn with hk
      exact ih k hk

theorem list_drop_replicate (x : AllocByte) :
    ∀ k n : Nat, (List.replicate n x).drop k = List.replicate (n - k) x
  | 0, n => rfl
  | k + 1, 0 => by rw [Nat.zero_sub]; rfl
  | k + 1, n + 1 => by
    rw [Nat.add_sub_add_right]
    exact list_drop_replicate x k n

theorem list_drop_of_length (l : List AllocByte) :
    ∀ n : Nat, l.length = n → l.drop n = [] := by
  induction l with
  | nil => intro n hn; subst hn; rfl
  | cons a as ih =>
    intro n hn
    cases n with
    | zero => cases hn
    | succ k =>
      injection hn with hk
      exact ih k hk

theorem list_append_nil' (l : List AllocByte) : l ++ [] = l := by
  induction l with
  | nil => rfl
  | cons a as ih => exact congrArg (a :: ·) ih

theorem isSliceAllInit_sev : ∀ k : Nat,
    isSliceAllInit (List.replicate k (AllocByte.init 7 none)) = true
  | 0 => rfl
  | k + 1 => isSliceAllInit_sev k

theorem nat_sub_succ_succ {c i : Nat} (h : i < c) :
    c - i = (c - (i + 1)) + 1 := by
  rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]

theorem nat_max_eq_right {a b : Nat} (h : a ≤ b) : Nat.max a b = b := by
  unfold Nat.max
  exact Anneal.InitLemmas.ite_true_of h

theorem nat_max_eq_left {a b : Nat} (h : b < a) : Nat.max a b = a := by
  unfold Nat.max
  exact Anneal.InitLemmas.ite_false_of (Nat.not_le_of_gt h)

theorem nat_le_max_left (a b : Nat) : a ≤ Nat.max a b := by
  cases Nat.lt_or_ge b a with
  | inl h => rw [nat_max_eq_left h]; exact Nat.le_refl a
  | inr h => rw [nat_max_eq_right h]; exact h

theorem nat_le_max_right (a b : Nat) : b ≤ Nat.max a b := by
  cases Nat.lt_or_ge b a with
  | inl h => rw [nat_max_eq_left h]; exact Nat.le_of_lt h
  | inr h => rw [nat_max_eq_right h]; exact Nat.le_refl b

theorem nat_max_lt {a b n : Nat} (ha : a < n) (hb : b < n) :
    Nat.max a b < n := by
  cases Nat.lt_or_ge b a with
  | inl h => rw [nat_max_eq_left h]; exact ha
  | inr h => rw [nat_max_eq_right h]; exact hb

theorem uint64_toNat_ofNat {n : Nat} (h : n < Nat.pow 2 64) :
    (UInt64.ofNat n).toNat = n :=
  Nat.mod_eq_of_lt h

theorem isize_lt_u64 : isizeMaxBytes < Nat.pow 2 64 := by decide

theorem nat_beq_false_of_lt {a b : Nat} (h : a < b) : Nat.beq a b = false := by
  cases hE : Nat.beq a b with
  | false => rfl
  | true => rw [Nat.eq_of_beq_eq_true hE] at h; exact absurd h (Nat.lt_irrefl b)

theorem nat_beq_false_of_gt {a b : Nat} (h : b < a) : Nat.beq a b = false := by
  cases hE : Nat.beq a b with
  | false => rfl
  | true => rw [Nat.eq_of_beq_eq_true hE] at h; exact absurd h (Nat.lt_irrefl b)

/-! ## Allocation-List Helpers -/

theorem findAllocation_cons_ne {id : AllocId} {x : Allocation}
    {xs : List Allocation} (h : Nat.beq x.allocId id = false) :
    findAllocation id (x :: xs) = findAllocation id xs := by
  change (if Nat.beq x.allocId id = true then some x
    else findAllocation id xs) = findAllocation id xs
  rw [h]; rfl

theorem findAllocation_cons_eq {id : AllocId} {x : Allocation}
    {xs : List Allocation} (h : Nat.beq x.allocId id = true) :
    findAllocation id (x :: xs) = some x := by
  change (if Nat.beq x.allocId id = true then some x
    else findAllocation id xs) = some x
  rw [h]; rfl

theorem replaceAllocation_cons_ne {a' x : Allocation}
    {xs : List Allocation} (h : Nat.beq x.allocId a'.allocId = false) :
    replaceAllocation a' (x :: xs) = x :: replaceAllocation a' xs := by
  change (if Nat.beq x.allocId a'.allocId = true then a' :: xs
    else x :: replaceAllocation a' xs) = x :: replaceAllocation a' xs
  rw [h]; rfl

theorem replaceAllocation_cons_eq {a' x : Allocation}
    {xs : List Allocation} (h : Nat.beq x.allocId a'.allocId = true) :
    replaceAllocation a' (x :: xs) = a' :: xs := by
  change (if Nat.beq x.allocId a'.allocId = true then a' :: xs
    else x :: replaceAllocation a' xs) = a' :: xs
  rw [h]; rfl

theorem findAllocation_append_of_lt {id : AllocId}
    {pref ext : List Allocation}
    (hLt : ∀ a, a ∈ pref → a.allocId < id) :
    findAllocation id (pref ++ ext) = findAllocation id ext := by
  induction pref with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,
      findAllocation_cons_ne (nat_beq_false_of_lt (hLt x (.head xs)))]
    exact ih (fun a ha => hLt a (.tail x ha))

theorem replaceAllocation_append_of_lt {a' : Allocation}
    {pref ext : List Allocation}
    (hLt : ∀ a, a ∈ pref → a.allocId < a'.allocId) :
    replaceAllocation a' (pref ++ ext) =
      pref ++ replaceAllocation a' ext := by
  induction pref with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,
      replaceAllocation_cons_ne (nat_beq_false_of_lt (hLt x (.head xs)))]
    exact congrArg (x :: ·) (ih (fun a ha => hLt a (.tail x ha)))

theorem maxAllocId_ge (a : Allocation) :
    ∀ allocs : List Allocation,
      a ∈ allocs → a.allocId ≤ maxAllocId allocs
  | [], h => by cases h
  | x :: xs, h => by
    cases h with
    | head _ => exact nat_le_max_left _ _
    | tail _ hIn =>
      exact Nat.le_trans (maxAllocId_ge a xs hIn) (nat_le_max_right _ _)

/-- The first allocation id after the caller's allocations. -/
noncomputable abbrev sid (cm : CallerMemory) : AllocId :=
  (entryMemoryWithCaller cm).nextAllocId

theorem caller_lt_sid (cm : CallerMemory) :
    ∀ a, a ∈ cm.allocations → a.allocId < sid cm := by
  intro a ha
  have h1 : a.allocId < maxAllocAndProvId cm.allocations + 1 :=
    Nat.lt_succ_of_le
      (Nat.le_trans (maxAllocId_ge a _ ha) (nat_le_max_left _ _))
  exact Nat.lt_of_lt_of_le h1 (nat_le_max_right _ _)

theorem list_take_of_length (l : List AllocByte) :
    ∀ n : Nat, l.length = n → l.take n = l := by
  induction l with
  | nil => intro n hn; subst hn; rfl
  | cons a as ih =>
    intro n hn
    cases n with
    | zero => cases hn
    | succ k =>
      injection hn with hk
      exact congrArg (a :: ·) (ih k hk)

/-! ## Boolean `if` Helpers -/

theorem iteF {α : Type} (c : Bool) {a b : α} (h : c = false) :
    (if c = true then a else b) = b := by
  rw [h]; rfl

theorem iteT {α : Type} (c : Bool) {a b : α} (h : c = true) :
    (if c = true then a else b) = a := by
  rw [h]; rfl

/-! ## The `Vec<u8>` Handle Bytes -/

/-- The bytes of a `Vec<u8>` handle with buffer `aid`, capacity `cap`, and
length `len`. -/
@[expose] noncomputable def vecBytes (aid : AllocId) (cap len : UInt64) :
    List AllocByte :=
  (encodeUInt .little 8 cap.toNat).map (fun b => .init b none) ++
    List.replicate 8 (.init 0 (some aid)) ++
    (encodeUInt .little 8 len.toNat).map (fun b => .init b none)

theorem vecBytes_length (aid : AllocId) (cap len : UInt64) :
    (vecBytes aid cap len).length = 24 := rfl

theorem encodeUInt_zero8 :
    encodeUInt .little 8 (UInt64.toNat 0) = [0, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem encodeValV2_vec_u8 (aid : AllocId) (cap len : UInt64)
    (hcap : Nat.blt cap.toNat isizeMaxBytes = true) :
    encodeValV2 profileV2TargetEndian vecTy
        (.vec ⟨some aid, 0, .isize⟩ cap len) = .ok (vecBytes aid cap len) := by
  rw [show encodeValV2 profileV2TargetEndian vecTy
      (.vec ⟨some aid, 0, .isize⟩ cap len) =
      if !Nat.blt cap.toNat isizeMaxBytes then .error .unsupported
      else .ok (encodeVecHandleV2 .little ⟨some aid, 0, .isize⟩ cap len)
    from rfl]
  rw [iteF (!Nat.blt cap.toNat isizeMaxBytes) (by rw [hcap]; rfl)]
  unfold encodeVecHandleV2 vecBytes
  dsimp only
  rw [encodeUInt_zero8]
  rfl

theorem provMatch_rep (aid : AllocId) : ∀ k : Nat,
    provMatch (some aid) (List.replicate k (.init 0 (some aid))) =
      some (some aid)
  | 0 => rfl
  | k + 1 => by
    change provMatch (if Nat.beq aid aid then some aid else none)
      (List.replicate k (.init 0 (some aid))) = some (some aid)
    rw [Nat.beq_refl]
    exact provMatch_rep aid k

theorem natOfLe_leBytes :
    ∀ (n v : Nat), v < Nat.pow 256 n → natOfLeBytes (leBytesOfNat n v) = v
  | 0, v, h => by
    have hv : v = 0 := Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le v)
    rw [hv]; rfl
  | n + 1, v, h => by
    have hDiv : Nat.div v 256 < Nat.pow 256 n :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    change Nat.mod (Nat.mod v 256) (Nat.pow 2 8) +
      256 * natOfLeBytes (leBytesOfNat n (Nat.div v 256)) = v
    rw [natOfLe_leBytes n (Nat.div v 256) hDiv]
    have hm : Nat.mod (Nat.mod v 256) (Nat.pow 2 8) = Nat.mod v 256 :=
      Nat.mod_eq_of_lt (Nat.mod_lt v (by decide))
    rw [hm]
    exact Nat.mod_add_div v 256

theorem decode_le8 (c : UInt64) :
    UInt64.ofNat (decodeUInt profileV2TargetEndian
      (encodeUInt .little 8 c.toNat)) = c := by
  change UInt64.ofNat (natOfLeBytes (leBytesOfNat 8 c.toNat)) = c
  rw [natOfLe_leBytes 8 c.toNat c.toBitVec.isLt, uint64_ofNat_toNat]

theorem decode_vecBytes (aid : AllocId) (cap len : UInt64)
    (hcap : Nat.blt cap.toNat isizeMaxBytes = true) :
    decodeValV2 profileV2TargetEndian vecTy (vecBytes aid cap len) =
      .ok (some (.vec ⟨some aid, 0, .isize⟩ cap len)) := by
  have hW : vecWordV2 (vecBytes aid cap len) vecPtrOffsetV2 =
      List.replicate 8 (.init 0 (some aid)) := rfl
  have hP : readPtrProv? (List.replicate 8 (.init 0 (some aid))) =
      some (some aid) := provMatch_rep aid 7
  have hDC : decodeUInt profileV2TargetEndian (encodeUInt .little 8 cap.toNat) =
      cap.toNat :=
    natOfLe_leBytes 8 cap.toNat cap.toBitVec.isLt
  rw [show decodeValV2 profileV2TargetEndian vecTy (vecBytes aid cap len) =
      .ok (decodeVecHandleV2 .little (vecBytes aid cap len)) from rfl]
  unfold decodeVecHandleV2
  dsimp only
  rw [hW, hP]
  change Except.ok (if (!Nat.blt (decodeUInt profileV2TargetEndian
      (encodeUInt .little 8 cap.toNat)) isizeMaxBytes) = true then none
    else some (Val.vec ⟨some aid, 0, .isize⟩
      (UInt64.ofNat (decodeUInt profileV2TargetEndian
        (encodeUInt .little 8 cap.toNat)))
      (UInt64.ofNat (decodeUInt profileV2TargetEndian
        (encodeUInt .little 8 len.toNat))))) = _
  rw [hDC, iteF (!Nat.blt cap.toNat isizeMaxBytes) (by rw [hcap]; rfl)]
  rw [uint64_ofNat_toNat, decode_le8 len]

/-! ## The Memory Shape of `fill` -/

/-- `k` initialized bytes `7`. -/
abbrev sev (k : Nat) : List AllocByte := List.replicate k (.init 7 none)

/-- The stack allocation of `v`, holding `bs`. -/
noncomputable abbrev stackA (cm : CallerMemory) (bs : List AllocByte)
    (lv : Bool) : Allocation :=
  { allocId := sid cm, alignLog2 := 3, mutability := .mut, bytes := bs,
    live := lv }

/-- The live buffer `bid` of capacity `cap`, holding `i` bytes `7`. -/
abbrev bufA (bid cap i : Nat) : Allocation :=
  { allocId := bid, alignLog2 := 0, mutability := .mut,
    bytes := sev i ++ List.replicate (cap - i) .uninit, live := true }

/-- The memory of `fill` once `v` is in memory: the caller's allocations,
the stack allocation of `v` holding `bs`, the retired buffers `R`, and the
live buffer. -/
noncomputable abbrev heapMem (cm : CallerMemory) (bs : List AllocByte)
    (lv : Bool) (R : List Allocation) (bid cap i nxt : Nat) : MemoryState :=
  { nextAllocId := nxt,
    allocations :=
      cm.allocations ++ stackA cm bs lv :: (R ++ [bufA bid cap i]) }

/-- The handle bytes of `v` with buffer `bid`, capacity `cap`, length `i`. -/
noncomputable abbrev hb (bid cap i : Nat) : List AllocByte :=
  vecBytes bid (UInt64.ofNat cap) (UInt64.ofNat i)

/-- The pointer `&mut v`. -/
noncomputable abbrev vPtr (cm : CallerMemory) : PtrVal :=
  ⟨some (sid cm), UInt64.ofNat 0, .isize⟩

theorem bufBytes_length {cap i : Nat} (h : i ≤ cap) :
    (sev i ++ List.replicate (cap - i) AllocByte.uninit).length = cap := by
  rw [List.length_append, list_length_replicate, list_length_replicate,
    Nat.add_sub_of_le h]

theorem bufBytes_write {cap i : Nat} (h : i < cap) :
    (sev i ++ List.replicate (cap - i) AllocByte.uninit).take i ++
        [AllocByte.init 7 none] ++
        (sev i ++ List.replicate (cap - i) AllocByte.uninit).drop
          (i + [AllocByte.init 7 none].length) =
      sev (i + 1) ++ List.replicate (cap - (i + 1)) AllocByte.uninit := by
  have hL : (sev i).length = i := list_length_replicate _ i
  rw [list_take_append_eq _ _ i hL, nat_sub_succ_succ h]
  change sev i ++ [AllocByte.init 7 none] ++
      (sev i ++ ([AllocByte.uninit] ++
        List.replicate (cap - (i + 1)) AllocByte.uninit)).drop (i + 1) = _
  rw [← List.append_assoc (sev i),
    list_drop_append_eq _ _ (i + 1)
      (by rw [List.length_append, hL]; rfl)]
  exact congrArg (· ++ List.replicate (cap - (i + 1)) AllocByte.uninit)
    (list_replicate_succ' _ i).symm

theorem bufBytes_take {cap i : Nat} :
    ((sev i ++ List.replicate (cap - i) AllocByte.uninit).drop 0).take i =
      sev i :=
  list_take_append_eq _ _ i (list_length_replicate _ i)

theorem findS {cm : CallerMemory} {bs : List AllocByte} {lv : Bool}
    {L : List Allocation} :
    findAllocation (sid cm) (cm.allocations ++ stackA cm bs lv :: L) =
      some (stackA cm bs lv) := by
  rw [findAllocation_append_of_lt (caller_lt_sid cm)]
  exact findAllocation_cons_eq (Nat.beq_refl _)

theorem replS {cm : CallerMemory} {bs bs' : List AllocByte} {lv lv' : Bool}
    {L : List Allocation} :
    replaceAllocation (stackA cm bs' lv')
        (cm.allocations ++ stackA cm bs lv :: L) =
      cm.allocations ++ stackA cm bs' lv' :: L := by
  rw [replaceAllocation_append_of_lt (caller_lt_sid cm)]
  exact congrArg (cm.allocations ++ ·) (replaceAllocation_cons_eq
    (Nat.beq_refl _))

/-- Allocation-id facts of the memory shape. -/
@[expose] def IdsOk (cm : CallerMemory) (R : List Allocation)
    (bid nxt : Nat) : Prop :=
  (∀ a, a ∈ R → a.allocId < bid) ∧ sid cm < bid ∧ bid < nxt

theorem findB {cm : CallerMemory} {S B : Allocation} {R : List Allocation}
    {bid : Nat} (hS : S.allocId = sid cm) (hB : B.allocId = bid)
    (hR : ∀ a, a ∈ R → a.allocId < bid) (hSB : sid cm < bid) :
    findAllocation bid (cm.allocations ++ S :: (R ++ [B])) = some B := by
  rw [findAllocation_append_of_lt
      (fun a ha => Nat.lt_trans (caller_lt_sid cm a ha) hSB),
    findAllocation_cons_ne (by rw [hS]; exact nat_beq_false_of_lt hSB),
    findAllocation_append_of_lt hR]
  exact findAllocation_cons_eq (by rw [hB]; exact Nat.beq_refl _)

theorem replB {cm : CallerMemory} {S B B' : Allocation}
    {R : List Allocation} {bid : Nat} (hS : S.allocId = sid cm)
    (hB : B.allocId = bid) (hB' : B'.allocId = bid)
    (hR : ∀ a, a ∈ R → a.allocId < bid) (hSB : sid cm < bid) :
    replaceAllocation B' (cm.allocations ++ S :: (R ++ [B])) =
      cm.allocations ++ S :: (R ++ [B']) := by
  rw [replaceAllocation_append_of_lt
      (fun a ha => by rw [hB']; exact Nat.lt_trans (caller_lt_sid cm a ha) hSB),
    replaceAllocation_cons_ne
      (by rw [hS, hB']; exact nat_beq_false_of_lt hSB),
    replaceAllocation_append_of_lt (fun a ha => by rw [hB']; exact hR a ha),
    replaceAllocation_cons_eq (by rw [hB, hB']; exact Nat.beq_refl _)]

/-- Writing the byte `7` at index `i < cap` of the live buffer. -/
theorem write_seven {cm : CallerMemory} {bs : List AllocByte} {lv : Bool}
    {R : List Allocation} {bid cap i nxt : Nat}
    (hR : ∀ a, a ∈ R → a.allocId < bid) (hSB : sid cm < bid)
    (hi : i < cap) :
    writeBytes (heapMem cm bs lv R bid cap i nxt) ⟨bid, i⟩ 0
        [.init 7 none] =
      .ok (heapMem cm bs lv R bid cap (i + 1) nxt) := by
  have hLen := bufBytes_length (Nat.le_of_lt hi)
  unfold writeBytes
  dsimp only [heapMem]
  rw [findB (S := stackA cm bs lv) (B := bufA bid cap i) rfl rfl hR hSB]
  dsimp only
  rw [iteF (Nat.beq [AllocByte.init 7 none].length 0) rfl,
    iteF (!(bufA bid cap i).live ||
      !isInBounds (bufA bid cap i) i [AllocByte.init 7 none].length ||
      !isAligned (bufA bid cap i) i 0)
      (by
        unfold isInBounds
        rw [isAligned_zero]
        change (!true || !Nat.ble (i + 1)
          (sev i ++ List.replicate (cap - i) AllocByte.uninit).length ||
          !true) = false
        rw [hLen, Nat.ble_eq_true_of_le hi]
        rfl)]
  rw [bufBytes_write hi]
  exact congrArg (fun l => Except.ok (MemoryState.mk nxt l))
    (replB (S := stackA cm bs lv) (B := bufA bid cap i) rfl rfl rfl hR hSB)

/-! ## Reading and Validating `v` -/

theorem toNat_cap {cap : Nat} (h : cap < isizeMaxBytes) :
    (UInt64.ofNat cap).toNat = cap :=
  uint64_toNat_ofNat (Nat.lt_trans h isize_lt_u64)

theorem layout_byte : layoutOfTyV2 byteTy = some ⟨1, 0⟩ := rfl

theorem layout_vec : layoutOfTyV2 vecTy = some ⟨24, 3⟩ := rfl

theorem heapBuf_ok {m : MemoryState} {bid cap i : Nat}
    (hFind : findAllocation bid m.allocations = some (bufA bid cap i))
    (hi : i ≤ cap) (hc1 : 1 ≤ cap) (hcap : cap < isizeMaxBytes) :
    heapBufValidInMem m true byteTy ⟨some bid, 0, .isize⟩
      (UInt64.ofNat cap) (UInt64.ofNat i) = .ok () := by
  have hC := toNat_cap hcap
  have hI : (UInt64.ofNat i).toNat = i := toNat_cap (Nat.lt_of_le_of_lt hi hcap)
  have hLen := bufBytes_length hi
  unfold heapBufValidInMem
  rw [iteF (!IntWidth.beq .isize .isize) rfl, layout_byte]
  dsimp only
  rw [hC, hI, iteF (!Nat.beq 1 0 && !Nat.ble i cap)
      (by rw [Nat.ble_eq_true_of_le hi]; rfl),
    iteF (!Nat.blt (cap * 1) isizeMaxBytes)
      (by rw [Nat.mul_one, blt_true_of_lt hcap]; rfl),
    iteF (Nat.beq 1 0) rfl, iteF (Nat.beq cap 0) (nat_beq_false_of_gt hc1)]
  rw [hFind]
  dsimp only
  rw [iteF (!(bufA bid cap i).live ||
      !isInBounds (bufA bid cap i) (UInt64.toNat 0) (cap * 1) ||
      !isAligned (bufA bid cap i) (UInt64.toNat 0) 0)
      (by
        unfold isInBounds
        rw [isAligned_zero]
        change (!true || !Nat.ble (0 + cap * 1)
          (sev i ++ List.replicate (cap - i) AllocByte.uninit).length ||
          !true) = false
        rw [hLen, Nat.zero_add, Nat.mul_one,
          Nat.ble_eq_true_of_le (Nat.le_refl cap)]
        rfl),
    iteF (true && !Mutability.beq (bufA bid cap i).mutability .mut) rfl,
    iteT (isIntMirTy byteTy) rfl,
    iteF (!isSliceAllInit
      (((bufA bid cap i).bytes.drop (UInt64.toNat 0)).take (i * 1)))
      (by
        change (!isSliceAllInit (((sev i ++
          List.replicate (cap - i) AllocByte.uninit).drop 0).take (i * 1))) =
          false
        rw [Nat.mul_one, bufBytes_take, isSliceAllInit_sev]
        rfl)]

/-- The live buffer is a valid owned `u8` buffer. -/
theorem owned_buf_ok {m : MemoryState} {bid cap i : Nat}
    (hFind : findAllocation bid m.allocations = some (bufA bid cap i))
    (hi : i ≤ cap) (hc1 : 1 ≤ cap) (hcap : cap < isizeMaxBytes) :
    ownedHeapBufValidInMem m true byteTy ⟨some bid, 0, .isize⟩
      (UInt64.ofNat cap) (UInt64.ofNat i) = .ok () := by
  have hC := toNat_cap hcap
  have hLen := bufBytes_length hi
  unfold ownedHeapBufValidInMem
  rw [heapBuf_ok hFind hi hc1 hcap]
  dsimp only
  rw [layout_byte]
  dsimp only
  rw [hC, iteF (Nat.beq 1 0 || Nat.beq cap 0)
    (by rw [nat_beq_false_of_gt hc1]; rfl), hFind]
  dsimp only
  rw [iteF (!Nat.beq (UInt64.toNat 0) 0 ||
      !Nat.beq (bufA bid cap i).bytes.length (cap * 1) ||
      !Nat.beq (bufA bid cap i).alignLog2 0)
      (by
        change (!true || !Nat.beq
          (sev i ++ List.replicate (cap - i) AllocByte.uninit).length
            (cap * 1) || !true) = false
        rw [hLen, Nat.mul_one, Nat.beq_refl]
        rfl)]

theorem decodeVec_cap_blt {bs : List AllocByte} {elem : MirTy}
    {bp : PtrVal} {c l : UInt64}
    (h : decodeValV2 profileV2TargetEndian (.vec elem) bs =
      .ok (some (.vec bp c l))) :
    Nat.blt c.toNat isizeMaxBytes = true := by
  rw [show decodeValV2 profileV2TargetEndian (.vec elem) bs =
      if !Nat.beq bs.length 24 then .error .unsupported
      else .ok (decodeVecHandleV2 .little bs) from rfl] at h
  cases hl : Nat.beq bs.length 24 with
  | false => rw [hl] at h; cases h
  | true =>
    rw [hl] at h
    injection h with h
    unfold decodeVecHandleV2 at h
    dsimp only at h
    cases h1 : initBytes? (vecWordV2 bs vecPtrOffsetV2) with
    | none => rw [h1] at h; cases h
    | some pRaw =>
      rw [h1] at h
      cases h2 : readPtrProv? (vecWordV2 bs vecPtrOffsetV2) with
      | none => rw [h2] at h; cases h
      | some prov =>
        rw [h2] at h
        cases h3 : initBytes? (vecWordV2 bs vecCapOffsetV2) with
        | none => rw [h3] at h; cases h
        | some cRaw =>
          rw [h3] at h
          cases h4 : initBytes? (vecWordV2 bs vecLenOffsetV2) with
          | none => rw [h4] at h; cases h
          | some lRaw =>
            rw [h4] at h
            dsimp only at h
            cases hCap : Nat.blt (decodeUInt .little cRaw) isizeMaxBytes with
            | false => rw [hCap] at h; cases h
            | true =>
              rw [hCap] at h
              injection h with h
              injection h with _ hc
              rw [← hc, toNat_cap (Nat.le_of_ble_eq_true hCap)]
              exact hCap

theorem ownedValidInMem_vec_byte {m : MemoryState} {p : PtrVal}
    {cap len : UInt64} (hcap : Nat.blt cap.toNat isizeMaxBytes = true) :
    ownedValidInMem m true vecTy (.vec p cap len) =
      ownedHeapBufValidInMem m true byteTy p cap len := by
  unfold ownedValidInMem recOwnedValidV2
  change (match (if (!Nat.blt cap.toNat isizeMaxBytes) = true then
      Except.error FaultKind.undefined
    else recEnterBufV2 m true
      (recOwnedValidAtV2 m true (m.allocations.length + 1))
      [] byteTy p cap len) with
    | Except.ok _ => Except.ok ()
    | Except.error k => Except.error k) = _
  rw [iteF (!Nat.blt cap.toNat isizeMaxBytes) (by rw [hcap]; rfl)]
  change (match (match (match !(cap.toNat * 1).beq 0, p.allocId with
      | true, some aid => some [aid]
      | _, _ => some []) with
    | none => Except.error FaultKind.undefined
    | some vis' =>
      match ownedHeapBufValidInMem m true byteTy p cap len with
      | Except.error k => Except.error k
      | Except.ok () => Except.ok vis') with
    | Except.ok _ => Except.ok ()
    | Except.error k => Except.error k) = _
  cases !(cap.toNat * 1).beq 0 with
  | false =>
    cases ownedHeapBufValidInMem m true byteTy p cap len with
    | error k => rfl
    | ok u => cases u; rfl
  | true =>
    cases p.allocId with
    | none =>
      cases ownedHeapBufValidInMem m true byteTy p cap len with
      | error k => rfl
      | ok u => cases u; rfl
    | some aid =>
      cases ownedHeapBufValidInMem m true byteTy p cap len with
      | error k => rfl
      | ok u => cases u; rfl

/-- Overwriting the 24 bytes of the stack allocation of `v`. -/
theorem write_S {cm : CallerMemory} {bs E : List AllocByte}
    {L : List Allocation} {nxt : Nat}
    (hbs : bs.length = 24) (hEl : E.length = 24) :
    writeBytes ⟨nxt, cm.allocations ++ stackA cm bs true :: L⟩
        ⟨sid cm, 0⟩ 3 E =
      .ok ⟨nxt, cm.allocations ++ stackA cm E true :: L⟩ := by
  unfold writeBytes
  rw [findS]
  dsimp only
  rw [hEl, iteF (Nat.beq 24 0) rfl,
    iteF (!(stackA cm bs true).live ||
      !isInBounds (stackA cm bs true) 0 24 ||
      !isAligned (stackA cm bs true) 0 3)
      (by
        unfold isInBounds
        change (!true || !Nat.ble (0 + 24) bs.length || !true) = false
        rw [hbs]
        rfl)]
  rw [list_take_zero, Nat.zero_add, list_drop_of_length bs 24 hbs,
    list_append_nil']
  exact congrArg (fun l => Except.ok (MemoryState.mk nxt l)) replS

/-- Storing a `Vec<u8>` value into the stack allocation of `v`. -/
theorem store_S {cm : CallerMemory} {bs E : List AllocByte}
    {L : List Allocation} {nxt : Nat} {val : Val}
    (hbs : bs.length = 24)
    (hE : encodeValV2 profileV2TargetEndian vecTy val = .ok E)
    (hEl : E.length = 24) :
    storeIndirectV2 ⟨nxt, cm.allocations ++ stackA cm bs true :: L⟩ vecTy
        ⟨sid cm, 0⟩ val =
      .ok ⟨nxt, cm.allocations ++ stackA cm E true :: L⟩ := by
  unfold storeIndirectV2
  rw [layout_vec]
  dsimp only
  rw [hE]
  exact write_S hbs hEl

/-- Writing a `Vec<u8>` handle through `&mut v`. -/
theorem write_handle {cm : CallerMemory} {bs : List AllocByte}
    {R : List Allocation} {bid cap i nxt X : Nat} {c l : UInt64}
    (hbs : bs.length = 24) (hc : Nat.blt c.toNat isizeMaxBytes = true) :
    writeVecToRef (heapMem cm bs true R bid cap i nxt) (vPtr cm)
        ⟨byteTy, ⟨some X, 0, .isize⟩, c, l⟩ =
      .ok (heapMem cm (vecBytes X c l) true R bid cap i nxt) :=
  store_S hbs (encodeValV2_vec_u8 X c l hc) (vecBytes_length X c l)

theorem load_S {m : MemoryState} {cm : CallerMemory} {bs : List AllocByte}
    {val : Val}
    (hFind : findAllocation (sid cm) m.allocations = some (stackA cm bs true))
    (hbs : bs.length = 24)
    (hDec : decodeValV2 profileV2TargetEndian vecTy bs = .ok (some val)) :
    loadIndirectV2 m vecTy ⟨sid cm, 0⟩ = .ok (some val) := by
  unfold loadIndirectV2
  rw [layout_vec]
  dsimp only
  rw [readBytes_ok_of_alloc hFind rfl
    (by unfold isInBounds; change Nat.ble (0 + 24) bs.length = true
        rw [hbs]; rfl) rfl]
  dsimp only
  rw [show List.drop 0 bs = bs from rfl, list_take_of_length bs 24 hbs]
  exact hDec

theorem refValid_v {m : MemoryState} {cm : CallerMemory}
    {bs : List AllocByte} {bp : PtrVal} {c l : UInt64}
    (hFind : findAllocation (sid cm) m.allocations = some (stackA cm bs true))
    (hbs : bs.length = 24)
    (hDec : decodeValV2 profileV2TargetEndian vecTy bs =
      .ok (some (.vec bp c l)))
    (hBuf : ownedHeapBufValidInMem m true byteTy bp c l = .ok ()) :
    refValidInMem m .mut vecTy (.ptr (vPtr cm)) = .ok () := by
  unfold refValidInMem
  rw [layout_vec]
  dsimp only
  rw [iteF (!isSupportedV2PointeeTy vecTy && !isOwnedDataTyV2 vecTy)
    (by decide)]
  rw [show (UInt64.ofNat 0).toNat = 0 from rfl, hFind]
  dsimp only
  rw [iteF (!(stackA cm bs true).live ||
      !isInBounds (stackA cm bs true) 0 24 ||
      !isAligned (stackA cm bs true) 0 3)
      (by
        unfold isInBounds
        change (!true || !Nat.ble (0 + 24) bs.length || !true) = false
        rw [hbs]
        rfl),
    iteF (Mutability.beq .mut .mut && Nat.blt 0 24 &&
      !Mutability.beq (stackA cm bs true).mutability .mut) rfl]
  rw [show (bs.drop 0).take 24 = bs from list_take_of_length bs 24 hbs, hDec]
  dsimp only
  change ownedValidInMem m true vecTy (.vec bp c l) = _
  rw [ownedValidInMem_vec_byte (decodeVec_cap_blt hDec)]
  exact hBuf

theorem readVec_v {m : MemoryState} {cm : CallerMemory}
    {bs : List AllocByte} {bp : PtrVal} {c l : UInt64}
    (hFind : findAllocation (sid cm) m.allocations = some (stackA cm bs true))
    (hbs : bs.length = 24)
    (hDec : decodeValV2 profileV2TargetEndian vecTy bs =
      .ok (some (.vec bp c l)))
    (hBuf : ownedHeapBufValidInMem m true byteTy bp c l = .ok ()) :
    readVecFromRef m true byteTy (vPtr cm) = .ok ⟨byteTy, bp, c, l⟩ := by
  unfold readVecFromRef
  rw [iteF (!isOwnedDataTyV2 byteTy) rfl]
  dsimp only
  have hRef : refValidInMem m (if true = true then .mut else .shared)
      byteTy.vec (.ptr (vPtr cm)) = .ok () := refValid_v hFind hbs hDec hBuf
  rw [hRef]
  dsimp only
  rw [show (UInt64.ofNat 0).toNat = 0 from rfl, load_S hFind hbs hDec]
  dsimp only [vecValidInMem]
  rw [iteF (!isOwnedDataTyV2 byteTy) rfl,
    iteF (!Nat.blt c.toNat isizeMaxBytes)
      (by rw [decodeVec_cap_blt hDec]; rfl),
    hBuf]

/-! ## `Vec::new()` and the First Borrow -/

/-- `Vec::<u8>::new()`. -/
noncomputable abbrev vecNil : Val := .vec ⟨none, 1, .isize⟩ 0 0

/-- The handle bytes of `Vec::<u8>::new()`. -/
@[expose] noncomputable def nilBytes : List AllocByte :=
  encodeVecHandleV2 .little ⟨none, 1, .isize⟩ 0 0

theorem encode_nil :
    encodeValV2 profileV2TargetEndian vecTy vecNil = .ok nilBytes := rfl

theorem decode_nil :
    decodeValV2 profileV2TargetEndian vecTy nilBytes = .ok (some vecNil) :=
  rfl

theorem owned_nil {m : MemoryState} :
    ownedHeapBufValidInMem m true byteTy ⟨none, 1, .isize⟩ 0 0 = .ok () :=
  rfl

/-! ## `Vec::push` -/

theorem nat_ble_succ_self (n : Nat) : Nat.ble (n + 1) n = false := by
  cases h : Nat.ble (n + 1) n with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true h) (Nat.lt_irrefl n)

theorem nat_ble_self_succ (n : Nat) : Nat.ble n (n + 1) = true :=
  Nat.ble_eq.mpr (Nat.le_succ n)

/-- The byte `7`, as `const 7_u8` evaluates. -/
abbrev sevenV : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 7⟩

theorem seven_enc :
    encodeValV2 profileV2TargetEndian byteTy sevenV = .ok [.init 7 none] :=
  rfl

theorem seven_chk : checkValV2 sevenV byteTy = true := rfl

theorem evalVecPush_inPlace {m m1 m2 : MemoryState} {p : PtrVal}
    {bufAid : AllocId} {cap curLen : UInt64} {val : Val}
    {valBytes : List AllocByte}
    (hRead : readVecFromRef m true byteTy p =
      .ok ⟨byteTy, ⟨some bufAid, 0, .isize⟩, cap, curLen⟩)
    (hEnc : encodeValV2 profileV2TargetEndian byteTy val = .ok valBytes)
    (hVal : checkValV2 val byteTy = true)
    (hCap : Nat.ble (curLen.toNat + 1) cap.toNat = true)
    (hWrBuf : writeBytes m ⟨bufAid, curLen.toNat⟩ 0 valBytes = .ok m1)
    (hWrVec : writeVecToRef m1 p
      ⟨byteTy, ⟨some bufAid, 0, .isize⟩, cap,
        UInt64.ofNat (curLen.toNat + 1)⟩ = .ok m2) :
    execCoreCallOpWithMemOutcome m .vecPush
      [(.ref .mut vecTy, .ptr p), (byteTy, val)] .unit = .ok .unit m2 := by
  have hZ0 : UInt64.toNat 0 = 0 := rfl
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
    evalVecPushOutcome
  dsimp only
  rw [iteF (!MirTy.unit.beq .unit || !MirTy.beq byteTy byteTy) rfl]
  dsimp only
  rw [iteF (!checkValV2 val byteTy) (by rw [hVal]; rfl)]
  rw [hRead, layout_byte, hEnc]
  dsimp only [ensureVecCapacityOutcome]
  rw [iteF (!Nat.ble curLen.toNat (curLen.toNat + 1))
    (by rw [nat_ble_self_succ]; rfl)]
  rw [iteF (Nat.beq 1 0) rfl]
  rw [iteT (Nat.ble (curLen.toNat + 1) cap.toNat) hCap]
  dsimp only
  rw [iteF (Nat.beq 1 0) rfl]
  rw [hZ0, Nat.zero_add, Nat.mul_one, hWrBuf]
  dsimp only
  rw [hWrVec]
  rfl

theorem evalVecPush_growEmpty {m m3 m4 : MemoryState} {p : PtrVal}
    {ptr0 : PtrVal} {val : Val} {valBytes : List AllocByte}
    (hRead : readVecFromRef m true byteTy p = .ok ⟨byteTy, ptr0, 0, 0⟩)
    (hEnc : encodeValV2 profileV2TargetEndian byteTy val = .ok valBytes)
    (hVal : checkValV2 val byteTy = true)
    (hWrBuf : writeBytes
      ⟨m.nextAllocId + 1, m.allocations ++
        [⟨m.nextAllocId, 0, .mut, List.replicate 8 .uninit, true⟩]⟩
      ⟨m.nextAllocId, 0⟩ 0 valBytes = .ok m3)
    (hWrVec : writeVecToRef m3 p
      ⟨byteTy, ⟨some m.nextAllocId, 0, .isize⟩, 8, 1⟩ = .ok m4) :
    execCoreCallOpWithMemOutcome m .vecPush
      [(.ref .mut vecTy, .ptr p), (byteTy, val)] .unit = .ok .unit m4 := by
  have hGrow : vecGrowCap 1 0 1 = some 8 := rfl
  have hL0 : (UInt64.toNat 0) = 0 := rfl
  have hL1 : UInt64.ofNat (0 + 1) = (1 : UInt64) := rfl
  have hC8 : UInt64.ofNat 8 = (8 : UInt64) := rfl
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
    evalVecPushOutcome
  dsimp only
  rw [iteF (!MirTy.unit.beq .unit || !MirTy.beq byteTy byteTy) rfl]
  dsimp only
  rw [iteF (!checkValV2 val byteTy) (by rw [hVal]; rfl)]
  rw [hRead, layout_byte, hEnc]
  dsimp only [ensureVecCapacityOutcome, allocHeapBuffer,
    MemoryState.reserveAllocId]
  rw [hL0]
  rw [iteF (!Nat.ble 0 (0 + 1)) rfl]
  rw [iteF (Nat.beq 1 0) rfl]
  rw [iteF (Nat.ble (0 + 1) 0) rfl]
  rw [hGrow]
  dsimp only
  rw [iteT (Nat.beq (0 * 1) 0) rfl]
  rw [iteT (Nat.beq 0 0) rfl]
  dsimp only
  rw [iteT (Nat.beq (0 * 1) 0) rfl]
  dsimp only
  rw [iteF (Nat.beq 1 0) rfl]
  rw [hL0, Nat.zero_mul, Nat.zero_add, hWrBuf]
  dsimp only
  rw [hC8, hL1, hWrVec]
  rfl

theorem evalVecPush_growCopy {m m1 m3 m4 m5 : MemoryState}
    {p : PtrVal} {bufAid : AllocId} {cap : UInt64} {newCap : Nat}
    {val : Val} {valBytes oldBytes : List AllocByte}
    (hRead : readVecFromRef m true byteTy p =
      .ok ⟨byteTy, ⟨some bufAid, 0, .isize⟩, cap, cap⟩)
    (hEnc : encodeValV2 profileV2TargetEndian byteTy val = .ok valBytes)
    (hVal : checkValV2 val byteTy = true)
    (hCapNz : Nat.beq cap.toNat 0 = false)
    (hGrow : vecGrowCap 1 cap.toNat (cap.toNat + 1) = some newCap)
    (hReadOld : readBytes m ⟨bufAid, 0⟩ cap.toNat 0 = .ok oldBytes)
    (hRetire : deallocateStack m ⟨bufAid, 0⟩ = .ok m1)
    (hWrOld : writeBytes
      ⟨m1.nextAllocId + 1, m1.allocations ++
        [⟨m1.nextAllocId, 0, .mut, List.replicate (newCap * 1) .uninit,
          true⟩]⟩
      ⟨m1.nextAllocId, 0⟩ 0 oldBytes = .ok m3)
    (hWrBuf : writeBytes m3 ⟨m1.nextAllocId, cap.toNat⟩ 0 valBytes = .ok m4)
    (hWrVec : writeVecToRef m4 p
      ⟨byteTy, ⟨some m1.nextAllocId, 0, .isize⟩,
        UInt64.ofNat newCap, UInt64.ofNat (cap.toNat + 1)⟩ = .ok m5) :
    execCoreCallOpWithMemOutcome m .vecPush
      [(.ref .mut vecTy, .ptr p), (byteTy, val)] .unit = .ok .unit m5 := by
  have hZ0 : UInt64.toNat 0 = 0 := rfl
  have hNz1 : Nat.beq (cap.toNat * 1) 0 = false := by
    rw [Nat.mul_one]; exact hCapNz
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
    evalVecPushOutcome
  dsimp only
  rw [iteF (!MirTy.unit.beq .unit || !MirTy.beq byteTy byteTy) rfl]
  dsimp only
  rw [iteF (!checkValV2 val byteTy) (by rw [hVal]; rfl)]
  rw [hRead, layout_byte, hEnc]
  dsimp only [ensureVecCapacityOutcome]
  rw [iteF (!Nat.ble cap.toNat (cap.toNat + 1))
    (by rw [nat_ble_self_succ]; rfl)]
  rw [iteF (Nat.beq 1 0) rfl]
  rw [iteF (Nat.ble (cap.toNat + 1) cap.toNat) (nat_ble_succ_self _)]
  rw [hGrow]
  dsimp only
  rw [iteF (Nat.beq (cap.toNat * 1) 0) hNz1]
  rw [hZ0, Nat.mul_one, hReadOld]
  dsimp only
  rw [iteF (Nat.beq cap.toNat 0) hCapNz]
  dsimp only [retireHeapBuffer]
  rw [hZ0, hRetire]
  dsimp only [allocHeapBuffer, MemoryState.reserveAllocId]
  rw [iteF (Nat.beq cap.toNat 0) hCapNz]
  rw [hWrOld]
  dsimp only
  rw [iteF (Nat.beq 1 0) rfl]
  rw [hZ0, Nat.zero_add, Nat.mul_one, hWrBuf]
  dsimp only
  rw [hWrVec]
  rfl

/-! ## The Three Pushes of `fill` -/

/-- The arguments of `v.push(7)`. -/
noncomputable abbrev pushArgs (cm : CallerMemory) : List (MirTy × Val) :=
  [(.ref .mut vecTy, .ptr (vPtr cm)), (byteTy, sevenV)]

theorem readVec_head {cm : CallerMemory} {R : List Allocation}
    {bid cap i nxt : Nat} (hIds : IdsOk cm R bid nxt) (hi : i ≤ cap)
    (hc1 : 1 ≤ cap) (hcap : cap < isizeMaxBytes) :
    readVecFromRef (heapMem cm (hb bid cap i) true R bid cap i nxt) true
        byteTy (vPtr cm) =
      .ok ⟨byteTy, ⟨some bid, 0, .isize⟩, UInt64.ofNat cap,
        UInt64.ofNat i⟩ :=
  readVec_v findS (vecBytes_length _ _ _)
    (decode_vecBytes _ _ _ (by rw [toNat_cap hcap]; exact blt_true_of_lt hcap))
    (owned_buf_ok (findB (S := stackA cm (hb bid cap i) true)
      (B := bufA bid cap i) rfl rfl hIds.1 hIds.2.1) hi hc1 hcap)

/-- `v.push(7)` with spare capacity. -/
theorem push_inplace {cm : CallerMemory} {R : List Allocation}
    {bid cap i nxt : Nat} (hIds : IdsOk cm R bid nxt) (hi : i < cap)
    (hcap : cap < isizeMaxBytes) :
    execCoreCallOpWithMemOutcome (heapMem cm (hb bid cap i) true R bid cap i nxt)
        .vecPush (pushArgs cm) .unit =
      .ok .unit (heapMem cm (hb bid cap (i + 1)) true R bid cap (i + 1)
        nxt) := by
  have hC := toNat_cap hcap
  have hI : (UInt64.ofNat i).toNat = i :=
    toNat_cap (Nat.lt_trans hi hcap)
  refine evalVecPush_inPlace
    (readVec_head hIds (Nat.le_of_lt hi)
      (Nat.lt_of_le_of_lt (Nat.zero_le i) hi) hcap)
    seven_enc seven_chk
    (by rw [hI, hC]; exact Nat.ble_eq_true_of_le hi)
    (by rw [hI]; exact write_seven hIds.1 hIds.2.1 hi) ?_
  rw [hI]
  exact write_handle (vecBytes_length _ _ _)
    (by rw [hC]; exact blt_true_of_lt hcap)

/-- The grown capacity of a full buffer of capacity `cap`. -/
abbrev grownCap (cap : Nat) : Nat := Nat.max (cap * 2) (Nat.max (cap + 1) 8)

theorem growCap_ok {c : Nat} (hc : 1 ≤ c) (h : c * 2 < isizeMaxBytes) :
    vecGrowCap 1 c (c + 1) = some (grownCap c) := by
  have hc1 : c + 1 ≤ c * 2 := by
    rw [Nat.mul_two]; exact Nat.add_le_add_left hc c
  have hMin : c + 1 < isizeMaxBytes := Nat.lt_of_le_of_lt hc1 h
  have h8 : 8 < isizeMaxBytes := by decide
  have hMax : grownCap c < isizeMaxBytes :=
    nat_max_lt h (nat_max_lt hMin h8)
  unfold vecGrowCap
  dsimp only
  rw [iteF (!Nat.blt (c + 1) (Nat.pow 2 64))
    (by rw [blt_true_of_lt (Nat.lt_trans hMin isize_lt_u64)]; rfl)]
  rw [iteF (Nat.beq 1 0) rfl]
  rw [iteF (!Nat.blt ((c + 1) * 1) isizeMaxBytes)
    (by rw [Nat.mul_one, blt_true_of_lt hMin]; rfl)]
  rw [iteT (Nat.beq 1 1) rfl]
  rw [iteT
    (Nat.blt (Nat.max (c * 2) (Nat.max (c + 1) 8) * 1) isizeMaxBytes &&
      Nat.blt (Nat.max (c * 2) (Nat.max (c + 1) 8)) (Nat.pow 2 64))
    (by
      rw [Nat.mul_one, blt_true_of_lt hMax,
        blt_true_of_lt (Nat.lt_trans hMax isize_lt_u64)]; rfl)]

theorem grownCap_gt (c : Nat) : c < grownCap c :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self c)
    (Nat.le_trans (nat_le_max_left (c + 1) 8) (nat_le_max_right _ _))

theorem grownCap_lt {c : Nat} (hc : 1 ≤ c) (h : c * 2 < isizeMaxBytes) :
    grownCap c < isizeMaxBytes := by
  have hc1 : c + 1 ≤ c * 2 := by
    rw [Nat.mul_two]; exact Nat.add_le_add_left hc c
  exact nat_max_lt h (nat_max_lt (Nat.lt_of_le_of_lt hc1 h) (by decide))

/-- The retired buffer `bid`, holding `cap` bytes `7`. -/
abbrev retA (bid cap : Nat) : Allocation :=
  { allocId := bid, alignLog2 := 0, mutability := .mut,
    bytes := sev cap ++ List.replicate (cap - cap) .uninit, live := false }

/-- Retiring the full buffer. -/
theorem retire_buf {cm : CallerMemory} {bs : List AllocByte} {lv : Bool}
    {R : List Allocation} {bid cap nxt : Nat}
    (hR : ∀ a, a ∈ R → a.allocId < bid) (hSB : sid cm < bid) :
    deallocateStack (heapMem cm bs lv R bid cap cap nxt) ⟨bid, 0⟩ =
      .ok ⟨nxt, cm.allocations ++ stackA cm bs lv :: (R ++ [retA bid cap])⟩ :=
  by
  unfold deallocateStack
  rw [iteF (!Nat.beq 0 0) rfl]
  dsimp only [heapMem]
  rw [findB (S := stackA cm bs lv) (B := bufA bid cap cap) rfl rfl hR hSB]
  dsimp only
  rw [iteF (!(bufA bid cap cap).live) rfl]
  exact congrArg (fun l => Except.ok (MemoryState.mk nxt l))
    (replB (S := stackA cm bs lv) (B := bufA bid cap cap) rfl rfl rfl hR hSB)

theorem bufBytes_block {c k : Nat} :
    (sev 0 ++ List.replicate (c - 0) AllocByte.uninit).take 0 ++ sev k ++
        (sev 0 ++ List.replicate (c - 0) AllocByte.uninit).drop (0 + k) =
      sev k ++ List.replicate (c - k) AllocByte.uninit := by
  change [] ++ sev k ++ (List.replicate c AllocByte.uninit).drop (0 + k) = _
  rw [Nat.zero_add, list_drop_replicate]
  rfl

/-- Copying the `k` old bytes into the fresh buffer `b` of capacity `c`. -/
theorem write_block {cm : CallerMemory} {bs : List AllocByte} {lv : Bool}
    {R : List Allocation} {b c k nx : Nat}
    (hR : ∀ a, a ∈ R → a.allocId < b) (hSB : sid cm < b) (hk1 : 1 ≤ k)
    (hkc : k ≤ c) :
    writeBytes (heapMem cm bs lv R b c 0 nx) ⟨b, 0⟩ 0 (sev k) =
      .ok (heapMem cm bs lv R b c k nx) := by
  have hL : (sev k).length = k := list_length_replicate _ k
  unfold writeBytes
  dsimp only [heapMem]
  rw [findB (S := stackA cm bs lv) (B := bufA b c 0) rfl rfl hR hSB]
  dsimp only
  rw [hL, iteF (Nat.beq k 0) (nat_beq_false_of_gt hk1),
    iteF (!(bufA b c 0).live || !isInBounds (bufA b c 0) 0 k ||
      !isAligned (bufA b c 0) 0 0)
      (by
        unfold isInBounds
        rw [isAligned_zero]
        change (!true || !Nat.ble (0 + k)
          (List.replicate c AllocByte.uninit).length || !true) = false
        rw [list_length_replicate, Nat.zero_add, Nat.ble_eq_true_of_le hkc]
        rfl)]
  rw [bufBytes_block]
  exact congrArg (fun l => Except.ok (MemoryState.mk nx l))
    (replB (S := stackA cm bs lv) (B := bufA b c 0) rfl rfl rfl hR hSB)

/-! ## Step Shields -/

theorem evalStepV2_coreCall {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l locals1 locals2 : List LocalSlot}
    {cm : CallerMemory} {mem mem2 mem3 : MemoryState} {op : CoreCallOp}
    {args : List Operand} {dst : Place} {target : BasicBlockId}
    {uw : UnwindAction} {dstTy : MirTy} {typedArgs : List (MirTy × Val)}
    {resVal : Val} {ov : Option Val}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .coreCall op args dst (some target) uw)
    (hNoProj : dst.projection.isEmpty = true)
    (hTy : Trusted.MirSemantics.getElem? body.locals dst.localId = some dstTy)
    (hArgs : evalArgOperandsV2 body.locals l mem args =
      .ok (typedArgs, locals1, mem))
    (hDst : Trusted.MirSemantics.getElem? locals1 dst.localId =
      some (.immediate ov))
    (hOp : op = .vecPush)
    (hCall : execCoreCallOpWithMemOutcome mem op typedArgs dstTy =
      .ok resVal mem2)
    (hWp : writePlaceV2 body.locals locals1 mem2 dst dstTy resVal =
      .ok (locals2, mem3)) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm mem) =
      .step (stateV2 (frameV2 defId target 0 locals2) cm mem3) := by
  rw [evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [iteF (!dst.projection.isEmpty) (by rw [hNoProj]; rfl), hTy]
  dsimp only
  rw [hArgs]
  dsimp only
  rw [hDst, hOp]
  dsimp only
  rw [hOp] at hCall
  rw [hCall]
  dsimp only
  rw [hWp]
  rfl

theorem evalRvalueV2_ref_local {bodyLocals : List MirTy}
    {l l1 : List LocalSlot} {m m1 : MemoryState} {lid : LocalId}
    {ty : MirTy} {mplace : MemPlace}
    (hProm : promoteLocalToMemory bodyLocals l m lid =
      .ok (ty, mplace, l1, m1))
    (hRef : refValidInMem m1 .mut ty
      (.ptr ⟨some mplace.allocId, UInt64.ofNat mplace.offset, .isize⟩) =
      .ok ()) :
    evalRvalueV2 bodyLocals l m (.ref .mut ty) (.ref .mut ⟨lid, []⟩) =
      .ok (.ptr ⟨some mplace.allocId, UInt64.ofNat mplace.offset, .isize⟩,
        l1, m1) := by
  unfold evalRvalueV2 evalRefRvalueV2
  dsimp only
  rw [hProm]
  dsimp only
  rw [MirTy.beq_iff.mpr rfl, iteF (!true) rfl, hRef]

theorem promote_imm_ok {bodyLocals : List MirTy}
    {locals locals1 : List LocalSlot} {mem mem2 : MemoryState}
    {src : LocalId} {localTy : MirTy} {val : Val} {lay : LayoutData}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals src = some localTy)
    (hSlot : Trusted.MirSemantics.getElem? locals src =
      some (.immediate (some val)))
    (hLay : layoutOfTyV2 localTy = some lay)
    (hStore : storeIndirectV2
      ⟨mem.nextAllocId + 1, mem.allocations ++
        [⟨mem.nextAllocId, lay.alignLog2, .mut,
          List.replicate lay.size .uninit, true⟩]⟩
      localTy ⟨mem.nextAllocId, 0⟩ val = .ok mem2)
    (hSet : Trusted.MirSemantics.setElem? locals src
      (.indirect ⟨mem.nextAllocId, 0⟩) = some locals1) :
    promoteLocalToMemory bodyLocals locals mem src =
      .ok (localTy, ⟨mem.nextAllocId, 0⟩, locals1, mem2) := by
  unfold promoteLocalToMemory allocateStack MemoryState.reserveAllocId
  rw [hTy, hSlot]
  dsimp only
  rw [hLay]
  dsimp only
  rw [hStore]
  dsimp only
  rw [hSet]

/-! ## States of `fill` -/

/-- A frame of `fill` at block `b`, statement `j`, with locals `l`, in a
single-frame state with caller memory `cm` and memory `m`. -/
abbrev fst (cm : CallerMemory) (m : MemoryState) (b j : Nat)
    (l : List LocalSlot) : State :=
  stateV2 (frameV2 0 b j l) cm m

/-- The fifteen locals of `fill`. -/
abbrev ls15 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 : LocalSlot) :
    List LocalSlot :=
  [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14]

/-- The locals of the loop with bound `n`, vector slot `v`, index `i`, and
slots `6`-`11`. -/
abbrev fLocals (n i : Nat) (v s6 s7 s8 s9 s10 s11 : LocalSlot) :
    List LocalSlot :=
  ls15 un (iv (usz n)) v (iv (usz i)) (iv .unit) (iv .unit) s6 s7 s8 s9 s10
    s11 un .dead un

/-- The locals at the loop head. -/
abbrev fHead (n i : Nat) (v : LocalSlot) : List LocalSlot :=
  fLocals n i v .dead .dead .dead .dead .dead un

/-- The `&mut v` value. -/
noncomputable abbrev vRef (cm : CallerMemory) : LocalSlot :=
  iv (.ptr (vPtr cm))

/-- The slot of `v` once it is in memory. -/
noncomputable abbrev vInd (cm : CallerMemory) : LocalSlot :=
  .indirect ⟨sid cm, 0⟩

/-! ## Steps of `fill` -/

section Steps

variable (cm : CallerMemory) (m : MemoryState)

/-- The entry locals of `fill` on argument `n`. -/
abbrev initLocals (n : Nat) : List LocalSlot :=
  ls15 un (iv (usz n)) .dead .dead .dead (iv .unit) .dead .dead .dead .dead
    .dead un un .dead un

/-- `bb0`-`bb1`: the entry steps reach the loop head with `v` empty. -/
theorem fs_e0 (n : Nat) :
    evalStepV2 fillProg (fst cm m 0 0 (initLocals n)) =
    .step (fst cm m 0 1 (ls15 un (iv (usz n)) un .dead .dead (iv .unit) .dead
      .dead .dead .dead .dead un un .dead un)) := rfl

theorem fs_e1 (n : Nat) :
    evalStepV2 fillProg (fst cm m 0 1 (ls15 un (iv (usz n)) un .dead .dead
      (iv .unit) .dead .dead .dead .dead .dead un un .dead un)) =
    .step (fst cm m 1 0 (ls15 un (iv (usz n)) (iv vecNil) .dead .dead
      (iv .unit) .dead .dead .dead .dead .dead un un .dead un)) := rfl

theorem fs_e2 (n : Nat) :
    evalStepV2 fillProg (fst cm m 1 0 (ls15 un (iv (usz n)) (iv vecNil) .dead
      .dead (iv .unit) .dead .dead .dead .dead .dead un un .dead un)) =
    .step (fst cm m 1 1 (ls15 un (iv (usz n)) (iv vecNil) un .dead
      (iv .unit) .dead .dead .dead .dead .dead un un .dead un)) := rfl

theorem fs_e3 (n : Nat) :
    evalStepV2 fillProg (fst cm m 1 1 (ls15 un (iv (usz n)) (iv vecNil) un
      .dead (iv .unit) .dead .dead .dead .dead .dead un un .dead un)) =
    .step (fst cm m 1 2 (ls15 un (iv (usz n)) (iv vecNil) (iv (usz 0)) .dead
      (iv .unit) .dead .dead .dead .dead .dead un un .dead un)) := rfl

theorem fs_e4 (n : Nat) :
    evalStepV2 fillProg (fst cm m 1 2 (ls15 un (iv (usz n)) (iv vecNil)
      (iv (usz 0)) .dead (iv .unit) .dead .dead .dead .dead .dead un un .dead
      un)) =
    .step (fst cm m 1 3 (fHead n 0 (iv vecNil))) := rfl

theorem fs_e5 (n : Nat) :
    evalStepV2 fillProg (fst cm m 1 3 (fHead n 0 (iv vecNil))) =
    .step (fst cm m 2 0 (fHead n 0 (iv vecNil))) := rfl

variable (v : LocalSlot)

/-- `bb2`: `StorageLive(_6)`, `StorageLive(_7)`. -/
theorem fs_h0 (n i : Nat) :
    evalStepV2 fillProg (fst cm m 2 0 (fHead n i v)) =
    .step (fst cm m 2 1 (fLocals n i v un .dead .dead .dead .dead un)) := rfl

theorem fs_h1 (n i : Nat) :
    evalStepV2 fillProg (fst cm m 2 1 (fLocals n i v un .dead .dead .dead
      .dead un)) =
    .step (fst cm m 2 2 (fLocals n i v un un .dead .dead .dead un)) := rfl

/-- `bb2`: `_7 = copy _3`. -/
theorem fs_h2 {n i : Nat} (hi : i < Nat.pow 2 64) :
    evalStepV2 fillProg (fst cm m 2 2 (fLocals n i v un un .dead .dead .dead
      un)) =
    .step (fst cm m 2 3 (fLocals n i v un (iv (usz i)) .dead .dead .dead
      un)) :=
  evalStepV2_assign_local fillBody_get rfl rfl rfl rfl
    (writePlaceDestV2_immediate_ok (checkValV2_usz hi) rfl rfl)

/-- `bb2`: `StorageLive(_8)`. -/
theorem fs_h3 (n i : Nat) :
    evalStepV2 fillProg (fst cm m 2 3 (fLocals n i v un (iv (usz i)) .dead
      .dead .dead un)) =
    .step (fst cm m 2 4 (fLocals n i v un (iv (usz i)) un .dead .dead
      un)) := rfl

/-- `bb2`: `_8 = copy _1`. -/
theorem fs_h4 {n i : Nat} (hn : n < Nat.pow 2 64) :
    evalStepV2 fillProg (fst cm m 2 4 (fLocals n i v un (iv (usz i)) un
      .dead .dead un)) =
    .step (fst cm m 2 5 (fLocals n i v un (iv (usz i)) (iv (usz n)) .dead
      .dead un)) :=
  evalStepV2_assign_local fillBody_get rfl rfl rfl rfl
    (writePlaceDestV2_immediate_ok (checkValV2_usz hn) rfl rfl)

/-- `bb2`: `_6 = Lt(move _7, move _8)`. -/
theorem fs_h5 {n i : Nat} {b : Bool}
    (hOp : evalBinOp .lt (usz i) (usz n) = .ok (.bool b)) :
    evalStepV2 fillProg (fst cm m 2 5 (fLocals n i v un (iv (usz i))
      (iv (usz n)) .dead .dead un)) =
    .step (fst cm m 2 6 (fLocals n i v (iv (.bool b)) un un .dead .dead
      un)) := by
  refine evalStepV2_assign_local (l1 := fLocals n i v un un un .dead .dead un)
    fillBody_get rfl rfl rfl ?_
    (writePlaceDestV2_immediate_ok (val := .bool b) rfl rfl rfl)
  unfold evalRvalueV2
  dsimp only
  rw [show evalPrimitiveOperandV2 fillBody.locals
      (fLocals n i v un (iv (usz i)) (iv (usz n)) .dead .dead un) m
      (.move ⟨7, []⟩) =
      .ok (usz i, fLocals n i v un un (iv (usz n)) .dead .dead un, m)
      from rfl]
  dsimp only
  rw [show evalPrimitiveOperandV2 fillBody.locals
      (fLocals n i v un un (iv (usz n)) .dead .dead un) m (.move ⟨8, []⟩) =
      .ok (usz n, fLocals n i v un un un .dead .dead un, m) from rfl]
  dsimp only
  rw [hOp]

/-- `bb2`: `switchInt(move _6)` on `true` enters the body. -/
theorem fs_h6_true (n i : Nat) :
    evalStepV2 fillProg (fst cm m 2 6 (fLocals n i v (iv (.bool true)) un un
      .dead .dead un)) =
    .step (fst cm m 3 0 (fLocals n i v un un un .dead .dead un)) := rfl

/-- `bb2`: `switchInt(move _6)` on `false` leaves the loop. -/
theorem fs_h6_false (n i : Nat) :
    evalStepV2 fillProg (fst cm m 2 6 (fLocals n i v (iv (.bool false)) un
      un .dead .dead un)) =
    .step (fst cm m 6 0 (fLocals n i v un un un .dead .dead un)) := rfl

/-- `bb3`: `StorageDead(_8)`, `StorageDead(_7)`, `StorageLive(_9)`,
`StorageLive(_10)`. -/
theorem fs_b0 (n i : Nat) :
    evalStepV2 fillProg (fst cm m 3 0 (fLocals n i v un un un .dead .dead
      un)) =
    .step (fst cm m 3 1 (fLocals n i v un un .dead .dead .dead un)) := rfl

theorem fs_b1 (n i : Nat) :
    evalStepV2 fillProg (fst cm m 3 1 (fLocals n i v un un .dead .dead .dead
      un)) =
    .step (fst cm m 3 2 (fLocals n i v un .dead .dead .dead .dead un)) := rfl

theorem fs_b2 (n i : Nat) :
    evalStepV2 fillProg (fst cm m 3 2 (fLocals n i v un .dead .dead .dead
      .dead un)) =
    .step (fst cm m 3 3 (fLocals n i v un .dead .dead (iv .unit) .dead
      un)) := rfl

theorem fs_b3 (n i : Nat) :
    evalStepV2 fillProg (fst cm m 3 3 (fLocals n i v un .dead .dead
      (iv .unit) .dead un)) =
    .step (fst cm m 3 4 (fLocals n i v un .dead .dead (iv .unit) un un)) :=
  rfl

/-- `bb3`: `v.push(7)`, given the effect of the push on the memory. -/
theorem fs_b5 {m' : MemoryState} {n i : Nat}
    (hCall : execCoreCallOpWithMemOutcome m .vecPush (pushArgs cm) .unit =
      .ok .unit m') :
    evalStepV2 fillProg (fst cm m 3 5 (fLocals n i v un .dead .dead
      (iv .unit) (vRef cm) un)) =
    .step (fst cm m' 4 0 (fLocals n i v un .dead .dead (iv .unit) un un)) :=
  evalStepV2_coreCall fillBody_get rfl rfl rfl rfl rfl rfl rfl rfl rfl hCall
    (writePlaceV2_immediate_ok rfl rfl rfl)

/-- `bb4`: `StorageDead(_10)`, `StorageDead(_9)`. -/
theorem fs_c0 (n i : Nat) :
    evalStepV2 fillProg (fst cm m 4 0 (fLocals n i v un .dead .dead
      (iv .unit) un un)) =
    .step (fst cm m 4 1 (fLocals n i v un .dead .dead (iv .unit) .dead
      un)) := rfl

theorem fs_c1 (n i : Nat) :
    evalStepV2 fillProg (fst cm m 4 1 (fLocals n i v un .dead .dead
      (iv .unit) .dead un)) =
    .step (fst cm m 4 2 (fLocals n i v un .dead .dead .dead .dead un)) := rfl

/-- `bb4`: `_11 = AddWithOverflow(copy _3, const 1_usize)`. -/
theorem fs_c2 {n i : Nat} (h : i + 1 < Nat.pow 2 64) :
    evalStepV2 fillProg (fst cm m 4 2 (fLocals n i v un .dead .dead .dead
      .dead un)) =
    .step (fst cm m 4 3 (fLocals n i v un .dead .dead .dead .dead
      (iv (.tuple [usz (i + 1), .bool false])))) := by
  have hChk : checkValV2 (.tuple [usz (i + 1), .bool false])
      (.tuple [usizeTy, .bool]) = true := by
    change (checkValV2 (usz (i + 1)) usizeTy &&
      (checkValV2 (.bool false) .bool && checkValV2List [] [])) = true
    rw [checkValV2_usz h]
    rfl
  refine evalStepV2_assign_local
    (l1 := fLocals n i v un .dead .dead .dead .dead un)
    fillBody_get rfl rfl rfl ?_ (writePlaceDestV2_immediate_ok hChk rfl rfl)
  unfold evalRvalueV2
  dsimp only
  rw [show evalPrimitiveOperandV2 fillBody.locals
      (fLocals n i v un .dead .dead .dead .dead un) m (.copy ⟨3, []⟩) =
      .ok (usz i, fLocals n i v un .dead .dead .dead .dead un, m) from rfl]
  dsimp only
  rw [show evalPrimitiveOperandV2 fillBody.locals
      (fLocals n i v un .dead .dead .dead .dead un) m (usizeConst 1) =
      .ok (usz 1, fLocals n i v un .dead .dead .dead .dead un, m) from rfl]
  dsimp only
  rw [evalBinOp_addWithOverflow_usz h]

/-- `bb4`: `assert(!move (_11.1))` passes. -/
theorem fs_c3 (n i : Nat) :
    evalStepV2 fillProg (fst cm m 4 3 (fLocals n i v un .dead .dead .dead
      .dead (iv (.tuple [usz (i + 1), .bool false])))) =
    .step (fst cm m 5 0 (fLocals n i v un .dead .dead .dead .dead
      (.partialTuple [some (usz (i + 1)), none]))) := rfl

/-- `bb5`: `_3 = move (_11.0)`. -/
theorem fs_d0 {n i : Nat} (h : i + 1 < Nat.pow 2 64) :
    evalStepV2 fillProg (fst cm m 5 0 (fLocals n i v un .dead .dead .dead
      .dead (.partialTuple [some (usz (i + 1)), none]))) =
    .step (fst cm m 5 1 (fLocals n (i + 1) v un .dead .dead .dead .dead
      un)) :=
  evalStepV2_assign_local fillBody_get rfl rfl rfl rfl
    (writePlaceDestV2_immediate_ok (checkValV2_usz h) rfl rfl)

/-- `bb5`: `_5 = const ()`, `StorageDead(_6)`, `goto bb2`. -/
theorem fs_d1 (n i : Nat) :
    evalStepV2 fillProg (fst cm m 5 1 (fLocals n i v un .dead .dead .dead
      .dead un)) =
    .step (fst cm m 5 2 (fLocals n i v un .dead .dead .dead .dead un)) := rfl

theorem fs_d2 (n i : Nat) :
    evalStepV2 fillProg (fst cm m 5 2 (fLocals n i v un .dead .dead .dead
      .dead un)) =
    .step (fst cm m 5 3 (fHead n i v)) := rfl

theorem fs_d3 (n i : Nat) :
    evalStepV2 fillProg (fst cm m 5 3 (fHead n i v)) =
    .step (fst cm m 2 0 (fHead n i v)) := rfl

/-- The exit locals with return slot `s0`, vector slot `s2`, and index slot
`s3`. -/
abbrev xLocals (n : Nat) (s0 s2 s3 : LocalSlot) : List LocalSlot :=
  ls15 s0 (iv (usz n)) s2 s3 .dead (iv .unit) .dead .dead .dead .dead .dead un
    un .dead un

/-- `bb6`: the exit statements up to `StorageDead(_4)`. -/
theorem fs_x0 (n : Nat) :
    evalStepV2 fillProg (fst cm m 6 0 (fLocals n n v un un un .dead .dead
      un)) =
    .step (fst cm m 6 1 (fLocals n n v un un .dead .dead .dead un)) := rfl

theorem fs_x1 (n : Nat) :
    evalStepV2 fillProg (fst cm m 6 1 (fLocals n n v un un .dead .dead .dead
      un)) =
    .step (fst cm m 6 2 (fLocals n n v un .dead .dead .dead .dead un)) := rfl

theorem fs_x2 (n : Nat) :
    evalStepV2 fillProg (fst cm m 6 2 (fLocals n n v un .dead .dead .dead
      .dead un)) =
    .step (fst cm m 6 3 (ls15 un (iv (usz n)) v (iv (usz n)) (iv .unit)
      (iv .unit) un .dead .dead .dead .dead un un (iv .unit) un)) := rfl

theorem fs_x3 (n : Nat) :
    evalStepV2 fillProg (fst cm m 6 3 (ls15 un (iv (usz n)) v (iv (usz n))
      (iv .unit) (iv .unit) un .dead .dead .dead .dead un un (iv .unit) un)) =
    .step (fst cm m 6 4 (ls15 un (iv (usz n)) v (iv (usz n)) (iv .unit)
      (iv .unit) un .dead .dead .dead .dead un un (iv .unit) un)) := rfl

theorem fs_x4 (n : Nat) :
    evalStepV2 fillProg (fst cm m 6 4 (ls15 un (iv (usz n)) v (iv (usz n))
      (iv .unit) (iv .unit) un .dead .dead .dead .dead un un (iv .unit) un)) =
    .step (fst cm m 6 5 (fLocals n n v un .dead .dead .dead .dead un)) := rfl

theorem fs_x5 (n : Nat) :
    evalStepV2 fillProg (fst cm m 6 5 (fLocals n n v un .dead .dead .dead
      .dead un)) =
    .step (fst cm m 6 6 (fHead n n v)) := rfl

theorem fs_x6 (n : Nat) :
    evalStepV2 fillProg (fst cm m 6 6 (fHead n n v)) =
    .step (fst cm m 6 7 (xLocals n un v (iv (usz n)))) := rfl

/-- `bb6`: `StorageDead(_3)`. -/
theorem fs_x8 (n : Nat) (s0 : LocalSlot) :
    evalStepV2 fillProg (fst cm m 6 8 (xLocals n s0 v (iv (usz n)))) =
    .step (fst cm m 6 9 (xLocals n s0 v .dead)) := rfl

end Steps

/-! ## Memory Steps of `fill` -/

theorem mem_append_single {a x : Allocation} :
    ∀ {L : List Allocation}, a ∈ L ++ [x] → a ∈ L ∨ a = x
  | [], h => by
    cases h with
    | head _ => exact .inr rfl
    | tail _ h' => cases h'
  | y :: ys, h => by
    cases h with
    | head _ => exact .inl (.head ys)
    | tail _ h' =>
      cases mem_append_single h' with
      | inl h1 => exact .inl (.tail y h1)
      | inr h2 => exact .inr h2

/-- The memory once `&mut v` first moves `v` into memory. -/
noncomputable abbrev ms0 (cm : CallerMemory) : MemoryState :=
  ⟨sid cm + 1, cm.allocations ++ stackA cm nilBytes true :: []⟩

/-- `bb3`: the first `_10 = &mut v` moves `v` into a stack allocation. -/
theorem fs_b4_first (cm : CallerMemory) (n : Nat) :
    evalStepV2 fillProg (fst cm (entryMemoryWithCaller cm) 3 4
      (fLocals n 0 (iv vecNil) un .dead .dead (iv .unit) un un)) =
    .step (fst cm (ms0 cm) 3 5
      (fLocals n 0 (vInd cm) un .dead .dead (iv .unit) (vRef cm) un)) :=
  evalStepV2_assign_local fillBody_get rfl rfl rfl
    (evalRvalueV2_ref_local
      (promote_imm_ok rfl rfl layout_vec
        (store_S (cm := cm) (L := []) rfl encode_nil rfl) rfl)
      (refValid_v (m := ms0 cm) findS rfl decode_nil owned_nil))
    (writePlaceDestV2_immediate_ok rfl rfl rfl)

/-- `bb3`: a later `_10 = &mut v` borrows the stack allocation of `v`. -/
theorem fs_b4 {cm : CallerMemory} {R : List Allocation} {n bid cap i nxt : Nat}
    (hIds : IdsOk cm R bid nxt) (hi : i ≤ cap) (hc1 : 1 ≤ cap)
    (hcap : cap < isizeMaxBytes) :
    evalStepV2 fillProg (fst cm (heapMem cm (hb bid cap i) true R bid cap i nxt)
      3 4 (fLocals n i (vInd cm) un .dead .dead (iv .unit) un un)) =
    .step (fst cm (heapMem cm (hb bid cap i) true R bid cap i nxt) 3 5
      (fLocals n i (vInd cm) un .dead .dead (iv .unit) (vRef cm) un)) :=
  evalStepV2_assign_local fillBody_get rfl rfl rfl
    (evalRvalueV2_ref_local rfl
      (refValid_v findS (vecBytes_length _ _ _)
        (decode_vecBytes _ _ _
          (by rw [toNat_cap hcap]; exact blt_true_of_lt hcap))
        (owned_buf_ok (findB (S := stackA cm (hb bid cap i) true)
          (B := bufA bid cap i) rfl rfl hIds.1 hIds.2.1) hi hc1 hcap)))
    (writePlaceDestV2_immediate_ok rfl rfl rfl)

/-- The first `v.push(7)` allocates a buffer of capacity `8`. -/
theorem push_first (cm : CallerMemory) :
    execCoreCallOpWithMemOutcome (ms0 cm) .vecPush (pushArgs cm) .unit =
      .ok .unit (heapMem cm (hb (sid cm + 1) 8 1) true [] (sid cm + 1) 8 1
        (sid cm + 2)) := by
  have e : (⟨sid cm + 1 + 1, (cm.allocations ++ [stackA cm nilBytes true]) ++
      [bufA (sid cm + 1) 8 0]⟩ : MemoryState) =
      heapMem cm nilBytes true [] (sid cm + 1) 8 0 (sid cm + 2) := by
    rw [List.append_assoc]
    rfl
  refine evalVecPush_growEmpty
    (readVec_v (m := ms0 cm) findS rfl decode_nil owned_nil)
    seven_enc seven_chk ?_ (write_handle (bs := nilBytes) rfl (by decide))
  change writeBytes ⟨sid cm + 1 + 1, (cm.allocations ++
    [stackA cm nilBytes true]) ++ [bufA (sid cm + 1) 8 0]⟩
    ⟨sid cm + 1, 0⟩ 0 [.init 7 none] = _
  rw [e]
  exact write_seven (fun _ h => nomatch h) (Nat.lt_succ_self _) (by decide)

/-- `IdsOk` after a growth. -/
theorem idsOk_grow {cm : CallerMemory} {R : List Allocation} {bid nxt : Nat}
    (cap : Nat) (hIds : IdsOk cm R bid nxt) :
    IdsOk cm (R ++ [retA bid cap]) nxt (nxt + 1) :=
  ⟨fun a ha => by
    cases mem_append_single ha with
    | inl h => exact Nat.lt_trans (hIds.1 a h) hIds.2.2
    | inr h => rw [h]; exact hIds.2.2,
   Nat.lt_trans hIds.2.1 hIds.2.2, Nat.lt_succ_self nxt⟩

/-- `v.push(7)` on a full buffer grows it. -/
theorem push_grow {cm : CallerMemory} {R : List Allocation}
    {bid cap nxt : Nat} (hIds : IdsOk cm R bid nxt) (hc1 : 1 ≤ cap)
    (h2 : cap * 2 < isizeMaxBytes) :
    execCoreCallOpWithMemOutcome (heapMem cm (hb bid cap cap) true R bid cap cap nxt)
        .vecPush (pushArgs cm) .unit =
      .ok .unit (heapMem cm (hb nxt (grownCap cap) (cap + 1)) true
        (R ++ [retA bid cap]) nxt (grownCap cap) (cap + 1) (nxt + 1)) := by
  have hcap : cap < isizeMaxBytes :=
    Nat.lt_of_le_of_lt (by rw [Nat.mul_two]; exact Nat.le_add_right cap cap) h2
  have hC := toNat_cap hcap
  have hIds' := idsOk_grow cap hIds
  have hG := grownCap_gt cap
  have hLen := bufBytes_length (Nat.le_refl cap)
  have e : (⟨nxt + 1, (cm.allocations ++ stackA cm (hb bid cap cap) true ::
      (R ++ [retA bid cap])) ++
      [⟨nxt, 0, .mut, List.replicate (grownCap cap * 1) .uninit, true⟩]⟩ :
      MemoryState) =
      heapMem cm (hb bid cap cap) true (R ++ [retA bid cap]) nxt
        (grownCap cap) 0 (nxt + 1) := by
    rw [Nat.mul_one, List.append_assoc, List.cons_append]
    rfl
  refine evalVecPush_growCopy
    (m1 := ⟨nxt, cm.allocations ++ stackA cm (hb bid cap cap) true ::
      (R ++ [retA bid cap])⟩)
    (m3 := heapMem cm (hb bid cap cap) true (R ++ [retA bid cap]) nxt
      (grownCap cap) cap (nxt + 1))
    (m4 := heapMem cm (hb bid cap cap) true (R ++ [retA bid cap]) nxt
      (grownCap cap) (cap + 1) (nxt + 1)) (oldBytes := sev cap)
    (readVec_head hIds (Nat.le_refl cap) hc1 hcap)
    seven_enc seven_chk (by rw [hC]; exact nat_beq_false_of_gt hc1)
    (by rw [hC]; exact growCap_ok hc1 h2) ?_
    (retire_buf hIds.1 hIds.2.1) ?_ ?_ ?_
  · rw [hC]
    dsimp only [heapMem]
    rw [readBytes_ok_of_alloc
      (findB (S := stackA cm (hb bid cap cap) true) (B := bufA bid cap cap)
        rfl rfl hIds.1 hIds.2.1) rfl
      (by
        unfold isInBounds
        change Nat.ble (0 + cap)
          (sev cap ++ List.replicate (cap - cap) AllocByte.uninit).length =
          true
        rw [hLen, Nat.zero_add]
        exact Nat.ble_eq_true_of_le (Nat.le_refl cap))
      (isAligned_zero _ _)]
    exact congrArg Except.ok bufBytes_take
  · change writeBytes ⟨nxt + 1, (cm.allocations ++
      stackA cm (hb bid cap cap) true :: (R ++ [retA bid cap])) ++
      [⟨nxt, 0, .mut, List.replicate (grownCap cap * 1) .uninit, true⟩]⟩
      ⟨nxt, 0⟩ 0 (sev cap) = _
    rw [e]
    exact write_block hIds'.1 hIds'.2.1 hc1 (Nat.le_of_lt hG)
  · rw [hC]
    exact write_seven hIds'.1 hIds'.2.1 hG
  · rw [hC]
    have hGLt := grownCap_lt hc1 h2
    exact write_handle (vecBytes_length _ _ _)
      (by rw [toNat_cap hGLt]; exact blt_true_of_lt hGLt)

/-! ## Exit Steps of `fill` -/

section Exit

variable (cm : CallerMemory) (m : MemoryState)

/-- `bb6`: `_0 = move v` with `v` still an immediate. -/
theorem fs_x7_imm (n : Nat) :
    evalStepV2 fillProg (fst cm m 6 7 (xLocals n un (iv vecNil) (iv (usz n)))) =
    .step (fst cm m 6 8 (xLocals n (iv vecNil) un (iv (usz n)))) := rfl

/-- `bb6`: `StorageDead(v)` with `v` still an immediate. -/
theorem fs_x9_imm (n : Nat) :
    evalStepV2 fillProg (fst cm m 6 9 (xLocals n (iv vecNil) un .dead)) =
    .step (fst cm m 6 10 (xLocals n (iv vecNil) .dead .dead)) := rfl

/-- `bb6`: `return` with `v` never moved into memory. -/
theorem fs_x10_imm (n : Nat) :
    evalStepV2 fillProg (fst cm m 6 10 (xLocals n (iv vecNil) .dead .dead)) =
    .done (.returned ⟨vecNil, extractReturnMemoryV2 cm m
      (xLocals n (iv vecNil) .dead .dead)⟩) :=
  evalStepV2_return_ok fillBody_get rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Exit

theorem readPlace_move_ind {l : List LocalSlot} {M M' : MemoryState}
    {cm : CallerMemory} {val : Val}
    (hSlot : Trusted.MirSemantics.getElem? l 2 = some (vInd cm))
    (hLoad : loadIndirectV2 M vecTy ⟨sid cm, 0⟩ = .ok (some val))
    (hDe : deinitIndirectV2 M vecTy ⟨sid cm, 0⟩ = .ok M') :
    readPlaceV2 fillBody.locals l M true ⟨2, []⟩ =
      .ok (vecTy, some val, l, M') := by
  unfold readPlaceV2
  rw [show Trusted.MirSemantics.getElem? fillBody.locals 2 = some vecTy
    from rfl, hSlot]
  dsimp only
  rw [iteF (!isSupportedV2LocalTy vecTy) rfl, hLoad]
  dsimp only
  rw [hDe]
  rfl

/-- `deinit` of the stack allocation of `v`. -/
theorem deinit_S {cm : CallerMemory} {R : List Allocation}
    {bid cap i nxt : Nat} {bs : List AllocByte} (hbs : bs.length = 24) :
    deinitIndirectV2 (heapMem cm bs true R bid cap i nxt) vecTy ⟨sid cm, 0⟩ =
      .ok (heapMem cm (List.replicate 24 .uninit) true R bid cap i nxt) := by
  unfold deinitIndirectV2 writeUninit
  rw [layout_vec]
  exact write_S hbs rfl

/-- `StorageDead(v)` frees the stack allocation of `v`. -/
theorem dealloc_S {cm : CallerMemory} {R : List Allocation}
    {bid cap i nxt : Nat} {bs : List AllocByte} :
    deallocateStack (heapMem cm bs true R bid cap i nxt) ⟨sid cm, 0⟩ =
      .ok (heapMem cm bs false R bid cap i nxt) := by
  unfold deallocateStack
  rw [iteF (!Nat.beq 0 0) rfl]
  dsimp only [heapMem]
  rw [findS]
  dsimp only
  rw [iteF (!(stackA cm bs true).live) rfl]
  exact congrArg (fun l => Except.ok (MemoryState.mk nxt l)) replS

theorem evalStepV2_storageDead_ind {p : Program} {body : Body}
    {bb : BasicBlock} {defId : DefId} {b i : Nat} {l l1 : List LocalSlot}
    {cm : CallerMemory} {m m1 : MemoryState} {lid : LocalId}
    {mplace : MemPlace}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i =
      some (.storageDead lid))
    (hGet : Trusted.MirSemantics.getElem? l lid = some (.indirect mplace))
    (hSet : Trusted.MirSemantics.setElem? l lid .dead = some l1)
    (hDealloc : deallocateStack m mplace = .ok m1)
    (hNz : Nat.beq lid 0 = false := by rfl) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId b (i + 1) l1) cm m1) := by
  rw [evalStepV2_stmt hBody hBB hStmt]
  unfold evalStatementV2
  dsimp only
  rw [iteF (Nat.beq lid 0) hNz, hGet]
  dsimp only
  rw [hSet]
  dsimp only
  unfold deallocateLocal
  dsimp only
  rw [hDealloc]

/-- The returned vector of `fill` once `v` is in memory. -/
noncomputable abbrev vecOut (bid cap n : Nat) : Val :=
  .vec ⟨some bid, 0, .isize⟩ (UInt64.ofNat cap) (UInt64.ofNat n)

section ExitHeap

variable {cm : CallerMemory} {R : List Allocation} {bid cap nxt : Nat}

/-- `bb6`: `_0 = move v` with `v` in memory. -/
theorem fs_x7 (n : Nat) (hcap : cap < isizeMaxBytes) :
    evalStepV2 fillProg (fst cm (heapMem cm (hb bid cap n) true R bid cap n nxt)
      6 7 (xLocals n un (vInd cm) (iv (usz n)))) =
    .step (fst cm (heapMem cm (List.replicate 24 .uninit) true R bid cap n nxt)
      6 8 (xLocals n (iv (vecOut bid cap n)) (vInd cm) (iv (usz n)))) := by
  refine evalStepV2_assign_local
    (l1 := xLocals n un (vInd cm) (iv (usz n)))
    fillBody_get rfl rfl rfl ?_ (writePlaceDestV2_immediate_ok rfl rfl rfl)
  unfold evalRvalueV2
  dsimp only
  have hR : readPlaceV2 fillBody.locals (xLocals n un (vInd cm) (iv (usz n)))
      (heapMem cm (hb bid cap n) true R bid cap n nxt) true ⟨2, []⟩ =
      .ok (vecTy, some (vecOut bid cap n),
        xLocals n un (vInd cm) (iv (usz n)),
        heapMem cm (List.replicate 24 .uninit) true R bid cap n nxt) :=
    readPlace_move_ind rfl
      (load_S findS (vecBytes_length _ _ _)
        (decode_vecBytes _ _ _
          (by rw [toNat_cap hcap]; exact blt_true_of_lt hcap)))
      (deinit_S (vecBytes_length _ _ _))
  rw [show evalOperandToSlotV2 fillBody.locals
      (xLocals n un (vInd cm) (iv (usz n)))
      (heapMem cm (hb bid cap n) true R bid cap n nxt) (.move ⟨2, []⟩) =
      .ok (vecTy, some (vecOut bid cap n),
        xLocals n un (vInd cm) (iv (usz n)),
        heapMem cm (List.replicate 24 .uninit) true R bid cap n nxt) from hR]
  rfl

/-- `bb6`: `StorageDead(v)` with `v` in memory. -/
theorem fs_x9 (n : Nat) (s0 : LocalSlot) {bs : List AllocByte} :
    evalStepV2 fillProg (fst cm (heapMem cm bs true R bid cap n nxt) 6 9
      (xLocals n s0 (vInd cm) .dead)) =
    .step (fst cm (heapMem cm bs false R bid cap n nxt) 6 10
      (xLocals n s0 .dead .dead)) := by
  exact evalStepV2_storageDead_ind fillBody_get rfl rfl rfl rfl dealloc_S

/-- `bb6`: `return` with `v` in memory. -/
theorem fs_x10 (n : Nat) {bs : List AllocByte} (hIds : IdsOk cm R bid nxt)
    (hn : n ≤ cap) (hc1 : 1 ≤ cap) (hcap : cap < isizeMaxBytes) :
    evalStepV2 fillProg (fst cm (heapMem cm bs false R bid cap n nxt) 6 10
      (xLocals n (iv (vecOut bid cap n)) .dead .dead)) =
    .done (.returned ⟨vecOut bid cap n, extractReturnMemoryV2 cm
      (heapMem cm bs false R bid cap n nxt)
      (xLocals n (iv (vecOut bid cap n)) .dead .dead)⟩) := by
  have hOwned := owned_buf_ok (m := heapMem cm bs false R bid cap n nxt)
    (findB (S := stackA cm bs false) (B := bufA bid cap n) rfl rfl hIds.1
      hIds.2.1) hn hc1 hcap
  refine evalStepV2_return_ok fillBody_get rfl rfl rfl rfl rfl rfl rfl rfl
    ?_ ?_
  · change (match ownedValidInMem (heapMem cm bs false R bid cap n nxt) true
        vecTy (vecOut bid cap n) with
      | .ok () => true
      | .error _ => false) = true
    rw [ownedValidInMem_vec_byte
        (by rw [toNat_cap hcap]; exact blt_true_of_lt hcap),
      hOwned]
  · change spansPairwiseDisjoint
        (if Nat.beq ((UInt64.ofNat cap).toNat * 1) 0 then []
        else [(true, bid, 0, (UInt64.ofNat cap).toNat * 1)]) = true
    cases Nat.beq ((UInt64.ofNat cap).toNat * 1) 0 <;> rfl

end ExitHeap

/-! ## The Returned Buffer -/

theorem find_some_id {id : AllocId} :
    ∀ {L : List Allocation} {a : Allocation},
      findAllocation id L = some a → a.allocId = id
  | [], _, h => by cases h
  | x :: xs, a, h => by
    cases hEq : Nat.beq x.allocId id with
    | true =>
      rw [findAllocation_cons_eq hEq] at h
      injection h with h
      rw [← h]
      exact Nat.eq_of_beq_eq_true hEq
    | false =>
      rw [findAllocation_cons_ne hEq] at h
      exact find_some_id h

/-- Every allocation of `extractCallerAllocations m L` has the id of an
allocation of `L`. -/
theorem lt_of_mem_extract {m : MemoryState} {bound : Nat} :
    ∀ {L : List Allocation}, (∀ a, a ∈ L → a.allocId < bound) →
      ∀ a, a ∈ extractCallerAllocations m L → a.allocId < bound
  | [], _, _, h => by cases h
  | y :: ys, hL, a, h => by
    cases h with
    | head _ =>
      cases hF : findAllocation y.allocId m.allocations with
      | none => exact hL y (.head ys)
      | some z =>
        change z.allocId < bound
        rw [find_some_id hF]
        exact hL y (.head ys)
    | tail _ h' => exact lt_of_mem_extract (fun b hb => hL b (.tail y hb)) a h'

theorem calleeLive_append (cIds fIds : List AllocId) :
    ∀ (A B : List Allocation),
      calleeLiveAllocations cIds fIds (A ++ B) =
        calleeLiveAllocations cIds fIds A ++ calleeLiveAllocations cIds fIds B
  | [], _ => rfl
  | a :: rest, B => by
    change (if (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId cIds && natNotElem a.allocId fIds) = true then
        a :: calleeLiveAllocations cIds fIds (rest ++ B)
      else calleeLiveAllocations cIds fIds (rest ++ B)) =
      (if (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId cIds && natNotElem a.allocId fIds) = true then
        a :: calleeLiveAllocations cIds fIds rest
      else calleeLiveAllocations cIds fIds rest) ++
        calleeLiveAllocations cIds fIds B
    cases (a.live && Mutability.beq a.mutability .mut &&
        natNotElem a.allocId cIds && natNotElem a.allocId fIds) with
    | true =>
      exact congrArg (a :: ·) (calleeLive_append cIds fIds rest B)
    | false => exact calleeLive_append cIds fIds rest B

theorem lt_of_mem_calleeLive {cIds fIds : List AllocId} {bound : Nat} :
    ∀ {L : List Allocation}, (∀ a, a ∈ L → a.allocId < bound) →
      ∀ a, a ∈ calleeLiveAllocations cIds fIds L → a.allocId < bound
  | [], _, _, h => by cases h
  | y :: ys, hL, a, h => by
    revert h
    change a ∈ (if (y.live && Mutability.beq y.mutability .mut &&
        natNotElem y.allocId cIds && natNotElem y.allocId fIds) = true then
        y :: calleeLiveAllocations cIds fIds ys
      else calleeLiveAllocations cIds fIds ys) → a.allocId < bound
    cases (y.live && Mutability.beq y.mutability .mut &&
        natNotElem y.allocId cIds && natNotElem y.allocId fIds) with
    | true =>
      intro h
      cases h with
      | head _ => exact hL y (.head ys)
      | tail _ h' =>
        exact lt_of_mem_calleeLive (fun b hb => hL b (.tail y hb)) a h'
    | false =>
      intro h
      exact lt_of_mem_calleeLive (fun b hb => hL b (.tail y hb)) a h

theorem lt_of_mem_allocIdsOf {bound : Nat} :
    ∀ {L : List Allocation}, (∀ a, a ∈ L → a.allocId < bound) →
      ∀ y, y ∈ allocIdsOf L → y < bound
  | [], _, _, h => by cases h
  | a :: rest, hL, y, h => by
    cases h with
    | head _ => exact hL a (.head rest)
    | tail _ h' =>
      exact lt_of_mem_allocIdsOf (fun b hb => hL b (.tail a hb)) y h'

theorem mem_append_cons_inv {a x : Allocation} {B : List Allocation} :
    ∀ {A : List Allocation}, a ∈ A ++ x :: B → a ∈ A ∨ a = x ∨ a ∈ B
  | [], h => by
    cases h with
    | head _ => exact .inr (.inl rfl)
    | tail _ h' => exact .inr (.inr h')
  | y :: ys, h => by
    cases h with
    | head _ => exact .inl (.head ys)
    | tail _ h' =>
      cases mem_append_cons_inv h' with
      | inl h1 => exact .inl (.tail y h1)
      | inr h2 => exact .inr h2

/-- The returned memory of `fill` holds the live buffer. -/
theorem find_buf_out {cm : CallerMemory} {R : List Allocation}
    {bs : List AllocByte} {bid cap n nxt : Nat} {L : List LocalSlot}
    (hIds : IdsOk cm R bid nxt) (hL : frameLocalAllocIds L = []) :
    findAllocation bid (extractReturnMemoryV2 cm
      (heapMem cm bs false R bid cap n nxt) L).allocations =
      some (bufA bid cap n) := by
  have hC : ∀ a, a ∈ cm.allocations → a.allocId < bid :=
    fun a ha => Nat.lt_trans (caller_lt_sid cm a ha) hIds.2.1
  have hPre : ∀ a, a ∈ cm.allocations ++ stackA cm bs false :: R →
      a.allocId < bid := by
    intro a ha
    cases mem_append_cons_inv ha with
    | inl h => exact hC a h
    | inr h =>
      cases h with
      | inl h => rw [h]; exact hIds.2.1
      | inr h => exact hIds.1 a h
  have hNot : natNotElem bid (allocIdsOf cm.allocations) = true :=
    natNotElem_of_forall_ne (fun y hy he =>
      Nat.lt_irrefl y (he ▸ lt_of_mem_allocIdsOf hC y hy))
  unfold extractReturnMemoryV2 extractCallerMemory
  dsimp only [heapMem]
  rw [hL, findAllocation_append_of_lt (lt_of_mem_extract hC),
    ← List.cons_append, ← List.append_assoc, calleeLive_append,
    findAllocation_append_of_lt (lt_of_mem_calleeLive hPre)]
  change findAllocation bid
    (if (true && true && natNotElem bid (allocIdsOf cm.allocations) &&
      natNotElem bid []) = true then
      [bufA bid cap n] ++ calleeLiveAllocations (allocIdsOf cm.allocations)
        [] []
    else calleeLiveAllocations (allocIdsOf cm.allocations) [] []) = _
  rw [hNot]
  exact findAllocation_cons_eq (Nat.beq_refl _)

/-! ## The Loop -/

/-- One iteration from the loop head with index `i < n`, given the borrow
step `hB4` and the push `hCall`: twenty-one steps reach the loop head with
index `i + 1`. -/
theorem iter_gen {cm : CallerMemory} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {M M1 M2 : MemoryState} {v v' : LocalSlot} {n i : Nat}
    (hi : i < n) (hn : n < Nat.pow 2 64)
    (hB4 : evalStepV2 fillProg (fst cm M 3 4
      (fLocals n i v un .dead .dead (iv .unit) un un)) =
      .step (fst cm M1 3 5
        (fLocals n i v' un .dead .dead (iv .unit) (vRef cm) un)))
    (hCall : execCoreCallOpWithMemOutcome M1 .vecPush (pushArgs cm) .unit =
      .ok .unit M2)
    (hStop : stop (fst cm M2 2 0 (fHead n (i + 1) v'))) :
    wpUntilV2 fillProg stop onDone onFault 21 (fst cm M 2 0 (fHead n i v)) := by
  have hi1 : i + 1 < Nat.pow 2 64 := Nat.lt_of_le_of_lt hi hn
  have hi0 : i < Nat.pow 2 64 := Nat.lt_trans (Nat.lt_succ_self i) hi1
  have hOp : evalBinOp .lt (usz i) (usz n) = .ok (.bool true) := by
    rw [evalBinOp_lt_usz hi0 hn, decide_ofNat_lt_true hi]
  exact wpUntilV2_step_eq (fs_h0 cm M v n i)
    (wpUntilV2_step_eq (fs_h1 cm M v n i)
    (wpUntilV2_step_eq (fs_h2 cm M v hi0)
    (wpUntilV2_step_eq (fs_h3 cm M v n i)
    (wpUntilV2_step_eq (fs_h4 cm M v hn)
    (wpUntilV2_step_eq (fs_h5 cm M v hOp)
    (wpUntilV2_step_eq (fs_h6_true cm M v n i)
    (wpUntilV2_step_eq (fs_b0 cm M v n i)
    (wpUntilV2_step_eq (fs_b1 cm M v n i)
    (wpUntilV2_step_eq (fs_b2 cm M v n i)
    (wpUntilV2_step_eq (fs_b3 cm M v n i)
    (wpUntilV2_step_eq hB4
    (wpUntilV2_step_eq (fs_b5 cm M1 v' hCall)
    (wpUntilV2_step_eq (fs_c0 cm M2 v' n i)
    (wpUntilV2_step_eq (fs_c1 cm M2 v' n i)
    (wpUntilV2_step_eq (fs_c2 cm M2 v' hi1)
    (wpUntilV2_step_eq (fs_c3 cm M2 v' n i)
    (wpUntilV2_step_eq (fs_d0 cm M2 v' hi1)
    (wpUntilV2_step_eq (fs_d1 cm M2 v' n (i + 1))
    (wpUntilV2_step_eq (fs_d2 cm M2 v' n (i + 1))
    (wpUntilV2_step_eq (fs_d3 cm M2 v' n (i + 1))
    (wpUntilV2_stop hStop)))))))))))))))))))))

/-- The memory invariant at the loop head with index `i`, once `v` is in
memory: `v`'s handle names the live buffer, which holds `i` bytes `7`, and
`i ≤ cap < 2^63`. -/
@[expose] def HeapOk (cm : CallerMemory) (i : Nat) (m : MemoryState) : Prop :=
  ∃ (R : List Allocation) (bid cap nxt : Nat),
    m = heapMem cm (hb bid cap i) true R bid cap i nxt ∧ IdsOk cm R bid nxt ∧
      i ≤ cap ∧ 1 ≤ cap ∧ cap < isizeMaxBytes

/-- The loop-head invariant with bound `n` and index `i`. -/
@[expose] def FillHead (cm : CallerMemory) (n i : Nat) :
    List LocalSlot → CallerMemory → MemoryState → Prop :=
  fun l cm' m' => l = fHead n i (vInd cm) ∧ cm' = cm ∧ HeapOk cm i m'

/-- The loop head `bb2` of `fill`, structurally. -/
abbrev fillLoopHead (cm : CallerMemory) (n i : Nat) : State → Prop :=
  LoopHeadV2 [] (frameV2 0 0 0 []) 2 (FillHead cm n i)

theorem fillLoopHead_elim {cm : CallerMemory} {n i : Nat} {s : State}
    (h : fillLoopHead cm n i s) :
    ∃ M, s = fst cm M 2 0 (fHead n i (vInd cm)) ∧ HeapOk cm i M := by
  let ⟨l, cm', m', hs, hl, hcm, hm⟩ := LoopHeadV2.elim h
  subst hs hl hcm
  exact ⟨m', rfl, hm⟩

theorem fillLoopHead_intro {cm : CallerMemory} {n i : Nat} {M : MemoryState}
    (h : HeapOk cm i M) :
    fillLoopHead cm n i (fst cm M 2 0 (fHead n i (vInd cm))) :=
  loopHeadV2_stateV2_iff.mpr ⟨rfl, rfl, h⟩

theorem two_pow_62_double : Nat.pow 2 62 + Nat.pow 2 62 = isizeMaxBytes :=
  by decide

/-- One later iteration: from the loop head with index `i < n ≤ 2^62`, the
push either fits in the buffer or grows it. -/
theorem heap_iter {cm : CallerMemory} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    {n i : Nat} {M : MemoryState} (hi : i < n) (hN : n ≤ Nat.pow 2 62)
    (hM : HeapOk cm i M)
    (hStop : ∀ M', HeapOk cm (i + 1) M' →
      stop (fst cm M' 2 0 (fHead n (i + 1) (vInd cm)))) :
    wpUntilV2 fillProg stop onDone onFault 21
      (fst cm M 2 0 (fHead n i (vInd cm))) := by
  let ⟨R, bid, cap, nxt, hMeq, hIds, hic, hc1, hcap⟩ := hM
  subst hMeq
  have hn : n < Nat.pow 2 64 := Nat.lt_of_le_of_lt hN (by decide)
  cases Nat.lt_or_ge i cap with
  | inl hlt =>
    exact iter_gen hi hn (fs_b4 hIds hic hc1 hcap) (push_inplace hIds hlt hcap)
      (hStop _ ⟨R, bid, cap, nxt, rfl, hIds, hlt, hc1, hcap⟩)
  | inr hge =>
    have hEq : i = cap := Nat.le_antisymm hic hge
    subst hEq
    have hi62 : i < Nat.pow 2 62 := Nat.lt_of_lt_of_le hi hN
    have h2 : i * 2 < isizeMaxBytes := by
      rw [Nat.mul_two, ← two_pow_62_double]
      exact Nat.add_lt_add hi62 hi62
    have hG := grownCap_gt i
    exact iter_gen hi hn (fs_b4 hIds hic hc1 hcap) (push_grow hIds hc1 h2)
      (hStop _ ⟨R ++ [retA bid i], nxt, grownCap i, nxt + 1, rfl,
        idsOk_grow i hIds, hG, Nat.le_trans hc1 (Nat.le_of_lt hG),
        grownCap_lt hc1 h2⟩)

/-- Loop invariant with `k` iterations left. -/
@[expose] def FillInv (cm : CallerMemory) (n k : Nat) (s : State) : Prop :=
  ∃ i, i + k = n ∧ fillLoopHead cm n i s

theorem fillInv_zero {cm : CallerMemory} {n : Nat} {s : State}
    (h : FillInv cm n 0 s) : fillLoopHead cm n n s := by
  let ⟨i, hi, hHead⟩ := h
  rw [Nat.add_zero] at hi
  subst hi
  exact hHead

theorem fillInv_iter {cm : CallerMemory} {onDone : TerminalOut → Prop}
    {onFault : FaultKind → Prop} {n : Nat} (hN : n ≤ Nat.pow 2 62) (k : Nat)
    (s : State) (h : FillInv cm n (k + 1) s) :
    ∃ f, wpUntilV2 fillProg
      (fun s' => FillInv cm n k s' ∨ fillLoopHead cm n n s')
      onDone onFault f s := by
  let ⟨i, hik, hHead⟩ := h
  let ⟨M, hs, hM⟩ := fillLoopHead_elim hHead
  subst hs
  have hLt : i < n := by
    rw [← hik]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
      (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le k)) i)
  exact ⟨21, heap_iter hLt hN hM (fun M' hM' => Or.inl
    ⟨i + 1, by rw [Nat.add_assoc, Nat.add_comm 1 k]; exact hik,
      fillLoopHead_intro hM'⟩)⟩

/-- The outcome of `fill n` once `v` is in memory. -/
noncomputable abbrev heapOut (cm : CallerMemory) (R : List Allocation)
    (bid cap n nxt : Nat) : TerminalOut :=
  .returned ⟨vecOut bid cap n, extractReturnMemoryV2 cm
    (heapMem cm (List.replicate 24 .uninit) false R bid cap n nxt)
    (xLocals n (iv (vecOut bid cap n)) .dead .dead)⟩

/-- From the loop head with index `n`, `fill` returns its vector. -/
theorem heap_exit {post : TerminalOut → Prop} {cm : CallerMemory} {n : Nat}
    {M : MemoryState} (hn : n < Nat.pow 2 64) (hM : HeapOk cm n M)
    (hPost : ∀ R bid cap nxt, IdsOk cm R bid nxt → n ≤ cap →
      post (heapOut cm R bid cap n nxt)) :
    RunsV2 fillProg post (fst cm M 2 0 (fHead n n (vInd cm))) := by
  let ⟨R, bid, cap, nxt, hMeq, hIds, hic, hc1, hcap⟩ := hM
  subst hMeq
  have hOp : evalBinOp .lt (usz n) (usz n) = .ok (.bool false) := by
    rw [evalBinOp_lt_usz hn hn, decide_ofNat_lt_self n]
  let M := heapMem cm (hb bid cap n) true R bid cap n nxt
  let M' := heapMem cm (List.replicate 24 .uninit) true R bid cap n nxt
  let v := vInd cm
  exact runsV2_step (fs_h0 cm M v n n)
    (runsV2_step (fs_h1 cm M v n n)
    (runsV2_step (fs_h2 cm M v hn)
    (runsV2_step (fs_h3 cm M v n n)
    (runsV2_step (fs_h4 cm M v hn)
    (runsV2_step (fs_h5 cm M v hOp)
    (runsV2_step (fs_h6_false cm M v n n)
    (runsV2_step (fs_x0 cm M v n)
    (runsV2_step (fs_x1 cm M v n)
    (runsV2_step (fs_x2 cm M v n)
    (runsV2_step (fs_x3 cm M v n)
    (runsV2_step (fs_x4 cm M v n)
    (runsV2_step (fs_x5 cm M v n)
    (runsV2_step (fs_x6 cm M v n)
    (runsV2_step (fs_x7 n hcap)
    (runsV2_step (fs_x8 cm M' v n (iv (vecOut bid cap n)))
    (runsV2_step (fs_x9 n (iv (vecOut bid cap n)))
    (runsV2_done (fs_x10 n hIds hic hc1 hcap)
      (hPost R bid cap nxt hIds hic))))))))))))))))))

/-- With `n = 0`, the loop exits at once and `fill` returns `Vec::new()`. -/
theorem imm_exit {post : TerminalOut → Prop} (cm : CallerMemory)
    (m : MemoryState) (hPost : ∀ rm, post (.returned ⟨vecNil, rm⟩)) :
    RunsV2 fillProg post (fst cm m 2 0 (fHead 0 0 (iv vecNil))) := by
  have h0 : (0 : Nat) < Nat.pow 2 64 := by decide
  have hOp : evalBinOp .lt (usz 0) (usz 0) = .ok (.bool false) := by
    rw [evalBinOp_lt_usz h0 h0, decide_ofNat_lt_self 0]
  let v := iv vecNil
  exact runsV2_step (fs_h0 cm m v 0 0)
    (runsV2_step (fs_h1 cm m v 0 0)
    (runsV2_step (fs_h2 cm m v h0)
    (runsV2_step (fs_h3 cm m v 0 0)
    (runsV2_step (fs_h4 cm m v h0)
    (runsV2_step (fs_h5 cm m v hOp)
    (runsV2_step (fs_h6_false cm m v 0 0)
    (runsV2_step (fs_x0 cm m v 0)
    (runsV2_step (fs_x1 cm m v 0)
    (runsV2_step (fs_x2 cm m v 0)
    (runsV2_step (fs_x3 cm m v 0)
    (runsV2_step (fs_x4 cm m v 0)
    (runsV2_step (fs_x5 cm m v 0)
    (runsV2_step (fs_x6 cm m v 0)
    (runsV2_step (fs_x7_imm cm m 0)
    (runsV2_step (fs_x8 cm m un 0 (iv vecNil))
    (runsV2_step (fs_x9_imm cm m 0)
    (runsV2_done (fs_x10_imm cm m 0) (hPost _))))))))))))))))))

/-! ## Specification -/

/-- A valid query passes one `usize` argument `n < 2^64`. -/
theorem fill_validArgs_inv {q : Query} (hValid : ValidEntryArgsV2 fillBody q) :
    ∃ n, n < Nat.pow 2 64 ∧ q.args = [usz n] := by
  let ⟨_, hMatch, _, _⟩ := hValid
  let ⟨v0, hArgs, hChk⟩ := checkArgsMatchV2_singleton_inv
    (t0 := usizeTy) hMatch
  let ⟨bits, hv, hWf⟩ := checkValV2_isize_inv hChk
  have hTr : truncateBits .isize bits = bits := by
    unfold ScalarVal.wf at hWf
    dsimp only at hWf
    exact eq_of_beq hWf
  have hLt : bits.toNat < Nat.pow 2 64 := by
    rw [← hTr, toNat_truncateBits]
    exact Nat.mod_lt _ (intWidth_modulus_pos .isize)
  have hBits : bits = BitVec.ofNat 128 bits.toNat :=
    bitVec_eq_of_toNat_eq (usz_toNat hLt).symm
  refine ⟨bits.toNat, hLt, ?_⟩
  rw [hArgs, hv]
  exact congrArg (fun b => [Val.scalar ⟨.isize, false, b⟩]) hBits

/-- The entry state of `fill` on argument `n`. -/
theorem fill_initState {q : Query} {n : Nat}
    (hValid : ValidEntryArgsV2 fillBody q) (hArgs : q.args = [usz n]) :
    initStateV2 fillProg q = .ok (fst q.callerMem
      (entryMemoryWithCaller q.callerMem) 0 0 (initLocals n)) := by
  have h := BodyCtx.initStateV2_ok_frameV2 ⟨fillProg, 0, fillBody⟩ rfl
    fill_admitted hValid
  rw [hArgs] at h
  exact h

/-- The entry steps reach the loop head with `v` empty. -/
theorem entry_wp {cm : CallerMemory} {m : MemoryState} {stop : State → Prop}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop} {f n : Nat}
    (h : wpUntilV2 fillProg stop onDone onFault f
      (fst cm m 2 0 (fHead n 0 (iv vecNil)))) :
    wpUntilV2 fillProg stop onDone onFault (f + 6)
      (fst cm m 0 0 (initLocals n)) :=
  wpUntilV2_step_eq (fs_e0 cm m n)
    (wpUntilV2_step_eq (fs_e1 cm m n)
    (wpUntilV2_step_eq (fs_e2 cm m n)
    (wpUntilV2_step_eq (fs_e3 cm m n)
    (wpUntilV2_step_eq (fs_e4 cm m n)
    (wpUntilV2_step_eq (fs_e5 cm m n) h)))))

/-- `fill n` for a valid query with argument `n ≤ 2^62`, for every
postcondition `post n` that both exits establish. -/
theorem fill_spec_gen (post : Nat → TerminalOut → Prop)
    (hImm : ∀ rm, post 0 (.returned ⟨vecNil, rm⟩))
    (hHeap : ∀ cm n R bid cap nxt, IdsOk cm R bid nxt → n ≤ cap →
      post n (heapOut cm R bid cap n nxt))
    (q : Query) (hValid : ValidEntryArgsV2 fillBody q)
    {n : Nat} (hArgs : q.args = [usz n]) (hN : n ≤ Nat.pow 2 62) :
    SatisfiesPostV2 fillProg q (post n) ∧ ¬ DivergesV2 fillProg q ∧
      ∃ out, BehaviorV2 fillProg q out ∧ post n out := by
  have hn : n < Nat.pow 2 64 := Nat.lt_of_le_of_lt hN (by decide)
  have hInit := fill_initState hValid hArgs
  let cm := q.callerMem
  let m0 := entryMemoryWithCaller q.callerMem
  cases n with
  | zero =>
    exact wellFormed_and_spec_of_wpUntilV2
      (stop := fun s => s = fst cm m0 2 0 (fHead 0 0 (iv vecNil))) hInit
      (entry_wp (f := 0) (wpUntilV2_stop rfl))
      (fun s hs => by subst hs; exact imm_exit cm m0 hImm)
  | succ k =>
    have hFirst : wpUntilV2 fillProg (FillInv cm (k + 1) k)
        (post (k + 1)) (fun _ => False) 21
        (fst cm m0 2 0 (fHead (k + 1) 0 (iv vecNil))) :=
      iter_gen (Nat.succ_pos k) hn (fs_b4_first cm (k + 1)) (push_first cm)
        ⟨1, Nat.add_comm 1 k, fillLoopHead_intro
          ⟨[], sid cm + 1, 8, sid cm + 2, rfl,
            ⟨(fun _ h => nomatch h), Nat.lt_succ_self _, Nat.lt_succ_self _⟩,
            by decide, by decide, by decide⟩⟩
    let ⟨F, hF⟩ := wpUntilV2_bind_exists ⟨_, entry_wp hFirst⟩
      (fun s hs => wpLoopV2_countdown (p := fillProg)
        (Inv := FillInv cm (k + 1)) (Exit := fillLoopHead cm (k + 1) (k + 1))
        (onDone := post (k + 1)) (onFault := fun _ => False)
        (fun _ h => fillInv_zero h) (fillInv_iter hN) k s hs)
    exact wellFormed_and_spec_of_wpUntilV2 hInit hF (fun s hs => by
      let ⟨M, hs', hM⟩ := fillLoopHead_elim hs
      subst hs'
      exact heap_exit hn hM (hHeap cm (k + 1)))

/-- Postcondition of `fill n`: it returns a vector of length `n`. -/
@[expose] def fillPost (n : Nat) (out : TerminalOut) : Prop :=
  ∃ (p : PtrVal) (cap : UInt64) (rm : CallerMemory),
    out = .returned ⟨.vec p cap (UInt64.ofNat n), rm⟩

/-- Postcondition of `fill n` with contents: it returns a vector of length
`n` whose buffer, in the returned memory, is live and starts with `n` bytes
`7`. -/
@[expose] def fillBytesPost (n : Nat) (out : TerminalOut) : Prop :=
  ∃ (p : PtrVal) (cap : UInt64) (rm : CallerMemory),
    out = .returned ⟨.vec p cap (UInt64.ofNat n), rm⟩ ∧
      (n = 0 ∨ ∃ (bid : AllocId) (a : Allocation),
        p = ⟨some bid, 0, .isize⟩ ∧
        findAllocation bid rm.allocations = some a ∧ a.live = true ∧
        a.bytes.take n = List.replicate n (.init 7 none))

/-- `fill n` for a valid query with argument `n ≤ 2^62`. -/
theorem fill_spec_arg (q : Query) (hValid : ValidEntryArgsV2 fillBody q)
    {n : Nat} (hArgs : q.args = [usz n]) (hN : n ≤ Nat.pow 2 62) :
    SatisfiesPostV2 fillProg q (fillPost n) ∧ ¬ DivergesV2 fillProg q ∧
      ∃ out, BehaviorV2 fillProg q out ∧ fillPost n out :=
  fill_spec_gen fillPost (fun rm => ⟨_, _, rm, rfl⟩)
    (fun _ _ _ _ _ _ _ _ => ⟨_, _, _, rfl⟩) q hValid hArgs hN

/-- `fill n`, with contents, for a valid query with argument `n ≤ 2^62`. -/
theorem fill_bytes_spec_arg (q : Query) (hValid : ValidEntryArgsV2 fillBody q)
    {n : Nat} (hArgs : q.args = [usz n]) (hN : n ≤ Nat.pow 2 62) :
    SatisfiesPostV2 fillProg q (fillBytesPost n) ∧ ¬ DivergesV2 fillProg q ∧
      ∃ out, BehaviorV2 fillProg q out ∧ fillBytesPost n out :=
  fill_spec_gen fillBytesPost (fun rm => ⟨_, _, rm, rfl, .inl rfl⟩)
    (fun _ n _ bid cap _ hIds _ => ⟨_, _, _, rfl, .inr ⟨bid, bufA bid cap n,
      rfl, find_buf_out hIds rfl, rfl,
      list_take_append_eq _ _ n (list_length_replicate _ n)⟩⟩)
    q hValid hArgs hN

/-- **Canary.** For every valid query whose argument is at most `2^62`,
`fill` returns a vector of length `n`: it satisfies `SatisfiesPostV2` (hence
`WellFormedV2`), never diverges, and has a terminating behavior that returns a
vector of length `n`. The trip count is the symbolic argument `n`. The bound
`n ≤ 2^62` is exact for the model: pushing onto a full buffer of capacity
`2^62` doubles it past `isize::MAX`, a capacity-overflow panic. -/
theorem fill_spec (q : Query) (hValid : ValidEntryArgsV2 fillBody q)
    (hSmall : ∀ n, n < Nat.pow 2 64 → q.args = [usz n] →
      n ≤ Nat.pow 2 62) :
    ∃ n, q.args = [usz n] ∧
      SatisfiesPostV2 fillProg q (fillPost n) ∧ ¬ DivergesV2 fillProg q ∧
      ∃ out, BehaviorV2 fillProg q out ∧ fillPost n out :=
  let ⟨n, hn, hArgs⟩ := fill_validArgs_inv hValid
  ⟨n, hArgs, fill_spec_arg q hValid hArgs (hSmall n hn hArgs)⟩

/-- **Canary, with contents.** As `fill_spec`, and the returned vector's
buffer is live in the returned memory and holds `n` bytes `7`. -/
theorem fill_bytes_spec (q : Query) (hValid : ValidEntryArgsV2 fillBody q)
    (hSmall : ∀ n, n < Nat.pow 2 64 → q.args = [usz n] →
      n ≤ Nat.pow 2 62) :
    ∃ n, q.args = [usz n] ∧
      SatisfiesPostV2 fillProg q (fillBytesPost n) ∧
      ¬ DivergesV2 fillProg q ∧
      ∃ out, BehaviorV2 fillProg q out ∧ fillBytesPost n out :=
  let ⟨n, hn, hArgs⟩ := fill_validArgs_inv hValid
  ⟨n, hArgs, fill_bytes_spec_arg q hValid hArgs (hSmall n hn hArgs)⟩

/-- **Non-vacuity.** The query passing `3` and no caller memory is valid and
satisfies the bound, so `fill_spec` applies to it and `fill` returns a vector
of length `3`. -/
theorem fill_validArgs_three :
    ValidEntryArgsV2 fillBody { args := [usz 3], callerMem := ⟨[]⟩ } :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem fill_returns_three :
    ∃ out, BehaviorV2 fillProg { args := [usz 3], callerMem := ⟨[]⟩ } out ∧
      fillBytesPost 3 out :=
  (fill_bytes_spec_arg _ fill_validArgs_three rfl (by decide)).2.2

/-- The bound of `fill_spec` holds for the query passing `3`. -/
theorem fill_small_three : ∀ n, n < Nat.pow 2 64 →
    [usz 3] = [usz n] → n ≤ Nat.pow 2 62 := by
  intro n hn h
  injection h with h
  injection h with h
  injection h with _ _ h
  have h3 := congrArg BitVec.toNat h
  rw [usz_toNat (by decide : 3 < Nat.pow 2 64), usz_toNat hn] at h3
  rw [← h3]
  decide

/-- `fill_spec` applies to the query passing `3`: its hypotheses hold. -/
theorem fill_spec_three :
    ∃ n, [usz 3] = [usz n] ∧
      SatisfiesPostV2 fillProg { args := [usz 3], callerMem := ⟨[]⟩ }
        (fillPost n) ∧
      ¬ DivergesV2 fillProg { args := [usz 3], callerMem := ⟨[]⟩ } ∧
      ∃ out, BehaviorV2 fillProg { args := [usz 3], callerMem := ⟨[]⟩ } out ∧
        fillPost n out :=
  fill_spec _ fill_validArgs_three fill_small_three

end Anneal.LoopInvV2.PushCanary

end
