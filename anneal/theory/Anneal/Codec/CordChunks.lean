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
public import Init.Data.UInt.BasicAux
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.CanonicalDiode
public import Anneal.Codec.Varint
public import Anneal.MirWp.Core
public import Anneal.StepBound.Core
public import Anneal.StepBound.V2Loop

public section

/-!
# Piecewise-Linear Rope / Byte-Chunk Cursor Algebra (`Anneal.Codec.CordChunks`)

Zero-TCB, Pass-1-pure (`prelude` + locked `Init.*` only, `0` `._unsafe_rec`,
`0` `_sparseCasesOn`, `0` `sorryAx`, axioms `⊆ [propext]`) scatter-gather
byte-chunk view and normalized cursor algebra:

1. **Chunk Views (`CordView`, `flattenBytes`, `totalLen`, `nonEmptyChunks`,
   `tryFlat`):** Structural flatten proved equal to `List.flatten`, length
   additivity, empty-chunk normalization, and single-chunk fast-path
   characterization (`tryFlat`).
2. **Normalized Cursors (`Cursor`, `Cursor.Wf`):** Canonical cursor state
   `(cord, chunkIdx, remChunks, inChunkOff, pos)` with uniqueness theorem
   (`Cursor.Wf.eq_of_pos_eq`): every flat byte offset `pos ≤ totalLen cord`
   has a unique canonical cursor.
3. **Chunk-Boundary Operations (`available`, `peek`, `copyTo`, `skip`, `seek`,
   `retract`, `peekByte`, `nextByte`):** Exact flat-buffer simulation
   (`remainingBytes_eq_flat_drop`, `copyTo_eq_flat_slice`,
   `peek_eq_flat_slice`, `skip_pos`, `seek_pos`, `retract_pos`), plus exact
   `retract_skip_inverse` and `skip_retract_inverse`.
4. **Chunked-Equals-Flat Parsing (`parseChunked_eq_parseFlat`,
   `decodeVarint32Cursor_eq_flat`, `decodeVarint64Cursor_eq_flat`):**
   Both generic `PrefixCodec` parsing over `Cursor` and zero-flatten
   byte-by-byte streaming LEB128 varint decoding agree identically with
   flat-buffer parsing on `flattenBytes c`.
5. **Step-Bound Termination Bridge (`Anneal.StepBound.V2Loop`):**
   Direct bridges to `v2_loop_byte_credit` and `v2_loop_byte_credit_strict`
   for normalized cursor loops (`K * totalLen c + C`), `skip`/`retract`
   net-progress loops, and raw chunk-list loops with empty-chunk skipping
   (`K * (totalLen c + c.length) + C`, or `K * (2 * totalLen c) + C` on
   `nonEmptyChunks c`).
-/

namespace Anneal.Codec.CordChunks

open Trusted.MirAst Trusted.MirSemantics
open Anneal.InitLemmas
open Anneal.CanonicalDiode
open Anneal.Codec.Varint
open Anneal.MirWp
open Anneal.StepBound

/-! ## Part I: Foundation List & Arithmetic Helpers -/

/-- Total `Nat` minimum defined via `Nat.ble` (`0` `._unsafe_rec`). -/
@[expose] def natMin (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => a
  | false => b

theorem natMin_of_le {a b : Nat} (h : a ≤ b) : natMin a b = a := by
  dsimp only [natMin]
  rw [(nat_ble_iff a b).mpr h]

theorem natMin_of_ge {a b : Nat} (h : b ≤ a) : natMin a b = b := by
  dsimp only [natMin]
  cases hB : Nat.ble a b with
  | false => rfl
  | true => exact Nat.le_antisymm ((nat_ble_iff a b).mp hB) h

theorem natMin_le_right (a b : Nat) : natMin a b ≤ b := by
  dsimp only [natMin]
  cases hB : Nat.ble a b with
  | true => exact (nat_ble_iff a b).mp hB
  | false => exact Nat.le_refl b

theorem natMin_le_left (a b : Nat) : natMin a b ≤ a := by
  dsimp only [natMin]
  cases hB : Nat.ble a b with
  | true => exact Nat.le_refl a
  | false => exact Nat.le_of_lt ((nat_ble_false_iff a b).mp hB)

private theorem take_append_drop_list {α : Type} :
    ∀ (n : Nat) (xs : List α), xs.take n ++ xs.drop n = xs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (List.cons x) (take_append_drop_list n xs)

private theorem length_drop_list {α : Type} :
    ∀ (n : Nat) (xs : List α), (xs.drop n).length = xs.length - n
  | 0, xs => (Nat.sub_zero xs.length).symm
  | n + 1, [] => by
    rw [List.drop_nil, List.length_nil]
    exact (Nat.zero_sub (n + 1)).symm
  | n + 1, _ :: xs => by
    rw [List.drop_succ_cons, List.length_cons, length_drop_list n xs]
    exact (Nat.succ_sub_succ_eq_sub xs.length n).symm

private theorem length_take_of_le_list {α : Type} :
    ∀ (n : Nat) (xs : List α), n ≤ xs.length → (xs.take n).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => nomatch h
  | n + 1, _ :: xs, h =>
    congrArg Nat.succ (length_take_of_le_list n xs (Nat.le_of_succ_le_succ h))

private theorem drop_drop_list {α : Type} :
    ∀ (m n : Nat) (xs : List α), (xs.drop m).drop n = xs.drop (m + n)
  | 0, n, xs => by rw [List.drop_zero, Nat.zero_add]
  | m + 1, n, [] => by rw [List.drop_nil, List.drop_nil, List.drop_nil]
  | m + 1, n, _ :: xs => by
    rw [List.drop_succ_cons, Nat.succ_add, List.drop_succ_cons]
    exact drop_drop_list m n xs

private theorem drop_append_of_le_list {α : Type} :
    ∀ (n : Nat) (xs ys : List α),
      n ≤ xs.length → (xs ++ ys).drop n = xs.drop n ++ ys
  | 0, _, _, _ => rfl
  | _ + 1, [], _, h => nomatch h
  | n + 1, _ :: xs, ys, h =>
    drop_append_of_le_list n xs ys (Nat.le_of_succ_le_succ h)

private theorem drop_append_of_ge_list {α : Type} :
    ∀ (n : Nat) (xs ys : List α),
      xs.length ≤ n → (xs ++ ys).drop n = ys.drop (n - xs.length)
  | n, [], ys, _ => by rw [List.nil_append, List.length_nil, Nat.sub_zero]
  | 0, _ :: _, _, h => nomatch h
  | n + 1, _ :: xs, ys, h => by
    rw [List.cons_append, List.drop_succ_cons, List.length_cons,
      Nat.succ_sub_succ_eq_sub]
    exact drop_append_of_ge_list n xs ys (Nat.le_of_succ_le_succ h)

private theorem take_append_of_le_list {α : Type} :
    ∀ (n : Nat) (xs ys : List α),
      n ≤ xs.length → (xs ++ ys).take n = xs.take n
  | 0, _, _, _ => rfl
  | _ + 1, [], _, h => nomatch h
  | n + 1, x :: xs, ys, h =>
    congrArg (List.cons x)
      (take_append_of_le_list n xs ys (Nat.le_of_succ_le_succ h))

private theorem take_append_of_ge_list {α : Type} :
    ∀ (n : Nat) (xs ys : List α),
      xs.length ≤ n → (xs ++ ys).take n = xs ++ ys.take (n - xs.length)
  | n, [], ys, _ => by rw [List.nil_append, List.nil_append, List.length_nil, Nat.sub_zero]
  | 0, _ :: _, _, h => nomatch h
  | n + 1, x :: xs, ys, h => by
    rw [List.cons_append, List.take_succ_cons, List.cons_append, List.length_cons,
      Nat.succ_sub_succ_eq_sub]
    exact congrArg (List.cons x)
      (take_append_of_ge_list n xs ys (Nat.le_of_succ_le_succ h))

private theorem drop_succ_of_drop_cons {α : Type} :
    ∀ (idx : Nat) (xs : List α) (x : α) (rest : List α),
      xs.drop idx = x :: rest → xs.drop (idx + 1) = rest
  | 0, [], _, _, h => nomatch h
  | 0, _ :: _, _, _, h => by
    injection h
  | _ + 1, [], _, _, h => nomatch h
  | idx + 1, _ :: ys, x, rest, h => drop_succ_of_drop_cons idx ys x rest h

private theorem take_succ_of_drop_cons {α : Type} :
    ∀ (idx : Nat) (xs : List α) (x : α) (rest : List α),
      xs.drop idx = x :: rest → xs.take (idx + 1) = xs.take idx ++ [x]
  | 0, [], _, _, h => nomatch h
  | 0, _ :: _, _, _, h => by
    injection h with hX _
    rw [hX]
    rfl
  | _ + 1, [], _, _, h => nomatch h
  | idx + 1, y :: ys, x, rest, h => by
    rw [List.take_succ_cons, List.take_succ_cons, List.cons_append]
    exact congrArg (List.cons y) (take_succ_of_drop_cons idx ys x rest h)

private theorem drop_nil_implies_length_le {α : Type} :
    ∀ (idx : Nat) (xs : List α), xs.drop idx = [] → xs.length ≤ idx
  | 0, [], _ => Nat.le_refl 0
  | 0, _ :: _, h => nomatch h
  | idx + 1, [], _ => Nat.zero_le (idx + 1)
  | idx + 1, _ :: ys, h =>
    Nat.succ_le_succ (drop_nil_implies_length_le idx ys h)

private theorem drop_cons_implies_idx_lt {α : Type} :
    ∀ (idx : Nat) (xs : List α) (x : α) (rest : List α),
      xs.drop idx = x :: rest → idx < xs.length
  | 0, [], _, _, h => nomatch h
  | 0, _ :: _, _, _, _ => Nat.zero_lt_succ _
  | _ + 1, [], _, _, h => nomatch h
  | idx + 1, _ :: ys, x, rest, h =>
    Nat.succ_lt_succ (drop_cons_implies_idx_lt idx ys x rest h)

private theorem listNth_eq_drop_head_bytes :
    ∀ (idx : Nat) (xs : List UInt8),
      listNth xs idx = match xs.drop idx with | [] => none | b :: _ => some b
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: rest => listNth_eq_drop_head_bytes n rest

private theorem drop_of_lt_length_cons {α : Type} :
    ∀ (idx : Nat) (xs : List α),
      idx < xs.length → ∃ b tail, xs.drop idx = b :: tail
  | 0, [], h => nomatch h
  | 0, b :: tail, _ => ⟨b, tail, rfl⟩
  | _ + 1, [], h => nomatch h
  | n + 1, _ :: rest, h =>
    drop_of_lt_length_cons n rest (Nat.lt_of_succ_lt_succ h)

/-! ## Part II: `CordView`, `flattenBytes`, `totalLen`, and `tryFlat` -/

/-- A piecewise-linear scatter-gather byte buffer represented as a sequence of
contiguous byte chunks. -/
abbrev CordView := List (List UInt8)

/-- Flatten all byte chunks into a single contiguous byte list via
`List.foldr` (`0` `._unsafe_rec`). -/
@[expose] def flattenBytes (c : CordView) : List UInt8 :=
  List.foldr List.append [] c

theorem flattenBytes_nil : flattenBytes [] = [] := rfl

theorem flattenBytes_cons (ch : List UInt8) (rest : CordView) :
    flattenBytes (ch :: rest) = ch ++ flattenBytes rest := rfl

theorem flattenBytes_append :
    ∀ (c₁ c₂ : CordView),
      flattenBytes (c₁ ++ c₂) = flattenBytes c₁ ++ flattenBytes c₂
  | [], _ => rfl
  | ch :: rest, c₂ => by
    rw [List.cons_append, flattenBytes_cons, flattenBytes_cons,
      flattenBytes_append rest c₂, List.append_assoc]

theorem flattenBytes_eq_list_flatten :
    ∀ c : CordView, flattenBytes c = c.flatten
  | [] => rfl
  | ch :: rest => by
    rw [flattenBytes_cons, List.flatten_cons, flattenBytes_eq_list_flatten rest]

/-- Total byte length across all chunks in a `CordView`. -/
@[expose] def totalLen (c : CordView) : Nat :=
  List.foldr (fun ch acc => ch.length + acc) 0 c

theorem totalLen_nil : totalLen [] = 0 := rfl

theorem totalLen_cons (ch : List UInt8) (rest : CordView) :
    totalLen (ch :: rest) = ch.length + totalLen rest := rfl

theorem totalLen_append :
    ∀ (c₁ c₂ : CordView), totalLen (c₁ ++ c₂) = totalLen c₁ + totalLen c₂
  | [], c₂ => (Nat.zero_add (totalLen c₂)).symm
  | ch :: rest, c₂ => by
    rw [List.cons_append, totalLen_cons, totalLen_cons, totalLen_append rest c₂,
      Nat.add_assoc]

theorem totalLen_eq_flatten_length :
    ∀ c : CordView, totalLen c = (flattenBytes c).length
  | [] => rfl
  | ch :: rest => by
    rw [totalLen_cons, flattenBytes_cons, List.length_append,
      totalLen_eq_flatten_length rest]

private theorem totalLen_take_mono :
    ∀ (a b : Nat) (c : CordView), a ≤ b → totalLen (c.take a) ≤ totalLen (c.take b)
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, 0, _, h => nomatch h
  | _ + 1, _ + 1, [], _ => Nat.le_refl 0
  | a + 1, b + 1, ch :: rest, h => by
    rw [List.take_succ_cons, List.take_succ_cons, totalLen_cons, totalLen_cons]
    exact Nat.add_le_add_left
      (totalLen_take_mono a b rest (Nat.le_of_succ_le_succ h)) ch.length

/-- Remove zero-length chunks from a `CordView`, preserving `flattenBytes`. -/
@[expose] def nonEmptyChunks (c : CordView) : CordView :=
  List.foldr (fun ch acc => match ch with | [] => acc | _ :: _ => ch :: acc) [] c

theorem flattenBytes_nonEmptyChunks :
    ∀ c : CordView, flattenBytes (nonEmptyChunks c) = flattenBytes c
  | [] => rfl
  | [] :: rest => by
    change flattenBytes (nonEmptyChunks rest) = [] ++ flattenBytes rest
    rw [List.nil_append]
    exact flattenBytes_nonEmptyChunks rest
  | (b :: bs) :: rest => by
    change (b :: bs) ++ flattenBytes (nonEmptyChunks rest) =
      (b :: bs) ++ flattenBytes rest
    rw [flattenBytes_nonEmptyChunks rest]

theorem totalLen_nonEmptyChunks (c : CordView) :
    totalLen (nonEmptyChunks c) = totalLen c := by
  rw [totalLen_eq_flatten_length, flattenBytes_nonEmptyChunks,
    ← totalLen_eq_flatten_length]

/-- Every chunk in `nonEmptyChunks c` contributes at least one byte, so the
chunk count is bounded by `totalLen c`. -/
theorem nonEmptyChunks_length_le_totalLen :
    ∀ c : CordView, (nonEmptyChunks c).length ≤ totalLen c
  | [] => Nat.le_refl 0
  | [] :: rest => by
    change (nonEmptyChunks rest).length ≤ 0 + totalLen rest
    rw [Nat.zero_add]
    exact nonEmptyChunks_length_le_totalLen rest
  | (_ :: bs) :: rest => by
    change (nonEmptyChunks rest).length + 1 ≤ (bs.length + 1) + totalLen rest
    have ih := nonEmptyChunks_length_le_totalLen rest
    have hStep : (nonEmptyChunks rest).length + 1 ≤ totalLen rest + 1 :=
      Nat.succ_le_succ ih
    have hLe : totalLen rest + 1 ≤ (bs.length + 1) + totalLen rest := by
      rw [Nat.add_comm (bs.length + 1) (totalLen rest), ← Nat.add_assoc,
        Nat.add_comm (totalLen rest) bs.length, Nat.add_assoc]
      exact Nat.le_add_left (totalLen rest + 1) bs.length
    exact Nat.le_trans hStep hLe

/-- Contiguous fast-path view: succeeds iff the cord is empty or has a single
non-empty chunk, returning that exact contiguous byte slice. -/
@[expose] def tryFlat (c : CordView) : Option (List UInt8) :=
  match nonEmptyChunks c with
  | [] => some []
  | [ch] => some ch
  | _ :: _ :: _ => none

theorem tryFlat_eq_flattenBytes {c : CordView} {bs : List UInt8}
    (h : tryFlat c = some bs) : bs = flattenBytes c := by
  rw [← flattenBytes_nonEmptyChunks c]
  dsimp only [tryFlat] at h
  cases hNe : nonEmptyChunks c with
  | nil =>
    rw [hNe] at h
    injection h with hEq
    rw [← hEq]
    rfl
  | cons ch rest =>
    cases rest with
    | nil =>
      rw [hNe] at h
      injection h with hEq
      rw [← hEq, flattenBytes_cons, flattenBytes_nil, List.append_nil]
    | cons _ _ =>
      rw [hNe] at h
      nomatch h

theorem tryFlat_isSome_iff (c : CordView) :
    (tryFlat c).isSome = true ↔ (nonEmptyChunks c).length ≤ 1 := by
  dsimp only [tryFlat]
  cases nonEmptyChunks c with
  | nil =>
    exact ⟨fun _ => Nat.zero_le 1, fun _ => rfl⟩
  | cons _ rest =>
    cases rest with
    | nil =>
      exact ⟨fun _ => Nat.le_refl 1, fun _ => rfl⟩
    | cons _ tl =>
      constructor
      · intro h; nomatch h
      · intro h
        have hFalse : ¬ (2 ≤ 1) := by decide
        have h2 : 2 ≤ tl.length + 2 :=
          Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le tl.length))
        exact False.elim (hFalse (Nat.le_trans h2 h))

theorem tryFlat_nil : tryFlat [] = some [] := rfl

theorem tryFlat_singleton (ch : List UInt8) : tryFlat [ch] = some ch := by
  cases ch with
  | nil => rfl
  | cons _ _ => rfl

/-! ## Part III: Normalized Cursor Representation & Canonical Uniqueness -/

/-- Normalized byte cursor over a `CordView`, tracking the underlying chunks,
current chunk index, remaining chunk tail, byte offset within the current
chunk, and global flat byte position. -/
structure Cursor where
  cord : CordView
  chunkIdx : Nat
  remChunks : CordView
  inChunkOff : Nat
  pos : Nat

/-- Canonical normalized invariant for a `Cursor`:
1. `remChunks = cord.drop chunkIdx`,
2. `pos = totalLen (cord.take chunkIdx) + inChunkOff`,
3. Either EOF (`remChunks = [] ∧ chunkIdx = cord.length ∧ inChunkOff = 0`) or
   strictly inside a non-empty chunk (`remChunks = ch :: _` with
   `inChunkOff < ch.length`). -/
@[expose] def Cursor.Wf (cur : Cursor) : Prop :=
  cur.remChunks = cur.cord.drop cur.chunkIdx ∧
  cur.pos = totalLen (cur.cord.take cur.chunkIdx) + cur.inChunkOff ∧
  match cur.remChunks with
  | [] => cur.chunkIdx = cur.cord.length ∧ cur.inChunkOff = 0
  | ch :: _ => cur.inChunkOff < ch.length

theorem Cursor.Wf.pos_le_totalLen {cur : Cursor} (hWf : cur.Wf) :
    cur.pos ≤ totalLen cur.cord := by
  have hSplit : totalLen cur.cord =
      totalLen (cur.cord.take cur.chunkIdx) + totalLen cur.remChunks := by
    rw [hWf.1, ← totalLen_append, take_append_drop_list]
  rw [hSplit, hWf.2.1]
  have hNorm := hWf.2.2
  cases hRem : cur.remChunks with
  | nil =>
    rw [hRem] at hNorm
    rw [hNorm.2, totalLen_nil]
    exact Nat.le_refl _
  | cons ch rest =>
    rw [hRem] at hNorm
    rw [totalLen_cons]
    exact Nat.add_le_add_left
      (Nat.le_trans (Nat.le_of_lt hNorm) (Nat.le_add_right ch.length _)) _

/-- Canonical uniqueness: two well-formed cursors on the same `CordView` at
the same flat byte position `pos` are identical. -/
theorem Cursor.Wf.eq_of_pos_eq {c₁ c₂ : Cursor} (h₁ : c₁.Wf) (h₂ : c₂.Wf)
    (hCord : c₁.cord = c₂.cord) (hPos : c₁.pos = c₂.pos) : c₁ = c₂ := by
  cases c₁ with
  | mk cord₁ idx₁ rem₁ off₁ pos₁ =>
    cases c₂ with
    | mk cord₂ idx₂ rem₂ off₂ pos₂ =>
      dsimp only at hCord hPos
      subst hCord
      subst hPos
      dsimp only [Cursor.Wf] at h₁ h₂
      have hIdxEq : idx₁ = idx₂ := by
        cases Nat.lt_or_ge idx₁ idx₂ with
        | inl hLt =>
          cases hRem1 : rem₁ with
          | nil =>
            rw [hRem1] at h₁
            have hIdx2Le : idx₂ ≤ cord₁.length := by
              cases hRem2 : rem₂ with
              | nil =>
                rw [hRem2] at h₂
                exact Nat.le_of_eq h₂.2.2.1
              | cons ch2 rest2 =>
                rw [hRem2] at h₂
                exact Nat.le_of_lt
                  (drop_cons_implies_idx_lt idx₂ cord₁ ch2 rest2 h₂.1.symm)
            rw [h₁.2.2.1] at hLt
            exact False.elim (Nat.not_lt_of_ge hIdx2Le hLt)
          | cons ch1 rest1 =>
            rw [hRem1] at h₁
            have hTakeSucc : cord₁.take (idx₁ + 1) = cord₁.take idx₁ ++ [ch1] :=
              take_succ_of_drop_cons idx₁ cord₁ ch1 rest1 h₁.1.symm
            have hLenSucc : totalLen (cord₁.take (idx₁ + 1)) =
                totalLen (cord₁.take idx₁) + ch1.length := by
              rw [hTakeSucc, totalLen_append, totalLen_cons, totalLen_nil,
                Nat.add_zero]
            have hPosLt : pos₁ < totalLen (cord₁.take (idx₁ + 1)) := by
              rw [h₁.2.1, hLenSucc]
              exact Nat.add_lt_add_left h₁.2.2 _
            have hLe2 : totalLen (cord₁.take (idx₁ + 1)) ≤ pos₁ := by
              rw [h₂.2.1]
              exact Nat.le_trans (totalLen_take_mono (idx₁ + 1) idx₂ cord₁ hLt)
                (Nat.le_add_right _ off₂)
            exact False.elim (Nat.not_lt_of_ge hLe2 hPosLt)
        | inr hGe =>
          cases Nat.eq_or_lt_of_le hGe with
          | inl hEq => exact hEq.symm
          | inr hGt =>
            cases hRem2 : rem₂ with
            | nil =>
              rw [hRem2] at h₂
              have hIdx1Le : idx₁ ≤ cord₁.length := by
                cases hRem1 : rem₁ with
                | nil =>
                  rw [hRem1] at h₁
                  exact Nat.le_of_eq h₁.2.2.1
                | cons ch1 rest1 =>
                  rw [hRem1] at h₁
                  exact Nat.le_of_lt
                    (drop_cons_implies_idx_lt idx₁ cord₁ ch1 rest1 h₁.1.symm)
              rw [h₂.2.2.1] at hGt
              exact False.elim (Nat.not_lt_of_ge hIdx1Le hGt)
            | cons ch2 rest2 =>
              rw [hRem2] at h₂
              have hTakeSucc :
                  cord₁.take (idx₂ + 1) = cord₁.take idx₂ ++ [ch2] :=
                take_succ_of_drop_cons idx₂ cord₁ ch2 rest2 h₂.1.symm
              have hLenSucc : totalLen (cord₁.take (idx₂ + 1)) =
                  totalLen (cord₁.take idx₂) + ch2.length := by
                rw [hTakeSucc, totalLen_append, totalLen_cons, totalLen_nil,
                  Nat.add_zero]
              have hPosLt : pos₁ < totalLen (cord₁.take (idx₂ + 1)) := by
                rw [h₂.2.1, hLenSucc]
                exact Nat.add_lt_add_left h₂.2.2 _
              have hLe1 : totalLen (cord₁.take (idx₂ + 1)) ≤ pos₁ := by
                rw [h₁.2.1]
                exact Nat.le_trans
                  (totalLen_take_mono (idx₂ + 1) idx₁ cord₁ hGt)
                  (Nat.le_add_right _ off₁)
              exact False.elim (Nat.not_lt_of_ge hLe1 hPosLt)
      subst hIdxEq
      have hRemEq : rem₁ = rem₂ := h₁.1.trans h₂.1.symm
      subst hRemEq
      have hOffEq : off₁ = off₂ := by
        have hSum : totalLen (cord₁.take idx₁) + off₁ =
            totalLen (cord₁.take idx₁) + off₂ := h₁.2.1.symm.trans h₂.2.1
        exact Nat.add_left_cancel hSum
      subst hOffEq
      rfl

/-! ## Part IV: Remaining Bytes, `available`, `peek`, `copyTo`, `skip`, `seek`,
and `retract` -/

/-- Remaining unread bytes from `cur` to the end of `cur.cord`. -/
@[expose] def Cursor.remainingBytes (cur : Cursor) : List UInt8 :=
  match cur.remChunks with
  | [] => []
  | ch :: rest => ch.drop cur.inChunkOff ++ flattenBytes rest

/-- Number of remaining unread bytes from `cur`. -/
@[expose] def Cursor.available (cur : Cursor) : Nat :=
  match cur.remChunks with
  | [] => 0
  | ch :: rest => (ch.length - cur.inChunkOff) + totalLen rest

/-- Flat-buffer simulation for `remainingBytes`: reading from `cur` sees
exactly `(flattenBytes cur.cord).drop cur.pos`. -/
theorem Cursor.remainingBytes_eq_flat_drop {cur : Cursor} (hWf : cur.Wf) :
    cur.remainingBytes = (flattenBytes cur.cord).drop cur.pos := by
  have hFlat : flattenBytes cur.cord =
      flattenBytes (cur.cord.take cur.chunkIdx) ++ flattenBytes cur.remChunks := by
    rw [hWf.1, ← flattenBytes_append, take_append_drop_list]
  have hPrefixLen : (flattenBytes (cur.cord.take cur.chunkIdx)).length =
      totalLen (cur.cord.take cur.chunkIdx) :=
    (totalLen_eq_flatten_length _).symm
  rw [hFlat, hWf.2.1, ← hPrefixLen,
    drop_append_of_ge_list _ _ _ (Nat.le_add_right _ cur.inChunkOff),
    nat_add_sub_cancel_left]
  dsimp only [Cursor.remainingBytes]
  have hNorm := hWf.2.2
  cases hRem : cur.remChunks with
  | nil =>
    rw [hRem] at hNorm
    rw [hNorm.2, flattenBytes_nil, List.drop_zero]
  | cons ch rest =>
    rw [hRem] at hNorm
    rw [flattenBytes_cons, drop_append_of_le_list _ _ _ (Nat.le_of_lt hNorm)]

theorem Cursor.available_eq_remainingBytes_length (cur : Cursor) :
    cur.available = cur.remainingBytes.length := by
  dsimp only [Cursor.available, Cursor.remainingBytes]
  cases cur.remChunks with
  | nil => rfl
  | cons ch rest =>
    dsimp only
    rw [List.length_append, length_drop_list, totalLen_eq_flatten_length]

theorem Cursor.available_eq_flat_sub {cur : Cursor} (hWf : cur.Wf) :
    cur.available = (flattenBytes cur.cord).length - cur.pos := by
  rw [cur.available_eq_remainingBytes_length, cur.remainingBytes_eq_flat_drop hWf,
    length_drop_list]

theorem Cursor.available_eq_totalLen_sub {cur : Cursor} (hWf : cur.Wf) :
    cur.available = totalLen cur.cord - cur.pos := by
  rw [cur.available_eq_flat_sub hWf, totalLen_eq_flatten_length]

/-- Structural chunk-walking prefix copy across arbitrary chunk boundaries
(defined via `List.foldr` for `0` `._unsafe_rec`). -/
@[expose] def takeFromChunks (chunks : CordView) (n : Nat) : List UInt8 :=
  List.foldr
    (fun ch ih rem =>
      match Nat.ble rem ch.length with
      | true => ch.take rem
      | false => ch ++ ih (rem - ch.length))
    (fun _ => [])
    chunks n

theorem takeFromChunks_eq_flat_take :
    ∀ (chunks : CordView) (n : Nat),
      takeFromChunks chunks n = (flattenBytes chunks).take n
  | [], n => by
    change [] = ([] : List UInt8).take n
    rw [List.take_nil]
  | ch :: rest, n => by
    change (match Nat.ble n ch.length with
      | true => ch.take n
      | false => ch ++ takeFromChunks rest (n - ch.length)) =
      (ch ++ flattenBytes rest).take n
    cases hLe : Nat.ble n ch.length with
    | true =>
      exact (take_append_of_le_list n ch (flattenBytes rest)
        ((nat_ble_iff n ch.length).mp hLe)).symm
    | false =>
      have hGe : ch.length ≤ n := Nat.le_of_lt ((nat_ble_false_iff n ch.length).mp hLe)
      rw [takeFromChunks_eq_flat_take rest (n - ch.length),
        take_append_of_ge_list n ch (flattenBytes rest) hGe]

/-- Copy up to `n` bytes starting at `cur`, taking a direct slice when `n` fits
in the current chunk and spanning chunk boundaries otherwise. -/
@[expose] def Cursor.copyTo (cur : Cursor) (n : Nat) : List UInt8 :=
  match cur.remChunks with
  | [] => []
  | ch :: rest =>
    let avail := ch.length - cur.inChunkOff
    match Nat.ble n avail with
    | true => (ch.drop cur.inChunkOff).take n
    | false => ch.drop cur.inChunkOff ++ takeFromChunks rest (n - avail)

/-- Return the next up-to-`n` bytes from `cur` without advancing: contiguous
slice when within the current chunk, copied prefix across chunk boundaries. -/
@[expose] def Cursor.peek (cur : Cursor) (n : Nat) : List UInt8 :=
  cur.copyTo n

theorem Cursor.copyTo_eq_flat_slice {cur : Cursor} (hWf : cur.Wf) (n : Nat) :
    cur.copyTo n = ((flattenBytes cur.cord).drop cur.pos).take n := by
  rw [← cur.remainingBytes_eq_flat_drop hWf]
  dsimp only [Cursor.copyTo, Cursor.remainingBytes]
  cases cur.remChunks with
  | nil =>
    rw [List.take_nil]
  | cons ch rest =>
    dsimp only
    have hDropLen : (ch.drop cur.inChunkOff).length = ch.length - cur.inChunkOff :=
      length_drop_list cur.inChunkOff ch
    cases hLe : Nat.ble n (ch.length - cur.inChunkOff) with
    | true =>
      have hNLe : n ≤ (ch.drop cur.inChunkOff).length := by
        rw [hDropLen]
        exact (nat_ble_iff _ _).mp hLe
      exact (take_append_of_le_list n (ch.drop cur.inChunkOff)
        (flattenBytes rest) hNLe).symm
    | false =>
      have hNGe : (ch.drop cur.inChunkOff).length ≤ n := by
        rw [hDropLen]
        exact Nat.le_of_lt ((nat_ble_false_iff _ _).mp hLe)
      rw [takeFromChunks_eq_flat_take,
        take_append_of_ge_list n (ch.drop cur.inChunkOff)
          (flattenBytes rest) hNGe, hDropLen]

theorem Cursor.peek_eq_flat_slice {cur : Cursor} (hWf : cur.Wf) (n : Nat) :
    cur.peek n = ((flattenBytes cur.cord).drop cur.pos).take n :=
  cur.copyTo_eq_flat_slice hWf n

theorem Cursor.copyTo_length_of_le {cur : Cursor} (hWf : cur.Wf) {n : Nat}
    (hLe : n ≤ cur.available) : (cur.copyTo n).length = n := by
  rw [cur.copyTo_eq_flat_slice hWf n]
  apply length_take_of_le_list
  rw [length_drop_list, ← cur.available_eq_flat_sub hWf]
  exact hLe

/-- Helper pairing a chunk tail with its `List.foldr` cursor stepper (`0`
`._unsafe_rec`). -/
@[expose] def advanceChunksPair (chunks : CordView) :
    CordView × (Nat → Nat → Nat × CordView × Nat) :=
  List.foldr
    (fun ch p =>
      (ch :: p.1, fun i r =>
        match Nat.blt r ch.length with
        | true => (i, ch :: p.1, r)
        | false => p.2 (i + 1) (r - ch.length)))
    ([], fun i _ => (i, [], 0))
    chunks

/-- Structural chunk-walking advance: starting at `(idx, chunks)` with `rem`
bytes to skip, returns the canonical `(chunkIdx', remChunks', inChunkOff')`
(or EOF `(idx + chunks.length, [], 0)` when `rem ≥ totalLen chunks`). -/
@[expose] def advanceChunks (chunks : CordView) (idx rem : Nat) :
    Nat × CordView × Nat :=
  (advanceChunksPair chunks).2 idx rem

private theorem advanceChunksPair_fst :
    ∀ chunks : CordView, (advanceChunksPair chunks).1 = chunks
  | [] => rfl
  | ch :: rest => congrArg (List.cons ch) (advanceChunksPair_fst rest)

theorem advanceChunks_cons (ch : List UInt8) (rest : CordView) (i r : Nat) :
    advanceChunks (ch :: rest) i r =
      match Nat.blt r ch.length with
      | true => (i, ch :: rest, r)
      | false => advanceChunks rest (i + 1) (r - ch.length) := by
  change (match Nat.blt r ch.length with
    | true => (i, ch :: (advanceChunksPair rest).1, r)
    | false => advanceChunks rest (i + 1) (r - ch.length)) = _
  rw [advanceChunksPair_fst rest]

private theorem advanceChunks_spec (cord : CordView) :
    ∀ (chunks : CordView) (idx rem : Nat),
      idx ≤ cord.length →
      chunks = cord.drop idx →
      let res := advanceChunks chunks idx rem
      res.2.1 = cord.drop res.1 ∧
      totalLen (cord.take res.1) + res.2.2 =
        natMin (totalLen (cord.take idx) + rem) (totalLen cord) ∧
      match res.2.1 with
      | [] => res.1 = cord.length ∧ res.2.2 = 0
      | ch :: _ => res.2.2 < ch.length
  | [], idx, rem, hIdxLe, hDrop => by
    dsimp only [advanceChunks, advanceChunksPair, List.foldr]
    have hLenLe : cord.length ≤ idx := drop_nil_implies_length_le idx cord hDrop.symm
    have hIdxEq : idx = cord.length := Nat.le_antisymm hIdxLe hLenLe
    have hTakeAll : cord.take idx = cord := by
      have h1 := take_append_drop_list idx cord
      rw [← hDrop, List.append_nil] at h1
      exact h1
    refine ⟨hDrop, ?_, ⟨hIdxEq, rfl⟩⟩
    rw [hTakeAll, Nat.add_zero,
      natMin_of_ge (Nat.le_add_right (totalLen cord) rem)]
  | ch :: rest, idx, rem, _, hDrop => by
    dsimp only
    rw [advanceChunks_cons]
    cases hLt : Nat.blt rem ch.length with
    | true =>
      dsimp only
      have hRemLt : rem < ch.length := (nat_blt_iff rem ch.length).mp hLt
      have hSplit : totalLen cord =
          totalLen (cord.take idx) + (ch.length + totalLen rest) := by
        rw [← totalLen_cons ch rest, hDrop, ← totalLen_append,
          take_append_drop_list]
      have hPosLe : totalLen (cord.take idx) + rem ≤ totalLen cord := by
        rw [hSplit]
        exact Nat.add_le_add_left
          (Nat.le_trans (Nat.le_of_lt hRemLt) (Nat.le_add_right ch.length _)) _
      exact ⟨hDrop, (natMin_of_le hPosLe).symm, hRemLt⟩
    | false =>
      dsimp only
      have hGe : ch.length ≤ rem := (nat_blt_false_iff rem ch.length).mp hLt
      have hIdxLt : idx < cord.length :=
        drop_cons_implies_idx_lt idx cord ch rest hDrop.symm
      have hDropSucc : rest = cord.drop (idx + 1) :=
        (drop_succ_of_drop_cons idx cord ch rest hDrop.symm).symm
      have hTakeSucc : cord.take (idx + 1) = cord.take idx ++ [ch] :=
        take_succ_of_drop_cons idx cord ch rest hDrop.symm
      have hLenSucc : totalLen (cord.take (idx + 1)) =
          totalLen (cord.take idx) + ch.length := by
        rw [hTakeSucc, totalLen_append, totalLen_cons, totalLen_nil, Nat.add_zero]
      have hSumEq : totalLen (cord.take (idx + 1)) + (rem - ch.length) =
          totalLen (cord.take idx) + rem := by
        rw [hLenSucc, Nat.add_assoc, Nat.add_comm ch.length (rem - ch.length),
          nat_sub_add_cancel hGe]
      have ih := advanceChunks_spec cord rest (idx + 1) (rem - ch.length)
        hIdxLt hDropSucc
      rw [hSumEq] at ih
      exact ih

/-- Position a canonical cursor at flat byte offset `targetPos` (clamped at
`totalLen cord`) within `cord`. -/
@[expose] def Cursor.seekCord (cord : CordView) (targetPos : Nat) : Cursor :=
  let res := advanceChunks cord 0 targetPos
  ⟨cord, res.1, res.2.1, res.2.2, natMin targetPos (totalLen cord)⟩

/-- Initialize a canonical cursor at byte offset `0` of `cord` (automatically
skipping any leading empty chunks). -/
@[expose] def Cursor.ofCord (cord : CordView) : Cursor :=
  Cursor.seekCord cord 0

/-- Reposition an existing cursor to flat byte offset `targetPos` (clamped at
`totalLen cur.cord`). -/
@[expose] def Cursor.seek (cur : Cursor) (targetPos : Nat) : Cursor :=
  Cursor.seekCord cur.cord targetPos

theorem Cursor.seekCord_wf (cord : CordView) (targetPos : Nat) :
    (Cursor.seekCord cord targetPos).Wf := by
  have hSpec := advanceChunks_spec cord cord 0 targetPos (Nat.zero_le _) rfl
  dsimp only [Cursor.seekCord, Cursor.Wf]
  have hZero : totalLen (cord.take 0) + targetPos = targetPos := by
    rw [List.take_zero, totalLen_nil, Nat.zero_add]
  rw [hZero] at hSpec
  exact ⟨hSpec.1, hSpec.2.1.symm, hSpec.2.2⟩

theorem Cursor.seekCord_pos (cord : CordView) (targetPos : Nat) :
    (Cursor.seekCord cord targetPos).pos = natMin targetPos (totalLen cord) :=
  rfl

theorem Cursor.seekCord_pos_of_le (cord : CordView) {targetPos : Nat}
    (h : targetPos ≤ totalLen cord) :
    (Cursor.seekCord cord targetPos).pos = targetPos :=
  natMin_of_le h

theorem Cursor.ofCord_wf (cord : CordView) : (Cursor.ofCord cord).Wf :=
  Cursor.seekCord_wf cord 0

theorem Cursor.ofCord_cord (cord : CordView) : (Cursor.ofCord cord).cord = cord :=
  rfl

theorem Cursor.ofCord_pos (cord : CordView) : (Cursor.ofCord cord).pos = 0 :=
  natMin_of_le (Nat.zero_le (totalLen cord))

theorem Cursor.ofCord_remainingBytes (cord : CordView) :
    (Cursor.ofCord cord).remainingBytes = flattenBytes cord := by
  rw [(Cursor.ofCord cord).remainingBytes_eq_flat_drop (Cursor.ofCord_wf cord),
    Cursor.ofCord_pos cord, Cursor.ofCord_cord cord, List.drop_zero]

theorem Cursor.ofCord_available (cord : CordView) :
    (Cursor.ofCord cord).available = totalLen cord := by
  rw [(Cursor.ofCord cord).available_eq_totalLen_sub (Cursor.ofCord_wf cord),
    Cursor.ofCord_pos cord, Cursor.ofCord_cord cord, Nat.sub_zero]

theorem Cursor.seek_wf (cur : Cursor) (targetPos : Nat) :
    (cur.seek targetPos).Wf :=
  Cursor.seekCord_wf cur.cord targetPos

theorem Cursor.seek_pos (cur : Cursor) (targetPos : Nat) :
    (cur.seek targetPos).pos = natMin targetPos (totalLen cur.cord) :=
  rfl

/-- Advance `cur` forward by `n` bytes incrementally across chunk boundaries
(clamping at EOF `totalLen cur.cord`). -/
@[expose] def Cursor.skip (cur : Cursor) (n : Nat) : Cursor :=
  let res := advanceChunks cur.remChunks cur.chunkIdx (cur.inChunkOff + n)
  ⟨cur.cord, res.1, res.2.1, res.2.2, natMin (cur.pos + n) (totalLen cur.cord)⟩

theorem Cursor.skip_cord (cur : Cursor) (n : Nat) :
    (cur.skip n).cord = cur.cord := rfl

theorem Cursor.skip_wf {cur : Cursor} (hWf : cur.Wf) (n : Nat) :
    (cur.skip n).Wf := by
  have hIdxLe : cur.chunkIdx ≤ cur.cord.length := by
    have hNorm := hWf.2.2
    have hDrop := hWf.1
    cases hRem : cur.remChunks with
    | nil =>
      rw [hRem] at hNorm
      exact Nat.le_of_eq hNorm.1
    | cons ch rest =>
      rw [hRem] at hDrop
      exact Nat.le_of_lt
        (drop_cons_implies_idx_lt cur.chunkIdx cur.cord ch rest hDrop.symm)
  have hSpec := advanceChunks_spec cur.cord cur.remChunks cur.chunkIdx
    (cur.inChunkOff + n) hIdxLe hWf.1
  have hPosAdd : totalLen (cur.cord.take cur.chunkIdx) + (cur.inChunkOff + n) =
      cur.pos + n := by
    rw [hWf.2.1, Nat.add_assoc]
  rw [hPosAdd] at hSpec
  dsimp only [Cursor.skip, Cursor.Wf]
  exact ⟨hSpec.1, hSpec.2.1.symm, hSpec.2.2⟩

theorem Cursor.skip_pos (cur : Cursor) (n : Nat) :
    (cur.skip n).pos = natMin (cur.pos + n) (totalLen cur.cord) := rfl

theorem Cursor.skip_pos_of_le {cur : Cursor} (hWf : cur.Wf) {n : Nat}
    (h : n ≤ cur.available) : (cur.skip n).pos = cur.pos + n := by
  rw [cur.available_eq_totalLen_sub hWf] at h
  have hLe : cur.pos + n ≤ totalLen cur.cord := by
    have h1 := Nat.add_le_add_left h cur.pos
    rw [Nat.add_comm cur.pos (totalLen cur.cord - cur.pos),
      nat_sub_add_cancel hWf.pos_le_totalLen] at h1
    exact h1
  exact natMin_of_le hLe

theorem Cursor.skip_eq_seek {cur : Cursor} (hWf : cur.Wf) (n : Nat) :
    cur.skip n = cur.seek (cur.pos + n) :=
  Cursor.Wf.eq_of_pos_eq (cur.skip_wf hWf n) (cur.seek_wf (cur.pos + n)) rfl rfl

theorem Cursor.skip_remainingBytes {cur : Cursor} (hWf : cur.Wf) (n : Nat) :
    (cur.skip n).remainingBytes =
      ((flattenBytes cur.cord).drop cur.pos).drop n := by
  rw [(cur.skip n).remainingBytes_eq_flat_drop (cur.skip_wf hWf n),
    cur.skip_cord n, drop_drop_list, cur.skip_pos]
  cases Nat.lt_or_ge (cur.pos + n) (totalLen cur.cord) with
  | inl hLt =>
    rw [natMin_of_le (Nat.le_of_lt hLt)]
  | inr hGe =>
    rw [natMin_of_ge hGe]
    have hLen : (flattenBytes cur.cord).length = totalLen cur.cord :=
      (totalLen_eq_flatten_length cur.cord).symm
    have h1 : ((flattenBytes cur.cord).drop (totalLen cur.cord)).length = 0 := by
      rw [length_drop_list, hLen, Nat.sub_self]
    have h2 : ((flattenBytes cur.cord).drop (cur.pos + n)).length = 0 := by
      rw [length_drop_list, hLen, Nat.sub_eq_zero_of_le hGe]
    cases hD1 : (flattenBytes cur.cord).drop (totalLen cur.cord) with
    | cons _ _ => rw [hD1] at h1; nomatch h1
    | nil =>
      cases hD2 : (flattenBytes cur.cord).drop (cur.pos + n) with
      | nil => rfl
      | cons _ _ => rw [hD2] at h2; nomatch h2

theorem Cursor.skip_available_of_le {cur : Cursor} (hWf : cur.Wf) {n : Nat}
    (h : n ≤ cur.available) : (cur.skip n).available = cur.available - n := by
  rw [(cur.skip n).available_eq_totalLen_sub (cur.skip_wf hWf n),
    cur.skip_cord n, cur.skip_pos_of_le hWf h,
    cur.available_eq_totalLen_sub hWf, Nat.sub_sub]

/-- Move `cur` backward by `k` bytes; valid iff `k ≤ cur.pos`. Uses an `O(1)`
in-chunk fast path when `k ≤ cur.inChunkOff`. -/
@[expose] def Cursor.retract (cur : Cursor) (k : Nat) : Option Cursor :=
  match Nat.ble k cur.pos with
  | false => none
  | true =>
    match Nat.ble k cur.inChunkOff with
    | true =>
      some ⟨cur.cord, cur.chunkIdx, cur.remChunks,
        cur.inChunkOff - k, cur.pos - k⟩
    | false =>
      some (Cursor.seekCord cur.cord (cur.pos - k))

theorem Cursor.retract_none_of_gt {cur : Cursor} {k : Nat} (h : cur.pos < k) :
    cur.retract k = none := by
  dsimp only [Cursor.retract]
  rw [(nat_ble_false_iff k cur.pos).mpr h]

theorem Cursor.retract_isSome_iff (cur : Cursor) (k : Nat) :
    (cur.retract k).isSome = true ↔ k ≤ cur.pos := by
  dsimp only [Cursor.retract]
  cases hLe : Nat.ble k cur.pos with
  | false =>
    constructor
    · intro h; nomatch h
    · intro h; exact False.elim (Nat.not_lt_of_ge h ((nat_ble_false_iff k cur.pos).mp hLe))
  | true =>
    constructor
    · intro _; exact (nat_ble_iff k cur.pos).mp hLe
    · intro _; cases Nat.ble k cur.inChunkOff <;> rfl

theorem Cursor.retract_spec {cur : Cursor} (hWf : cur.Wf) {k : Nat}
    (hLe : k ≤ cur.pos) :
    ∃ cur', cur.retract k = some cur' ∧
      cur'.Wf ∧ cur'.cord = cur.cord ∧ cur'.pos = cur.pos - k := by
  dsimp only [Cursor.retract]
  rw [(nat_ble_iff k cur.pos).mpr hLe]
  cases hIn : Nat.ble k cur.inChunkOff with
  | true =>
    have hKIn : k ≤ cur.inChunkOff := (nat_ble_iff k cur.inChunkOff).mp hIn
    refine ⟨⟨cur.cord, cur.chunkIdx, cur.remChunks,
      cur.inChunkOff - k, cur.pos - k⟩, rfl, ?_, rfl, rfl⟩
    dsimp only [Cursor.Wf]
    refine ⟨hWf.1, ?_, ?_⟩
    · rw [hWf.2.1, Nat.add_sub_assoc hKIn]
    · have hNorm := hWf.2.2
      cases hRem : cur.remChunks with
      | nil =>
        rw [hRem] at hNorm
        rw [hNorm.2]
        exact ⟨hNorm.1, Nat.zero_sub k⟩
      | cons ch _ =>
        rw [hRem] at hNorm
        exact Nat.lt_of_le_of_lt (Nat.sub_le cur.inChunkOff k) hNorm
  | false =>
    refine ⟨Cursor.seekCord cur.cord (cur.pos - k), rfl,
      Cursor.seekCord_wf cur.cord (cur.pos - k), rfl, ?_⟩
    exact Cursor.seekCord_pos_of_le cur.cord
      (Nat.le_trans (Nat.sub_le cur.pos k) hWf.pos_le_totalLen)

/-- Exact inverse law: skipping `n ≤ cur.available` bytes and retracting `n`
bytes recovers the exact original canonical `Cursor`. -/
theorem Cursor.retract_skip_inverse {cur : Cursor} (hWf : cur.Wf) {n : Nat}
    (h : n ≤ cur.available) : (cur.skip n).retract n = some cur := by
  have hSkipWf := cur.skip_wf hWf n
  have hSkipPos := cur.skip_pos_of_le hWf h
  have hNLe : n ≤ (cur.skip n).pos := by
    rw [hSkipPos]
    exact Nat.le_add_left n cur.pos
  cases Cursor.retract_spec hSkipWf hNLe with
  | intro cur' hSpec =>
    rw [hSpec.1]
    have hPosEq : cur'.pos = cur.pos := by
      rw [hSpec.2.2.2, hSkipPos, Nat.add_sub_cancel]
    exact congrArg some
      (Cursor.Wf.eq_of_pos_eq hSpec.2.1 hWf hSpec.2.2.1 hPosEq)

/-- Exact symmetric inverse law: retracting `k` bytes and then skipping `k`
bytes recovers the exact original canonical `Cursor`. -/
theorem Cursor.skip_retract_inverse {cur cur' : Cursor} (hWf : cur.Wf)
    {k : Nat} (hRet : cur.retract k = some cur') : cur'.skip k = cur := by
  have hKLe : k ≤ cur.pos := (cur.retract_isSome_iff k).mp (by rw [hRet]; rfl)
  cases Cursor.retract_spec hWf hKLe with
  | intro c'' hSpec =>
    rw [hSpec.1] at hRet
    injection hRet with hEq
    subst hEq
    have hPosEq : (c''.skip k).pos = cur.pos := by
      rw [c''.skip_pos, hSpec.2.2.2, hSpec.2.2.1, nat_sub_add_cancel hKLe]
      exact natMin_of_le hWf.pos_le_totalLen
    exact Cursor.Wf.eq_of_pos_eq (c''.skip_wf hSpec.2.1 k) hWf
      hSpec.2.2.1 hPosEq

/-! ## Part V: Single-Byte Streaming & Chunked-Equals-Flat Parsing -/

/-- Peek the next single byte at `cur` without advancing (`none` at EOF). -/
@[expose] def Cursor.peekByte (cur : Cursor) : Option UInt8 :=
  match cur.remChunks with
  | [] => none
  | ch :: _ => listNth ch cur.inChunkOff

/-- Consume and return the next single byte from `cur`, advancing across chunk
boundaries as needed. -/
@[expose] def Cursor.nextByte (cur : Cursor) : Option (UInt8 × Cursor) :=
  match cur.peekByte with
  | none => none
  | some b => some (b, cur.skip 1)

theorem Cursor.nextByte_eq_flat {cur : Cursor} (hWf : cur.Wf) :
    match (flattenBytes cur.cord).drop cur.pos with
    | [] => cur.nextByte = none
    | b :: tail =>
      cur.nextByte = some (b, cur.skip 1) ∧
      (cur.skip 1).Wf ∧
      (cur.skip 1).cord = cur.cord ∧
      (cur.skip 1).pos = cur.pos + 1 ∧
      (cur.skip 1).remainingBytes = tail := by
  rw [← cur.remainingBytes_eq_flat_drop hWf]
  dsimp only [Cursor.nextByte, Cursor.peekByte, Cursor.remainingBytes]
  have hNorm := hWf.2.2
  cases hRem : cur.remChunks with
  | nil => rfl
  | cons ch rest =>
    rw [hRem] at hNorm
    dsimp only
    cases drop_of_lt_length_cons cur.inChunkOff ch hNorm with
    | intro b hTail =>
      cases hTail with
      | intro chTail hDropCh =>
        rw [listNth_eq_drop_head_bytes, hDropCh, List.cons_append]
        dsimp only
        have hAvailPos : 1 ≤ cur.available := by
          rw [cur.available_eq_remainingBytes_length]
          dsimp only [Cursor.remainingBytes]
          rw [hRem]
          dsimp only
          rw [hDropCh, List.cons_append, List.length_cons]
          exact Nat.succ_le_succ (Nat.zero_le _)
        refine ⟨rfl, cur.skip_wf hWf 1, rfl,
          cur.skip_pos_of_le hWf hAvailPos, ?_⟩
        change (cur.skip 1).remainingBytes = _
        rw [cur.skip_remainingBytes hWf 1, ← cur.remainingBytes_eq_flat_drop hWf]
        dsimp only [Cursor.remainingBytes]
        rw [hRem]
        dsimp only
        rw [hDropCh, List.cons_append]
        rfl

/-- Run any byte-oriented `PrefixCodec` over a `CordView` cursor, advancing
the cursor by the number of consumed bytes. -/
@[expose] def parseChunked {A : Type} (p : PrefixCodec A UInt8)
    (cur : Cursor) : Option (A × Cursor) :=
  (p.dec cur.remainingBytes).map (fun r =>
    let consumed := cur.available - r.2.length
    (r.1, cur.skip consumed))

/-- **Chunked-equals-flat parser theorem:** running any canonical
`PrefixCodec` (with `PrefixEncDec`) over a `CordView` via `Cursor` produces
the exact same result and remaining bytes as running it over
`(flattenBytes cur.cord).drop cur.pos`. -/
theorem parseChunked_eq_parseFlat {A : Type} {p : PrefixCodec A UInt8}
    (hEncDec : PrefixEncDec p) {cur : Cursor} (hWf : cur.Wf) :
    (parseChunked p cur = none ↔
      p.dec ((flattenBytes cur.cord).drop cur.pos) = none) ∧
    (∀ (a : A) (cur' : Cursor),
      parseChunked p cur = some (a, cur') →
        p.dec ((flattenBytes cur.cord).drop cur.pos) =
          some (a, cur'.remainingBytes) ∧
        cur'.Wf ∧ cur'.cord = cur.cord ∧
        cur'.pos = cur.pos + (p.enc a).length) ∧
    (∀ (a : A) (rest : List UInt8),
      p.dec ((flattenBytes cur.cord).drop cur.pos) = some (a, rest) →
        ∃ cur' : Cursor,
          parseChunked p cur = some (a, cur') ∧
          cur'.Wf ∧ cur'.cord = cur.cord ∧
          cur'.remainingBytes = rest) := by
  have hFlat := cur.remainingBytes_eq_flat_drop hWf
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [parseChunked]
    rw [hFlat]
    cases p.dec ((flattenBytes cur.cord).drop cur.pos) with
    | none => exact ⟨(fun _ => rfl), (fun _ => rfl)⟩
    | some _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  · intro a cur' hChunk
    dsimp only [parseChunked] at hChunk
    cases hDec : p.dec cur.remainingBytes with
    | none =>
      rw [hDec] at hChunk
      nomatch hChunk
    | some r =>
      rw [hDec, Option.map_some] at hChunk
      injection hChunk with hPair
      injection hPair with hA hCur
      subst hA
      have hSplit : p.enc r.1 ++ r.2 = cur.remainingBytes :=
        hEncDec cur.remainingBytes r.1 r.2 hDec
      have hConsumed : cur.available - r.2.length = (p.enc r.1).length := by
        rw [cur.available_eq_remainingBytes_length, ← hSplit,
          List.length_append, Nat.add_sub_cancel]
      have hConsLe : (p.enc r.1).length ≤ cur.available := by
        rw [cur.available_eq_remainingBytes_length, ← hSplit, List.length_append]
        exact Nat.le_add_right _ _
      rw [hConsumed] at hCur
      subst hCur
      have hRemEq : (cur.skip (p.enc r.1).length).remainingBytes = r.2 := by
        rw [cur.skip_remainingBytes hWf, ← hFlat, ← hSplit,
          drop_append_of_ge_list _ _ _ (Nat.le_refl _), Nat.sub_self,
          List.drop_zero]
      rw [← hFlat, hDec, hRemEq]
      exact ⟨rfl, cur.skip_wf hWf _, rfl, cur.skip_pos_of_le hWf hConsLe⟩
  · intro a rest hDec
    have hDecRem : p.dec cur.remainingBytes = some (a, rest) := by
      rw [hFlat]; exact hDec
    have hSplit : p.enc a ++ rest = cur.remainingBytes :=
      hEncDec cur.remainingBytes a rest hDecRem
    have hConsumed : cur.available - rest.length = (p.enc a).length := by
      rw [cur.available_eq_remainingBytes_length, ← hSplit,
        List.length_append, Nat.add_sub_cancel]
    refine ⟨cur.skip (p.enc a).length, ?_, cur.skip_wf hWf _, rfl, ?_⟩
    · dsimp only [parseChunked]
      rw [hDecRem, Option.map_some]
      dsimp only
      rw [hConsumed]
    · rw [cur.skip_remainingBytes hWf, ← hFlat, ← hSplit,
        drop_append_of_ge_list _ _ _ (Nat.le_refl _), Nat.sub_self,
        List.drop_zero]

/-- Zero-flatten streaming canonical LEB128 decoder pulling bytes directly from
a `Cursor` via `Cursor.nextByte` across arbitrary chunk boundaries. -/
@[expose] def decodeLeb128CursorAux (remCont : Nat) (lastLim : Nat)
    (requireNonZero : Bool) (cur : Cursor) : Option (Nat × Cursor) :=
  @Nat.rec (fun _ => Bool → Cursor → Option (Nat × Cursor))
    (fun req c =>
      match c.nextByte with
      | none => none
      | some p =>
        let x := p.1.toNat
        match Nat.blt x lastLim && okNonZero req x with
        | true => some (x, p.2)
        | false => none)
    (fun _ ih req c =>
      match c.nextByte with
      | none => none
      | some p =>
        let x := p.1.toNat
        match Nat.blt x 128 with
        | true =>
          match okNonZero req x with
          | true => some (x, p.2)
          | false => none
        | false =>
          match ih true p.2 with
          | none => none
          | some r => some ((x - 128) + 128 * r.1, r.2))
    remCont requireNonZero cur

/-- Streaming byte-by-byte unsigned 32-bit varint decoder over `Cursor`. -/
@[expose] def decodeVarint32Cursor (cur : Cursor) : Option (UInt32 × Cursor) :=
  (decodeLeb128CursorAux 4 16 false cur).map (fun r => (UInt32.ofNat r.1, r.2))

/-- Streaming byte-by-byte unsigned 64-bit varint decoder over `Cursor`. -/
@[expose] def decodeVarint64Cursor (cur : Cursor) : Option (UInt64 × Cursor) :=
  (decodeLeb128CursorAux 9 2 false cur).map (fun r => (UInt64.ofNat r.1, r.2))

/-- Streaming-equals-flat simulation theorem for `decodeLeb128CursorAux`. -/
theorem decodeLeb128CursorAux_eq_flat :
    ∀ (remCont lastLim : Nat) (req : Bool) (cur : Cursor),
      cur.Wf →
      match decodeLeb128CursorAux remCont lastLim req cur with
      | none =>
        decodeLeb128Aux remCont lastLim req
          ((flattenBytes cur.cord).drop cur.pos) = none
      | some r =>
        r.2.Wf ∧ r.2.cord = cur.cord ∧
        decodeLeb128Aux remCont lastLim req
          ((flattenBytes cur.cord).drop cur.pos) = some (r.1, r.2.remainingBytes)
  | 0, lastLim, req, cur, hWf => by
    have hNb := cur.nextByte_eq_flat hWf
    cases hFlat : (flattenBytes cur.cord).drop cur.pos with
    | nil =>
      rw [hFlat] at hNb
      change match (match cur.nextByte with
        | none => none
        | some p =>
          match Nat.blt p.1.toNat lastLim && okNonZero req p.1.toNat with
          | true => some (p.1.toNat, p.2)
          | false => none) with
        | none => none = none
        | some r => _
      rw [hNb]
    | cons b tail =>
      rw [hFlat] at hNb
      change match (match cur.nextByte with
        | none => none
        | some p =>
          match Nat.blt p.1.toNat lastLim && okNonZero req p.1.toNat with
          | true => some (p.1.toNat, p.2)
          | false => none) with
        | none => decodeLeb128Aux 0 lastLim req (b :: tail) = none
        | some r => r.2.Wf ∧ r.2.cord = cur.cord ∧
            decodeLeb128Aux 0 lastLim req (b :: tail) =
              some (r.1, r.2.remainingBytes)
      rw [hNb.1]
      change match (match Nat.blt b.toNat lastLim && okNonZero req b.toNat with
        | true => some (b.toNat, cur.skip 1)
        | false => none) with
        | none =>
          (match Nat.blt b.toNat lastLim && okNonZero req b.toNat with
          | true => some (b.toNat, tail)
          | false => none) = none
        | some r => r.2.Wf ∧ r.2.cord = cur.cord ∧
          (match Nat.blt b.toNat lastLim && okNonZero req b.toNat with
          | true => some (b.toNat, tail)
          | false => none) = some (r.1, r.2.remainingBytes)
      cases hOk : (Nat.blt b.toNat lastLim && okNonZero req b.toNat) with
      | false => rfl
      | true =>
        exact ⟨hNb.2.1, hNb.2.2.1, by rw [hNb.2.2.2.2]⟩
  | k + 1, lastLim, req, cur, hWf => by
    have hNb := cur.nextByte_eq_flat hWf
    cases hFlat : (flattenBytes cur.cord).drop cur.pos with
    | nil =>
      rw [hFlat] at hNb
      change match (match cur.nextByte with
        | none => none
        | some p =>
          match Nat.blt p.1.toNat 128 with
          | true =>
            match okNonZero req p.1.toNat with
            | true => some (p.1.toNat, p.2)
            | false => none
          | false =>
            match decodeLeb128CursorAux k lastLim true p.2 with
            | none => none
            | some r => some ((p.1.toNat - 128) + 128 * r.1, r.2)) with
        | none => none = none
        | some r => _
      rw [hNb]
    | cons b tail =>
      rw [hFlat] at hNb
      change match (match cur.nextByte with
        | none => none
        | some p =>
          match Nat.blt p.1.toNat 128 with
          | true =>
            match okNonZero req p.1.toNat with
            | true => some (p.1.toNat, p.2)
            | false => none
          | false =>
            match decodeLeb128CursorAux k lastLim true p.2 with
            | none => none
            | some r => some ((p.1.toNat - 128) + 128 * r.1, r.2)) with
        | none => decodeLeb128Aux (k + 1) lastLim req (b :: tail) = none
        | some r => r.2.Wf ∧ r.2.cord = cur.cord ∧
            decodeLeb128Aux (k + 1) lastLim req (b :: tail) =
              some (r.1, r.2.remainingBytes)
      rw [hNb.1]
      change match (match Nat.blt b.toNat 128 with
        | true =>
          match okNonZero req b.toNat with
          | true => some (b.toNat, cur.skip 1)
          | false => none
        | false =>
          match decodeLeb128CursorAux k lastLim true (cur.skip 1) with
          | none => none
          | some r => some ((b.toNat - 128) + 128 * r.1, r.2)) with
        | none =>
          (match Nat.blt b.toNat 128 with
          | true =>
            match okNonZero req b.toNat with
            | true => some (b.toNat, tail)
            | false => none
          | false =>
            match decodeLeb128Aux k lastLim true tail with
            | none => none
            | some r => some ((b.toNat - 128) + 128 * r.1, r.2)) = none
        | some r => r.2.Wf ∧ r.2.cord = cur.cord ∧
          (match Nat.blt b.toNat 128 with
          | true =>
            match okNonZero req b.toNat with
            | true => some (b.toNat, tail)
            | false => none
          | false =>
            match decodeLeb128Aux k lastLim true tail with
            | none => none
            | some r' => some ((b.toNat - 128) + 128 * r'.1, r'.2)) =
            some (r.1, r.2.remainingBytes)
      cases h128 : Nat.blt b.toNat 128 with
      | true =>
        cases okNonZero req b.toNat with
        | false => rfl
        | true => exact ⟨hNb.2.1, hNb.2.2.1, by rw [hNb.2.2.2.2]⟩
      | false =>
        have ih := decodeLeb128CursorAux_eq_flat k lastLim true (cur.skip 1)
          hNb.2.1
        have hDrop1 : (flattenBytes (cur.skip 1).cord).drop (cur.skip 1).pos =
            tail := by
          rw [← (cur.skip 1).remainingBytes_eq_flat_drop hNb.2.1, hNb.2.2.2.2]
        rw [hDrop1] at ih
        cases hSub : decodeLeb128CursorAux k lastLim true (cur.skip 1) with
        | none =>
          rw [hSub] at ih
          dsimp only
          rw [ih]
        | some r =>
          rw [hSub] at ih
          dsimp only
          rw [ih.2.2]
          exact ⟨ih.1, ih.2.1.trans hNb.2.2.1, rfl⟩

/-- Streaming `decodeVarint32Cursor` over a `CordView` agrees identically with
`decodeVarint32` on `flattenBytes`. -/
theorem decodeVarint32Cursor_eq_flat {cur : Cursor} (hWf : cur.Wf) :
    match decodeVarint32Cursor cur with
    | none => decodeVarint32 ((flattenBytes cur.cord).drop cur.pos) = none
    | some r =>
      r.2.Wf ∧ r.2.cord = cur.cord ∧
      decodeVarint32 ((flattenBytes cur.cord).drop cur.pos) =
        some (r.1, r.2.remainingBytes) := by
  have hSim := decodeLeb128CursorAux_eq_flat 4 16 false cur hWf
  dsimp only [decodeVarint32Cursor, decodeVarint32]
  cases hC : decodeLeb128CursorAux 4 16 false cur with
  | none =>
    rw [hC] at hSim
    rw [hSim]
    rfl
  | some r =>
    rw [hC] at hSim
    rw [hSim.2.2]
    exact ⟨hSim.1, hSim.2.1, rfl⟩

/-- Streaming `decodeVarint64Cursor` over a `CordView` agrees identically with
`decodeVarint64` on `flattenBytes`. -/
theorem decodeVarint64Cursor_eq_flat {cur : Cursor} (hWf : cur.Wf) :
    match decodeVarint64Cursor cur with
    | none => decodeVarint64 ((flattenBytes cur.cord).drop cur.pos) = none
    | some r =>
      r.2.Wf ∧ r.2.cord = cur.cord ∧
      decodeVarint64 ((flattenBytes cur.cord).drop cur.pos) =
        some (r.1, r.2.remainingBytes) := by
  have hSim := decodeLeb128CursorAux_eq_flat 9 2 false cur hWf
  dsimp only [decodeVarint64Cursor, decodeVarint64]
  cases hC : decodeLeb128CursorAux 9 2 false cur with
  | none =>
    rw [hC] at hSim
    rw [hSim]
    rfl
  | some r =>
    rw [hC] at hSim
    rw [hSim.2.2]
    exact ⟨hSim.1, hSim.2.1, rfl⟩

/-! ## Part VI: `Anneal.StepBound.V2Loop` Linear Termination Bridges -/

/-- Net progress lemma for a `skip dFwd` followed by `retract dBack` with
`dBack < dFwd` and `dFwd ≤ cur.available`: remaining available bytes strictly
decrease by `dFwd - dBack`. -/
theorem skip_retract_net_credit {cur : Cursor} (hWf : cur.Wf)
    {dFwd dBack : Nat} (hFwd : dFwd ≤ cur.available) (hNet : dBack < dFwd) :
    ∃ cur', (cur.skip dFwd).retract dBack = some cur' ∧
      cur'.Wf ∧ cur'.cord = cur.cord ∧
      cur'.available < cur.available ∧
      cur.available - cur'.available = dFwd - dBack := by
  have hSkipWf := cur.skip_wf hWf dFwd
  have hSkipPos := cur.skip_pos_of_le hWf hFwd
  have hBackLe : dBack ≤ (cur.skip dFwd).pos := by
    rw [hSkipPos]
    exact Nat.le_trans (Nat.le_of_lt hNet) (Nat.le_add_left dFwd cur.pos)
  cases Cursor.retract_spec hSkipWf hBackLe with
  | intro cur' hSpec =>
    have hCur'Pos : cur'.pos = cur.pos + (dFwd - dBack) := by
      rw [hSpec.2.2.2, hSkipPos, Nat.add_sub_assoc (Nat.le_of_lt hNet)]
    have hNetLe : dFwd - dBack ≤ cur.available :=
      Nat.le_trans (Nat.sub_le dFwd dBack) hFwd
    have hAvail' : cur'.available = cur.available - (dFwd - dBack) := by
      rw [cur'.available_eq_totalLen_sub hSpec.2.1, hSpec.2.2.1,
        cur.skip_cord dFwd, hCur'Pos, cur.available_eq_totalLen_sub hWf,
        Nat.sub_sub]
    have hNetPos : 0 < dFwd - dBack := Nat.sub_pos_of_lt hNet
    have hLt : cur'.available < cur.available := by
      rw [hAvail']
      exact Nat.sub_lt (Nat.lt_of_lt_of_le hNetPos hNetLe) hNetPos
    have hDiff : cur.available - cur'.available = dFwd - dBack := by
      rw [hAvail']
      exact nat_sub_sub_self hNetLe
    exact ⟨cur', hSpec.1, hSpec.2.1, hSpec.2.2.1, hLt, hDiff⟩

/-- Bridge connecting a cursor-indexed MIR loop directly to
`Anneal.StepBound.v2_loop_byte_credit`: if every iteration with
`0 < cur.available` either exits in `≤ C` steps or advances to a cursor `cur'`
with `cur'.available < cur.available` in
`k ≤ K * (cur.available - cur'.available)` steps, then total execution from
`cur` finishes within `K * cur.available + C` MIR steps. -/
theorem v2_loop_cord_byte_credit {p : Program} {post : TerminalOut → Prop}
    (Inv : Cursor → State → Prop) (K C : Nat)
    (hExit : ∀ cur s, cur.available = 0 → Inv cur s →
      ReachesDoneWithinV2 p post C s)
    (hStep : ∀ cur s, 0 < cur.available → Inv cur s →
      ReachesDoneWithinV2 p post C s ∨
      ∃ cur' k s',
        cur'.available < cur.available ∧
        k ≤ K * (cur.available - cur'.available) ∧
        StepsToV2 p k s s' ∧ Inv cur' s') :
    ∀ (cur : Cursor) (s : State),
      Inv cur s → ReachesDoneWithinV2 p post (K * cur.available + C) s := by
  intro cur s hInv
  let NatInv : Nat → State → Prop :=
    fun m st => ∃ c : Cursor, c.available = m ∧ Inv c st
  have hLoop := v2_loop_byte_credit (p := p) (post := post) NatInv K C
    (fun st h0 => by
      cases h0 with
      | intro c hc => exact hExit c st hc.1 hc.2)
    (fun m st hPos hM => by
      cases hM with
      | intro c hc =>
        have hCPos : 0 < c.available := by rw [hc.1]; exact hPos
        cases hStep c st hCPos hc.2 with
        | inl hDone => exact Or.inl hDone
        | inr hNext =>
          cases hNext with
          | intro c' h1 =>
            cases h1 with
            | intro k h2 =>
              cases h2 with
              | intro s' h3 =>
                rw [hc.1] at h3
                exact Or.inr ⟨c'.available, k, s', h3.1, h3.2.1, h3.2.2.1,
                  ⟨c', rfl, h3.2.2.2⟩⟩)
  exact hLoop cur.available s ⟨cur, rfl, hInv⟩

/-- Starting from `Cursor.ofCord cord`, `v2_loop_cord_byte_credit` yields a
linear MIR step bound `K * totalLen cord + C`. -/
theorem v2_loop_cord_ofCord_linear {p : Program} {post : TerminalOut → Prop}
    (Inv : Cursor → State → Prop) (K C : Nat)
    (hExit : ∀ cur s, cur.available = 0 → Inv cur s →
      ReachesDoneWithinV2 p post C s)
    (hStep : ∀ cur s, 0 < cur.available → Inv cur s →
      ReachesDoneWithinV2 p post C s ∨
      ∃ cur' k s',
        cur'.available < cur.available ∧
        k ≤ K * (cur.available - cur'.available) ∧
        StepsToV2 p k s s' ∧ Inv cur' s')
    (cord : CordView) (s : State) (hInv : Inv (Cursor.ofCord cord) s) :
    ReachesDoneWithinV2 p post (K * totalLen cord + C) s := by
  have h := v2_loop_cord_byte_credit Inv K C hExit hStep (Cursor.ofCord cord) s hInv
  rw [Cursor.ofCord_available] at h
  exact h

/-- Strict no-early-exit `execStateV2` bridge via
`Anneal.StepBound.v2_loop_byte_credit_strict`. -/
theorem v2_loop_cord_byte_credit_strict {p : Program} {post : TerminalOut → Prop}
    (Inv : Cursor → State → Prop) (K C : Nat)
    (hExit : ∀ cur s, cur.available = 0 → Inv cur s → execStateV2 p C s post)
    (hStep : ∀ cur s, 0 < cur.available → Inv cur s →
      ∃ cur' k s',
        cur'.available < cur.available ∧
        k ≤ K * (cur.available - cur'.available) ∧
        StepsToV2 p k s s' ∧ Inv cur' s')
    (cord : CordView) (s : State) (hInv : Inv (Cursor.ofCord cord) s) :
    execStateV2 p (K * totalLen cord + C) s post := by
  let NatInv : Nat → State → Prop :=
    fun m st => ∃ c : Cursor, c.available = m ∧ Inv c st
  have hLoop := v2_loop_byte_credit_strict (p := p) (post := post) NatInv K C
    (fun st h0 => by
      cases h0 with
      | intro c hc => exact hExit c st hc.1 hc.2)
    (fun m st hPos hM => by
      cases hM with
      | intro c hc =>
        have hCPos : 0 < c.available := by rw [hc.1]; exact hPos
        cases hStep c st hCPos hc.2 with
        | intro c' h1 =>
          cases h1 with
          | intro k h2 =>
            cases h2 with
            | intro s' h3 =>
              rw [hc.1] at h3
              exact ⟨c'.available, k, s', h3.1, h3.2.1, h3.2.2.1,
                ⟨c', rfl, h3.2.2.2⟩⟩)
  have hRes := hLoop (Cursor.ofCord cord).available s ⟨Cursor.ofCord cord, rfl, hInv⟩
  rw [Cursor.ofCord_available] at hRes
  exact hRes

/-- Combined credit measure `totalLen chunks + chunks.length` for raw
unnormalized chunk-list traversal (accounts for empty-chunk skipping as a
strict `1`-unit credit decrease). -/
@[expose] def rawChunkCredit (chunks : CordView) : Nat :=
  totalLen chunks + chunks.length

theorem rawChunkCredit_skip_empty (rest : CordView) :
    rawChunkCredit ([] :: rest) = rawChunkCredit rest + 1 := by
  dsimp only [rawChunkCredit]
  rw [totalLen_cons, List.length_nil, Nat.zero_add, List.length_cons, Nat.add_assoc]

theorem rawChunkCredit_nonEmptyChunks_le (c : CordView) :
    rawChunkCredit (nonEmptyChunks c) ≤ 2 * totalLen c := by
  dsimp only [rawChunkCredit]
  rw [totalLen_nonEmptyChunks c, Nat.two_mul]
  exact Nat.add_le_add_left (nonEmptyChunks_length_le_totalLen c) (totalLen c)

/-- Raw chunk-list traversal bridge to `Anneal.StepBound.v2_loop_byte_credit`
supporting empty-chunk skipping (`rawChunkCredit` decreases by `1` on each
empty chunk and by `≥ 1` on each byte-consuming step). -/
theorem v2_loop_cord_raw_chunks {p : Program} {post : TerminalOut → Prop}
    (Inv : CordView → State → Prop) (K C : Nat)
    (hExit : ∀ chunks s, rawChunkCredit chunks = 0 → Inv chunks s →
      ReachesDoneWithinV2 p post C s)
    (hStep : ∀ chunks s, 0 < rawChunkCredit chunks → Inv chunks s →
      ReachesDoneWithinV2 p post C s ∨
      ∃ chunks' k s',
        rawChunkCredit chunks' < rawChunkCredit chunks ∧
        k ≤ K * (rawChunkCredit chunks - rawChunkCredit chunks') ∧
        StepsToV2 p k s s' ∧ Inv chunks' s') :
    ∀ (chunks : CordView) (s : State),
      Inv chunks s → ReachesDoneWithinV2 p post (K * rawChunkCredit chunks + C) s := by
  intro chunks s hInv
  let NatInv : Nat → State → Prop :=
    fun m st => ∃ cs : CordView, rawChunkCredit cs = m ∧ Inv cs st
  have hLoop := v2_loop_byte_credit (p := p) (post := post) NatInv K C
    (fun st h0 => by
      cases h0 with
      | intro cs hcs => exact hExit cs st hcs.1 hcs.2)
    (fun m st hPos hM => by
      cases hM with
      | intro cs hcs =>
        have hCsPos : 0 < rawChunkCredit cs := by rw [hcs.1]; exact hPos
        cases hStep cs st hCsPos hcs.2 with
        | inl hDone => exact Or.inl hDone
        | inr hNext =>
          cases hNext with
          | intro cs' h1 =>
            cases h1 with
            | intro k h2 =>
              cases h2 with
              | intro s' h3 =>
                rw [hcs.1] at h3
                exact Or.inr ⟨rawChunkCredit cs', k, s', h3.1, h3.2.1,
                  h3.2.2.1, ⟨cs', rfl, h3.2.2.2⟩⟩)
  exact hLoop (rawChunkCredit chunks) s ⟨chunks, rfl, hInv⟩

/-- Normalized `nonEmptyChunks` corollary: raw chunk traversal over
`nonEmptyChunks c` is linearly bounded in `totalLen c`
(`K * (2 * totalLen c) + C`). -/
theorem v2_loop_cord_nonEmptyChunks_linear {p : Program}
    {post : TerminalOut → Prop} (Inv : CordView → State → Prop) (K C : Nat)
    (hExit : ∀ chunks s, rawChunkCredit chunks = 0 → Inv chunks s →
      ReachesDoneWithinV2 p post C s)
    (hStep : ∀ chunks s, 0 < rawChunkCredit chunks → Inv chunks s →
      ReachesDoneWithinV2 p post C s ∨
      ∃ chunks' k s',
        rawChunkCredit chunks' < rawChunkCredit chunks ∧
        k ≤ K * (rawChunkCredit chunks - rawChunkCredit chunks') ∧
        StepsToV2 p k s s' ∧ Inv chunks' s')
    (c : CordView) (s : State) (hInv : Inv (nonEmptyChunks c) s) :
    ReachesDoneWithinV2 p post (K * (2 * totalLen c) + C) s := by
  have h := v2_loop_cord_raw_chunks Inv K C hExit hStep (nonEmptyChunks c) s hInv
  exact ReachesDoneWithinV2.mono
    (Nat.add_le_add_right
      (Nat.mul_le_mul_left K (rawChunkCredit_nonEmptyChunks_le c)) C) h

end Anneal.Codec.CordChunks

end
