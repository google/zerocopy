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
public import Init.Data.BitVec.BasicAux
public import Init.Data.UInt.BasicAux
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.CanonicalDiode
public import Anneal.Codec.Varint
public import Anneal.StepBound.Core
public import Anneal.StepBound.V2Loop
public import Anneal.Codec.CordChunks

public section

/-!
# Kernel-Checked Canaries for `Anneal.Codec.CordChunks`

Positive and negative kernel-checked witnesses (`0` `sorryAx`,
`0` `._unsafe_rec`, `0` `_sparseCasesOn`, axioms `⊆ [propext]`) exercising:

1. **Multi-Chunk Boundary-Straddling Varint Decode:**
   3-byte canonical LEB128 varint `16384` split across
   `[[0x80], [], [0x80, 0x01]]` (with an interleaved empty chunk and a
   trailing suffix), decoded identically by `decodeVarint32Cursor`,
   `parseChunked Varint32`, and `decodeVarint32 (flattenBytes c)`.
2. **`tryFlat` Positive & Negative Witnesses:**
   Empty cords, empty-padded single chunks (`[[], [1, 2], []]`), and
   multi-chunk rejection (`[[0x01], [0x02]]` and `[[0x01], [], [0x02]]`).
3. **Cursor Movement & Slice Simulation (`skip`, `seek`, `retract`, `peek`,
   `copyTo`):**
   Cross-boundary `peek`/`copyTo` matching flat slices, `retract_skip_inverse`,
   out-of-bounds `retract` rejection (`= none`), and `skip_retract_net_credit`.
4. **Concrete `v2_loop_byte_credit` Instantiation:**
   A minimal Profile v2 MIR byte-draining loop (`progV2CordDrain`) verified
   end-to-end via `v2_loop_cord_ofCord_linear` (`Anneal.StepBound.V2Loop`),
   yielding `ExecWithinStepsV2` with linear bound `3 * totalLen c + 3` on a
   multi-chunk cord containing an empty chunk.
-/

namespace Anneal.Codec.CordChunks.Canaries

open Trusted.MirAst Trusted.MirSemantics
open Anneal.InitLemmas
open Anneal.CanonicalDiode
open Anneal.Codec.Varint
open Anneal.StepBound
open Anneal.Codec.CordChunks

abbrev b8 (n : Nat) : UInt8 := UInt8.ofNat n

abbrev u32 (n : Nat) : UInt32 := UInt32.ofNat n

/-! ## 1. Multi-Chunk Boundary-Straddling Varint Decode -/

/-- 3-byte varint `16384` (`[0x80, 0x80, 0x01]`) split across three chunks
with an interleaved empty chunk. -/
@[expose] def straddledVarintCord : CordView :=
  [[b8 0x80], [], [b8 0x80, b8 0x01]]

/-- 3-byte varint `16384` followed by a 2-byte suffix `[0xAA, 0xBB]` split
across four chunks. -/
@[expose] def straddledVarintWithTailCord : CordView :=
  [[], [b8 0x80], [], [b8 0x80, b8 0x01, b8 0xAA], [b8 0xBB]]

/-- Streaming `decodeVarint32Cursor`, generic `parseChunked Varint32`, and flat
`decodeVarint32 (flattenBytes c)` all decode `16384` across empty and split
chunks with identical remaining bytes. -/
theorem canary_straddled_varint32_decode :
    flattenBytes straddledVarintCord = [b8 0x80, b8 0x80, b8 0x01] ∧
    decodeVarint32 (flattenBytes straddledVarintCord) = some (u32 16384, []) ∧
    (decodeVarint32Cursor (Cursor.ofCord straddledVarintCord)).map
      (fun r => (r.1, r.2.remainingBytes)) = some (u32 16384, []) ∧
    (parseChunked Varint32 (Cursor.ofCord straddledVarintCord)).map
      (fun r => (r.1, r.2.remainingBytes)) = some (u32 16384, []) ∧
    (decodeVarint32Cursor (Cursor.ofCord straddledVarintWithTailCord)).map
      (fun r => (r.1, r.2.remainingBytes)) =
      some (u32 16384, [b8 0xAA, b8 0xBB]) ∧
    (parseChunked Varint32 (Cursor.ofCord straddledVarintWithTailCord)).map
      (fun r => (r.1, r.2.remainingBytes)) =
      some (u32 16384, [b8 0xAA, b8 0xBB]) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative witness: overlong encoding `[0x80, 0x00]` split across chunks
`[[0x80], [], [0x00]]` is rejected by both streaming and generic chunked
decoders. -/
theorem canary_straddled_overlong_rejected :
    decodeVarint32Cursor (Cursor.ofCord [[b8 0x80], [], [b8 0x00]]) = none ∧
    parseChunked Varint32 (Cursor.ofCord [[b8 0x80], [], [b8 0x00]]) = none :=
  ⟨rfl, rfl⟩

/-! ## 2. `tryFlat` Positive & Negative Witnesses -/

/-- `tryFlat` succeeds on empty cords and single non-empty chunks (even when
padded with empty chunks), and rejects cords with two or more non-empty
chunks. -/
theorem canary_tryFlat_witnesses :
    tryFlat [] = some [] ∧
    tryFlat [[]] = some [] ∧
    tryFlat [[b8 0x01, b8 0x02]] = some [b8 0x01, b8 0x02] ∧
    tryFlat [[], [b8 0x01, b8 0x02], []] = some [b8 0x01, b8 0x02] ∧
    tryFlat [[b8 0x01], [b8 0x02]] = none ∧
    tryFlat [[b8 0x01], [], [b8 0x02]] = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. `skip`, `seek`, `retract`, `peek`, and `copyTo` Flat Equivalence -/

/-- Multi-chunk sample cord representing `[0x10, 0x20, 0x30, 0x40, 0x50]`. -/
@[expose] def sampleCord : CordView :=
  [[], [b8 0x10, b8 0x20], [], [b8 0x30], [b8 0x40, b8 0x50]]

/-- Concrete witnesses for `available`, `peek`, `copyTo`, `skip`, `seek`,
and `retract` (including cross-chunk retract and out-of-bounds rejection). -/
theorem canary_cursor_ops_flat_equiv :
    (Cursor.ofCord sampleCord).available = 5 ∧
    (Cursor.ofCord sampleCord).peek 4 = [b8 0x10, b8 0x20, b8 0x30, b8 0x40] ∧
    ((Cursor.ofCord sampleCord).skip 1).copyTo 3 =
      [b8 0x20, b8 0x30, b8 0x40] ∧
    ((Cursor.ofCord sampleCord).skip 3).remainingBytes = [b8 0x40, b8 0x50] ∧
    ((Cursor.ofCord sampleCord).skip 3).retract 3 =
      some (Cursor.ofCord sampleCord) ∧
    (((Cursor.ofCord sampleCord).skip 4).retract 2).map Cursor.remainingBytes =
      some [b8 0x30, b8 0x40, b8 0x50] ∧
    ((Cursor.ofCord sampleCord).skip 1).retract 2 = none ∧
    (Cursor.seekCord sampleCord 2).remainingBytes =
      [b8 0x30, b8 0x40, b8 0x50] :=
  ⟨rfl, rfl, rfl, rfl,
   (Cursor.ofCord sampleCord).retract_skip_inverse
     (Cursor.ofCord_wf sampleCord) (by decide),
   rfl, rfl, rfl⟩

/-! ## 4. Concrete `v2_loop_byte_credit` Instantiation -/

abbrev u64Ty : MirTy := .int .i64 false

@[expose] noncomputable def u64Val (n : Nat) : Val :=
  .scalar ⟨.i64, false, BitVec.ofNat 128 n⟩

/-- Minimal Profile v2 MIR loop body (`fn drain_cord(rem: u64) -> u64`) that
decrements `rem` by `1` per iteration until `0` and returns `0`. -/
@[expose] noncomputable def bodyV2CordDrain : Body := {
  argumentCount := 1
  locals := [u64Ty, u64Ty]
  basicBlocks := [
    {
      statements := []
      terminator := .switchInt (.copy ⟨1, []⟩) {
        branches := [(BitVec.ofNat 128 0, 2)]
        otherwise := 1
      }
    },
    {
      statements := [
        .assign ⟨1, []⟩
          (.binaryOp .sub (.copy ⟨1, []⟩)
            (.constant ⟨u64Ty, .scalar (BitVec.ofNat 128 1)⟩))
      ]
      terminator := .goto 0
    },
    {
      statements := [
        .assign ⟨0, []⟩
          (.use (.constant ⟨u64Ty, .scalar (BitVec.ofNat 128 0)⟩))
      ]
      terminator := .return_
    }
  ]
  isUnsafe := false
  identity := "canary_v2_cord_drain"
}

/-- Profile v2 program whose entry body is `bodyV2CordDrain`. -/
@[expose] noncomputable def progV2CordDrain : Program := {
  bodies := [bodyV2CordDrain]
  pointerWidthBits := 64
  mirProfileVersion := 2
  scope := .unit
}

private noncomputable def cordDrainState (bIdx sIdx : Nat) (l0 : Option Val)
    (rem : Nat) : State :=
  ⟨[⟨0, bIdx, sIdx, [.immediate l0, .immediate (some (u64Val rem))],
    none, none, none⟩], ⟨[]⟩, entryMemoryWithCaller ⟨[]⟩⟩

@[expose] noncomputable def cordDrainQuery (n : Nat) : Query :=
  { args := [u64Val n], callerMem := ⟨[]⟩ }

private def CordDrainInv (cur : Cursor) (s : State) : Prop :=
  cur.Wf ∧ cur.cord = straddledVarintCord ∧
  s = cordDrainState 0 0 none cur.available

private theorem cordDrain_exit_3steps :
    ReachesDoneWithinV2 progV2CordDrain
      (fun out => out = .returned ⟨u64Val 0, ⟨[]⟩⟩) 3
      (cordDrainState 0 0 none 0) :=
  Or.inr ⟨cordDrainState 2 0 none 0, ⟨0, rfl, rfl⟩,
    Or.inr ⟨cordDrainState 2 1 (some (u64Val 0)) 0, ⟨0, rfl, rfl⟩,
      Or.inl ⟨.returned ⟨u64Val 0, ⟨[]⟩⟩, ⟨0, rfl, rfl⟩, rfl⟩⟩⟩

private theorem cordDrain_iter_3steps_1 :
    StepsToV2 progV2CordDrain 3
      (cordDrainState 0 0 none 1) (cordDrainState 0 0 none 0) :=
  StepsToV2.step ⟨0, rfl, rfl⟩
    (StepsToV2.step ⟨0, rfl, rfl⟩
      (StepsToV2.step ⟨0, rfl, rfl⟩
        (StepsToV2.refl (cordDrainState 0 0 none 0))))

private theorem cordDrain_iter_3steps_2 :
    StepsToV2 progV2CordDrain 3
      (cordDrainState 0 0 none 2) (cordDrainState 0 0 none 1) :=
  StepsToV2.step ⟨0, rfl, rfl⟩
    (StepsToV2.step ⟨0, rfl, rfl⟩
      (StepsToV2.step ⟨0, rfl, rfl⟩
        (StepsToV2.refl (cordDrainState 0 0 none 1))))

private theorem cordDrain_iter_3steps_3 :
    StepsToV2 progV2CordDrain 3
      (cordDrainState 0 0 none 3) (cordDrainState 0 0 none 2) :=
  StepsToV2.step ⟨0, rfl, rfl⟩
    (StepsToV2.step ⟨0, rfl, rfl⟩
      (StepsToV2.step ⟨0, rfl, rfl⟩
        (StepsToV2.refl (cordDrainState 0 0 none 2))))

/-- Concrete end-to-end instantiation of `v2_loop_cord_ofCord_linear` (and
`Anneal.StepBound.v2_loop_byte_credit`) on `straddledVarintCord`
(`[[0x80], [], [0x80, 0x01]]`, `totalLen = 3`): proves `ExecWithinStepsV2`,
`WellFormedV2`, and `¬ DivergesV2` within `3 * totalLen straddledVarintCord + 3`
(`= 12`) MIR steps. -/
theorem canary_v2_loop_cord_byte_credit :
    ExecWithinStepsV2 progV2CordDrain (cordDrainQuery 3)
      (3 * totalLen straddledVarintCord + 3)
      (fun out => out = .returned ⟨u64Val 0, ⟨[]⟩⟩) ∧
    WellFormedV2 progV2CordDrain (cordDrainQuery 3) ∧
    ¬ DivergesV2 progV2CordDrain (cordDrainQuery 3) := by
  have hInit : initStateV2 progV2CordDrain (cordDrainQuery 3) =
      .ok (cordDrainState 0 0 none 3) := rfl
  have hReach :
      ReachesDoneWithinV2 progV2CordDrain
        (fun out => out = .returned ⟨u64Val 0, ⟨[]⟩⟩)
        (3 * totalLen straddledVarintCord + 3)
        (cordDrainState 0 0 none 3) :=
    v2_loop_cord_ofCord_linear CordDrainInv 3 3
      (fun cur s hZero hInv => by
        rw [hInv.2.2, hZero]
        exact cordDrain_exit_3steps)
      (fun cur s hPos hInv => by
        have hWf := hInv.1
        have hCord := hInv.2.1
        have hS := hInv.2.2
        have hAvailLe : cur.available ≤ 3 := by
          rw [cur.available_eq_totalLen_sub hWf, hCord]
          exact Nat.sub_le 3 cur.pos
        have hOneLe : 1 ≤ cur.available := hPos
        have hNextAvail : (cur.skip 1).available = cur.available - 1 :=
          cur.skip_available_of_le hWf hOneLe
        have hNextWf : (cur.skip 1).Wf := cur.skip_wf hWf 1
        have hNextCord : (cur.skip 1).cord = straddledVarintCord := hCord
        have hDiff : cur.available - (cur.skip 1).available = 1 := by
          rw [hNextAvail]
          exact nat_sub_sub_self hOneLe
        have hLt : (cur.skip 1).available < cur.available := by
          rw [hNextAvail]
          exact Nat.sub_lt hPos (by decide)
        cases hA : cur.available with
        | zero =>
          rw [hA] at hPos
          exact False.elim (Nat.lt_irrefl 0 hPos)
        | succ m =>
          cases m with
          | zero =>
            rw [hA] at hS hNextAvail hLt hDiff
            refine Or.inr ⟨cur.skip 1, 3, cordDrainState 0 0 none 0, hLt,
              by rw [hDiff]; exact Nat.le_refl 3,
              by rw [hS]; exact cordDrain_iter_3steps_1,
              ⟨hNextWf, hNextCord, by rw [hNextAvail]⟩⟩
          | succ m1 =>
            cases m1 with
            | zero =>
              rw [hA] at hS hNextAvail hLt hDiff
              refine Or.inr ⟨cur.skip 1, 3, cordDrainState 0 0 none 1, hLt,
                by rw [hDiff]; exact Nat.le_refl 3,
                by rw [hS]; exact cordDrain_iter_3steps_2,
                ⟨hNextWf, hNextCord, by rw [hNextAvail]⟩⟩
            | succ m2 =>
              cases m2 with
              | zero =>
                rw [hA] at hS hNextAvail hLt hDiff
                refine Or.inr ⟨cur.skip 1, 3, cordDrainState 0 0 none 2, hLt,
                  by rw [hDiff]; exact Nat.le_refl 3,
                  by rw [hS]; exact cordDrain_iter_3steps_3,
                  ⟨hNextWf, hNextCord, by rw [hNextAvail]⟩⟩
              | succ m3 =>
                rw [hA] at hAvailLe
                have hFalse : ¬ (m3 + 4 ≤ 3) := Nat.not_le_of_gt
                  (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
                    (Nat.succ_le_succ (Nat.zero_le m3)))))
                exact False.elim (hFalse hAvailLe))
      straddledVarintCord (cordDrainState 0 0 none 3)
      ⟨Cursor.ofCord_wf straddledVarintCord, rfl, rfl⟩
  have hAd := v2_adequacy_bounded_post hInit hReach
  exact ⟨hAd.1, hAd.2.1, hAd.2.2.1⟩

end Anneal.Codec.CordChunks.Canaries

end
