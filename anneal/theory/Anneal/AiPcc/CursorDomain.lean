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
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.List.Basic
public import Anneal.AiPcc.BitArith
public import Anneal.AiPcc.Tnum
public import Anneal.AiPcc.WrappedInterval
public import Anneal.AiPcc.ReducedProduct

public section

namespace Anneal.AiPcc

/-!
# Relational Cursor and Varint-Step Domains (`Anneal.AiPcc.CursorDomain`)

Constructive Pass-1 relational abstract domains designed to compose with
`Anneal.AiPcc.ReducedProduct` (`AbsVal`, `WrappedInterval`, `Tnum`):

1. **Relational Cursor Abstract Domain (`CursorAbs`):** Tracks concrete buffer
   cursor states `(pos, len)` satisfying `pos ≤ len`, `posLo ≤ pos ≤ posHi`,
   `lenLo ≤ len ≤ lenHi`, and `remLo ≤ len - pos ≤ remHi` with sound lattice
   operations (`bot`, `top`, `init`, `le`, `join`), mutual `pos + rem = len`
   cross-reduction (`reduce`), branch availability refinement (`checkAvailTrue`,
   `checkAvailFalse`), checked cursor transfers (`advance`, `retract`), $O(1)$
   in-bounds discharge (`cursor_inBounds_of_remLo`), and sound projections into
   `AbsVal` (`toPosAbsVal`, `toLenAbsVal`, `toRemAbsVal`).
2. **Bounded Varint-Step Abstract Domain (`VarintAbs`):** Models LEB128
   decoding loops (`maxSteps = 5` for 32-bit, `maxSteps = 10` for 64-bit,
   `shift = 7 * step`) with sound `init`, `stepContinuation`, `stepTerminal`,
   `le`, `join`, `AbsVal` projections, shift-overflow freedom
   (`varintAbs_shift_lt_width`, `varintAbs_u32_shift_lt_32`,
   `varintAbs_u64_shift_lt_64`), and bounded termination
   (`varintAbs_steps_le_max`).
-/

/-! ## 1. Elementary `Nat` Helpers (Zero `omega`) -/

private theorem nat_max_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) :
    Nat.max a b ≤ c := by
  dsimp only [Nat.max]
  rw [Nat.max_def]
  cases Nat.lt_or_ge b a with
  | inl hlt => rw [ite_eq_right (Nat.not_le_of_gt hlt)]; exact ha
  | inr hle => rw [ite_eq_left hle]; exact hb

private theorem nat_sub_le_of_le_add_r {a b c : Nat} (h : a ≤ b + c) :
    a - c ≤ b := by
  have h1 := Nat.sub_le_sub_right h c
  rw [Nat.add_sub_cancel] at h1
  exact h1

private theorem nat_le_sub_of_add_le_r {a b c : Nat} (h : a + c ≤ b) :
    a ≤ b - c := by
  have h1 := Nat.sub_le_sub_right h c
  rw [Nat.add_sub_cancel] at h1
  exact h1

private theorem nat_sub_sub_eq_add_sub {pos len k : Nat}
    (hkPos : k ≤ pos) (hPosLen : pos ≤ len) :
    len - (pos - k) = (len - pos) + k := by
  have hSum1 : (len - pos + k) + (pos - k) = len := by
    rw [Nat.add_assoc, Nat.add_comm k (pos - k),
      Nat.sub_add_cancel hkPos, Nat.sub_add_cancel hPosLen]
  have hSum2 : (len - (pos - k)) + (pos - k) = len :=
    Nat.sub_add_cancel (Nat.le_trans (Nat.sub_le pos k) hPosLen)
  exact Nat.add_right_cancel (Eq.trans hSum2 hSum1.symm)

/-! ## 2. Relational Cursor Abstract Domain (`CursorAbs`) -/

/-- Relational abstract buffer cursor tracking intervals for position `pos`,
total length `len`, and remaining bytes `rem = len - pos`. -/
structure CursorAbs where
  posLo : Nat
  posHi : Nat
  lenLo : Nat
  lenHi : Nat
  remLo : Nat
  remHi : Nat
  isBot : Bool

/-- Concretization of `CursorAbs` over concrete buffer cursors `(pos, len)`. -/
@[expose] def CursorAbs.denote (c : CursorAbs) (pos len : Nat) : Prop :=
  c.isBot = false ∧
  pos ≤ len ∧
  c.posLo ≤ pos ∧ pos ≤ c.posHi ∧
  c.lenLo ≤ len ∧ len ≤ c.lenHi ∧
  c.remLo ≤ len - pos ∧ len - pos ≤ c.remHi

/-- Empty / unreachable cursor state. -/
@[expose] def CursorAbs.bot : CursorAbs :=
  ⟨1, 0, 1, 0, 1, 0, true⟩

/-- Top cursor state for buffers of length at most `maxLen`. -/
@[expose] def CursorAbs.top (maxLen : Nat) : CursorAbs :=
  ⟨0, maxLen, 0, maxLen, 0, maxLen, false⟩

/-- Initial cursor at position `0` in a buffer whose length lies in
`[lenLo, lenHi]`. Returns `.bot` when `lenLo > lenHi`. -/
@[expose] def CursorAbs.init (lenLo lenHi : Nat) : CursorAbs :=
  match Nat.ble lenLo lenHi with
  | true => ⟨0, 0, lenLo, lenHi, lenLo, lenHi, false⟩
  | false => CursorAbs.bot

/-- Relational cross-reduction enforcing `pos + rem = len` across all three
interval bounds (`posHi ≤ lenHi - remLo ≤ lenHi`, `remLo ≥ lenLo - posHi`,
etc.), returning `.bot` if any reduced interval becomes empty. -/
@[expose] def CursorAbs.reduce (c : CursorAbs) : CursorAbs :=
  match c.isBot with
  | true => CursorAbs.bot
  | false =>
    let posLo1 := Nat.max c.posLo (c.lenLo - c.remHi)
    let posHi1 := Nat.min c.posHi (c.lenHi - c.remLo)
    let lenLo1 := Nat.max c.lenLo (posLo1 + c.remLo)
    let lenHi1 := Nat.min c.lenHi (posHi1 + c.remHi)
    let remLo1 := Nat.max c.remLo (lenLo1 - posHi1)
    let remHi1 := Nat.min c.remHi (lenHi1 - posLo1)
    match Nat.ble posLo1 posHi1 && Nat.ble lenLo1 lenHi1 &&
        Nat.ble remLo1 remHi1 with
    | true => ⟨posLo1, posHi1, lenLo1, lenHi1, remLo1, remHi1, false⟩
    | false => CursorAbs.bot

/-- Decidable partial order `a ⊑ b` on `CursorAbs`. -/
@[expose] def CursorAbs.le (a b : CursorAbs) : Bool :=
  match a.isBot with
  | true => true
  | false =>
    match b.isBot with
    | true => false
    | false =>
      Nat.ble b.posLo a.posLo && Nat.ble a.posHi b.posHi &&
      Nat.ble b.lenLo a.lenLo && Nat.ble a.lenHi b.lenHi &&
      Nat.ble b.remLo a.remLo && Nat.ble a.remHi b.remHi

/-- Reduced least upper bound `a ⊔ b` on `CursorAbs`. -/
@[expose] def CursorAbs.join (a b : CursorAbs) : CursorAbs :=
  match a.isBot, b.isBot with
  | true, _ => b
  | _, true => a
  | false, false =>
    CursorAbs.reduce
      ⟨ Nat.min a.posLo b.posLo
      , Nat.max a.posHi b.posHi
      , Nat.min a.lenLo b.lenLo
      , Nat.max a.lenHi b.lenHi
      , Nat.min a.remLo b.remLo
      , Nat.max a.remHi b.remHi
      , false ⟩

/-- Soundness of `CursorAbs.bot` (denotes no concrete cursor). -/
theorem cursor_bot_sound {pos len : Nat} : ¬ CursorAbs.bot.denote pos len := by
  intro h
  have hF : true = false := h.1
  nomatch hF

/-- Soundness of `CursorAbs.top`. -/
theorem cursor_top_sound {maxLen pos len : Nat}
    (hPosLen : pos ≤ len) (hLenMax : len ≤ maxLen) :
    (CursorAbs.top maxLen).denote pos len :=
  ⟨rfl, hPosLen,
    Nat.zero_le pos, Nat.le_trans hPosLen hLenMax,
    Nat.zero_le len, hLenMax,
    Nat.zero_le (len - pos), Nat.le_trans (Nat.sub_le len pos) hLenMax⟩

/-- Soundness of `CursorAbs.init`. -/
theorem cursor_init_sound {lenLo lenHi len : Nat}
    (hLo : lenLo ≤ len) (hHi : len ≤ lenHi) :
    (CursorAbs.init lenLo lenHi).denote 0 len := by
  dsimp only [CursorAbs.init]
  rw [Nat.ble_eq_true_of_le (Nat.le_trans hLo hHi)]
  refine ⟨rfl, Nat.zero_le len, Nat.le_refl 0, Nat.le_refl 0, hLo, hHi, ?_, ?_⟩
  · rw [Nat.sub_zero]; exact hLo
  · rw [Nat.sub_zero]; exact hHi

/-- Soundness of relational cross-reduction `CursorAbs.reduce`. -/
theorem cursor_reduce_sound {c : CursorAbs} {pos len : Nat}
    (hc : c.denote pos len) : c.reduce.denote pos len := by
  let ⟨hBot, hPosLen, hPosLo, hPosHi, hLenLo, hLenHi, hRemLo, hRemHi⟩ := hc
  dsimp only [CursorAbs.reduce]
  rw [hBot]
  dsimp only
  have hSumEq : pos + (len - pos) = len := by
    rw [Nat.add_comm]; exact Nat.sub_add_cancel hPosLen
  have hPosLo1 : Nat.max c.posLo (c.lenLo - c.remHi) ≤ pos := by
    apply nat_max_le hPosLo
    apply nat_sub_le_of_le_add_r
    have h1 : len ≤ pos + c.remHi := by
      rw [← hSumEq]; exact Nat.add_le_add_left hRemHi pos
    exact Nat.le_trans hLenLo h1
  have hPosHi1 : pos ≤ Nat.min c.posHi (c.lenHi - c.remLo) := by
    apply nat_le_min hPosHi
    apply nat_le_sub_of_add_le_r
    have h1 : pos + c.remLo ≤ len := by
      rw [← hSumEq]; exact Nat.add_le_add_left hRemLo pos
    exact Nat.le_trans h1 hLenHi
  have hLenLo1 : Nat.max c.lenLo
      (Nat.max c.posLo (c.lenLo - c.remHi) + c.remLo) ≤ len := by
    apply nat_max_le hLenLo
    rw [← hSumEq]
    exact Nat.add_le_add hPosLo1 hRemLo
  have hLenHi1 : len ≤ Nat.min c.lenHi
      (Nat.min c.posHi (c.lenHi - c.remLo) + c.remHi) := by
    apply nat_le_min hLenHi
    rw [← hSumEq]
    exact Nat.add_le_add hPosHi1 hRemHi
  have hRemLo1 :
      Nat.max c.remLo
        (Nat.max c.lenLo (Nat.max c.posLo (c.lenLo - c.remHi) + c.remLo) -
          Nat.min c.posHi (c.lenHi - c.remLo)) ≤ len - pos := by
    apply nat_max_le hRemLo
    apply nat_sub_le_of_le_add_r
    have h1 := Nat.add_le_add_left hPosHi1 (len - pos)
    rw [Nat.add_comm (len - pos) pos, hSumEq] at h1
    exact Nat.le_trans hLenLo1 h1
  have hRemHi1 :
      len - pos ≤
        Nat.min c.remHi
          (Nat.min c.lenHi (Nat.min c.posHi (c.lenHi - c.remLo) + c.remHi) -
            Nat.max c.posLo (c.lenLo - c.remHi)) := by
    apply nat_le_min hRemHi
    apply nat_le_sub_of_add_le_r
    have h1 := Nat.add_le_add_left hPosLo1 (len - pos)
    rw [Nat.add_comm (len - pos) pos, hSumEq] at h1
    exact Nat.le_trans h1 hLenHi1
  have hOk :
      (Nat.ble (Nat.max c.posLo (c.lenLo - c.remHi))
         (Nat.min c.posHi (c.lenHi - c.remLo)) &&
       Nat.ble (Nat.max c.lenLo (Nat.max c.posLo (c.lenLo - c.remHi) + c.remLo))
         (Nat.min c.lenHi (Nat.min c.posHi (c.lenHi - c.remLo) + c.remHi)) &&
       Nat.ble
         (Nat.max c.remLo
           (Nat.max c.lenLo (Nat.max c.posLo (c.lenLo - c.remHi) + c.remLo) -
             Nat.min c.posHi (c.lenHi - c.remLo)))
         (Nat.min c.remHi
           (Nat.min c.lenHi (Nat.min c.posHi (c.lenHi - c.remLo) + c.remHi) -
             Nat.max c.posLo (c.lenLo - c.remHi)))) = true := by
    rw [Nat.ble_eq_true_of_le (Nat.le_trans hPosLo1 hPosHi1),
        Nat.ble_eq_true_of_le (Nat.le_trans hLenLo1 hLenHi1),
        Nat.ble_eq_true_of_le (Nat.le_trans hRemLo1 hRemHi1)]
    rfl
  rw [hOk]
  exact ⟨rfl, hPosLen, hPosLo1, hPosHi1, hLenLo1, hLenHi1, hRemLo1, hRemHi1⟩

/-- Soundness of `CursorAbs.le`. -/
theorem cursor_le_sound {a b : CursorAbs} {pos len : Nat}
    (hLe : CursorAbs.le a b = true) (ha : a.denote pos len) :
    b.denote pos len := by
  let ⟨haBot, hPosLen, haPosLo, haPosHi, haLenLo, haLenHi, haRemLo, haRemHi⟩ := ha
  dsimp only [CursorAbs.le] at hLe
  rw [haBot] at hLe
  cases hbBot : b.isBot with
  | true => rw [hbBot] at hLe; nomatch hLe
  | false =>
    rw [hbBot] at hLe
    have h12345 := bool_and_true_left hLe
    have h1234 := bool_and_true_left h12345
    have h123 := bool_and_true_left h1234
    have h12 := bool_and_true_left h123
    exact ⟨hbBot, hPosLen,
      Nat.le_trans (Nat.le_of_ble_eq_true (bool_and_true_left h12)) haPosLo,
      Nat.le_trans haPosHi (Nat.le_of_ble_eq_true (bool_and_true_right h12)),
      Nat.le_trans (Nat.le_of_ble_eq_true (bool_and_true_right h123)) haLenLo,
      Nat.le_trans haLenHi (Nat.le_of_ble_eq_true (bool_and_true_right h1234)),
      Nat.le_trans (Nat.le_of_ble_eq_true (bool_and_true_right h12345)) haRemLo,
      Nat.le_trans haRemHi (Nat.le_of_ble_eq_true (bool_and_true_right hLe))⟩

/-- Left upper-bound soundness of `CursorAbs.join`. -/
theorem cursor_join_sound_left {a b : CursorAbs} {pos len : Nat}
    (ha : a.denote pos len) : (CursorAbs.join a b).denote pos len := by
  dsimp only [CursorAbs.join]
  rw [ha.1]
  cases hbBot : b.isBot with
  | true => exact ha
  | false =>
    apply cursor_reduce_sound
    let ⟨_, hPosLen, hPosLo, hPosHi, hLenLo, hLenHi, hRemLo, hRemHi⟩ := ha
    exact ⟨rfl, hPosLen,
      Nat.le_trans (nat_min_le_left _ _) hPosLo,
      Nat.le_trans hPosHi (nat_le_max_left _ _),
      Nat.le_trans (nat_min_le_left _ _) hLenLo,
      Nat.le_trans hLenHi (nat_le_max_left _ _),
      Nat.le_trans (nat_min_le_left _ _) hRemLo,
      Nat.le_trans hRemHi (nat_le_max_left _ _)⟩

/-- Right upper-bound soundness of `CursorAbs.join`. -/
theorem cursor_join_sound_right {a b : CursorAbs} {pos len : Nat}
    (hb : b.denote pos len) : (CursorAbs.join a b).denote pos len := by
  dsimp only [CursorAbs.join]
  cases haBot : a.isBot with
  | true => exact hb
  | false =>
    rw [hb.1]
    apply cursor_reduce_sound
    let ⟨_, hPosLen, hPosLo, hPosHi, hLenLo, hLenHi, hRemLo, hRemHi⟩ := hb
    exact ⟨rfl, hPosLen,
      Nat.le_trans (nat_min_le_right _ _) hPosLo,
      Nat.le_trans hPosHi (nat_le_max_right _ _),
      Nat.le_trans (nat_min_le_right _ _) hLenLo,
      Nat.le_trans hLenHi (nat_le_max_right _ _),
      Nat.le_trans (nat_min_le_right _ _) hRemLo,
      Nat.le_trans hRemHi (nat_le_max_right _ _)⟩

/-! ## 3. Cursor Branch Refinements and Checked Transfers -/

/-- Branch refinement for the true arm of `len - pos >= k`. -/
@[expose] def CursorAbs.checkAvailTrue (c : CursorAbs) (k : Nat) : CursorAbs :=
  match c.isBot with
  | true => CursorAbs.bot
  | false => CursorAbs.reduce { c with remLo := Nat.max c.remLo k }

/-- Branch refinement for the false arm of `len - pos >= k` (`len - pos < k`).
-/
@[expose] def CursorAbs.checkAvailFalse (c : CursorAbs) (k : Nat) : CursorAbs :=
  match c.isBot with
  | true => CursorAbs.bot
  | false =>
    match k with
    | 0 => CursorAbs.bot
    | k' + 1 => CursorAbs.reduce { c with remHi := Nat.min c.remHi k' }

/-- Checked forward cursor advance by `k` bytes: requires `k ≤ c.remLo`,
returning `none` (fail-closed) when available bytes are not statically
guaranteed. -/
@[expose] def CursorAbs.advance (c : CursorAbs) (k : Nat) : Option CursorAbs :=
  match c.isBot with
  | true => none
  | false =>
    match Nat.ble k c.remLo with
    | false => none
    | true =>
      some (CursorAbs.reduce
        { c with
          posLo := c.posLo + k
          posHi := c.posHi + k
          remLo := c.remLo - k
          remHi := c.remHi - k })

/-- Checked backward cursor retraction by `k` bytes: requires `k ≤ c.posLo`,
returning `none` (fail-closed) when `pos ≥ k` is not statically guaranteed. -/
@[expose] def CursorAbs.retract (c : CursorAbs) (k : Nat) : Option CursorAbs :=
  match c.isBot with
  | true => none
  | false =>
    match Nat.ble k c.posLo with
    | false => none
    | true =>
      some (CursorAbs.reduce
        { c with
          posLo := c.posLo - k
          posHi := c.posHi - k
          remLo := c.remLo + k
          remHi := c.remHi + k })

/-- $O(1)$ slice/pointer bounds discharge from `CursorAbs.remLo`: whenever
`k ≤ c.remLo`, `pos + k ≤ len`. -/
theorem cursor_inBounds_of_remLo {c : CursorAbs} {pos len k : Nat}
    (hc : c.denote pos len) (hk : k ≤ c.remLo) : pos + k ≤ len := by
  have hkRem : k ≤ len - pos := Nat.le_trans hk hc.2.2.2.2.2.2.1
  have h1 := Nat.add_le_add_left hkRem pos
  rw [Nat.add_comm pos (len - pos), Nat.sub_add_cancel hc.2.1] at h1
  exact h1

/-- Soundness of `CursorAbs.checkAvailTrue`. -/
theorem cursor_checkAvailTrue_sound {c : CursorAbs} {pos len k : Nat}
    (hc : c.denote pos len) (hAvail : k ≤ len - pos) :
    (c.checkAvailTrue k).denote pos len := by
  dsimp only [CursorAbs.checkAvailTrue]
  rw [hc.1]
  apply cursor_reduce_sound
  let ⟨_, hPosLen, hPosLo, hPosHi, hLenLo, hLenHi, hRemLo, hRemHi⟩ := hc
  exact ⟨rfl, hPosLen, hPosLo, hPosHi, hLenLo, hLenHi,
    nat_max_le hRemLo hAvail, hRemHi⟩

/-- Soundness of `CursorAbs.checkAvailFalse`. -/
theorem cursor_checkAvailFalse_sound {c : CursorAbs} {pos len k : Nat}
    (hc : c.denote pos len) (hShort : len - pos < k) :
    (c.checkAvailFalse k).denote pos len := by
  dsimp only [CursorAbs.checkAvailFalse]
  rw [hc.1]
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ hShort)
  | succ k' =>
    apply cursor_reduce_sound
    let ⟨_, hPosLen, hPosLo, hPosHi, hLenLo, hLenHi, hRemLo, hRemHi⟩ := hc
    exact ⟨rfl, hPosLen, hPosLo, hPosHi, hLenLo, hLenHi,
      hRemLo, nat_le_min hRemHi (Nat.le_of_lt_succ hShort)⟩

/-- Soundness of `CursorAbs.advance`: guarantees `pos + k ≤ len` (zero
out-of-bounds or overflow past `len`) and concretization of `(pos + k, len)`.
-/
theorem cursor_advance_sound {c c' : CursorAbs} {pos len k : Nat}
    (hc : c.denote pos len) (hAdv : c.advance k = some c') :
    pos + k ≤ len ∧ c'.denote (pos + k) len := by
  dsimp only [CursorAbs.advance] at hAdv
  rw [hc.1] at hAdv
  cases hBle : Nat.ble k c.remLo with
  | false => rw [hBle] at hAdv; nomatch hAdv
  | true =>
    rw [hBle] at hAdv
    injection hAdv with hEq
    subst hEq
    have hkLe : k ≤ c.remLo := Nat.le_of_ble_eq_true hBle
    have hInBnd : pos + k ≤ len := cursor_inBounds_of_remLo hc hkLe
    refine ⟨hInBnd, ?_⟩
    apply cursor_reduce_sound
    let ⟨_, _, hPosLo, hPosHi, hLenLo, hLenHi, hRemLo, hRemHi⟩ := hc
    refine ⟨rfl, hInBnd,
      Nat.add_le_add_right hPosLo k, Nat.add_le_add_right hPosHi k,
      hLenLo, hLenHi, ?_, ?_⟩
    · rw [Nat.sub_add_eq]; exact Nat.sub_le_sub_right hRemLo k
    · rw [Nat.sub_add_eq]; exact Nat.sub_le_sub_right hRemHi k

/-- Unsigned `w`-bit overflow freedom for `CursorAbs.advance` whenever
`c.lenHi < 2^w`. -/
theorem cursor_advance_no_overflow {c c' : CursorAbs} {pos len k w : Nat}
    (hc : c.denote pos len) (hAdv : c.advance k = some c')
    (hCap : c.lenHi < modPow2 w) :
    pos + k < modPow2 w := by
  have hInBnd := (cursor_advance_sound hc hAdv).1
  exact Nat.lt_of_le_of_lt (Nat.le_trans hInBnd hc.2.2.2.2.2.1) hCap

/-- Soundness of `CursorAbs.retract`: guarantees `k ≤ pos` (zero underflow),
`pos - k ≤ len`, and concretization of `(pos - k, len)`. -/
theorem cursor_retract_sound {c c' : CursorAbs} {pos len k : Nat}
    (hc : c.denote pos len) (hRet : c.retract k = some c') :
    k ≤ pos ∧ pos - k ≤ len ∧ c'.denote (pos - k) len := by
  dsimp only [CursorAbs.retract] at hRet
  rw [hc.1] at hRet
  cases hBle : Nat.ble k c.posLo with
  | false => rw [hBle] at hRet; nomatch hRet
  | true =>
    rw [hBle] at hRet
    injection hRet with hEq
    subst hEq
    have hkLe : k ≤ c.posLo := Nat.le_of_ble_eq_true hBle
    have hkPos : k ≤ pos := Nat.le_trans hkLe hc.2.2.1
    have hPosSubLen : pos - k ≤ len := Nat.le_trans (Nat.sub_le pos k) hc.2.1
    refine ⟨hkPos, hPosSubLen, ?_⟩
    apply cursor_reduce_sound
    let ⟨_, hPosLen, hPosLo, hPosHi, hLenLo, hLenHi, hRemLo, hRemHi⟩ := hc
    refine ⟨rfl, hPosSubLen,
      Nat.sub_le_sub_right hPosLo k, Nat.sub_le_sub_right hPosHi k,
      hLenLo, hLenHi, ?_, ?_⟩
    · rw [nat_sub_sub_eq_add_sub hkPos hPosLen]
      exact Nat.add_le_add_right hRemLo k
    · rw [nat_sub_sub_eq_add_sub hkPos hPosLen]
      exact Nat.add_le_add_right hRemHi k

/-! ## 4. Projection Bridge to `Anneal.AiPcc.ReducedProduct.AbsVal` -/

/-- Project a non-negative `Nat` interval `[lo, hi]` into a reduced `w`-bit
`AbsVal`. Falls back soundly to `AbsVal.topInit w` when `hi ≥ 2^w`. -/
@[expose] def intervalToAbsVal (w lo hi : Nat) : AbsVal :=
  match validWidth w with
  | false => AbsVal.bot
  | true =>
    match Nat.ble lo hi && Nat.blt hi (modPow2 w) with
    | true => reduceAbsVal w ⟨.init, Tnum.top w, .iv lo hi, .top⟩
    | false => AbsVal.topInit w

/-- Soundness of `intervalToAbsVal` at bitwidth `w`. -/
theorem intervalToAbsVal_sound {w lo hi x : Nat}
    (hw : validWidth w = true)
    (hLo : lo ≤ x) (hHi : x ≤ hi) (hxLt : x < modPow2 w) :
    (intervalToAbsVal w lo hi).denote w (some x) := by
  dsimp only [intervalToAbsVal]
  rw [hw]
  dsimp only
  cases hFit : Nat.ble lo hi && Nat.blt hi (modPow2 w) with
  | false =>
    exact ⟨⟨x, rfl, hxLt⟩, tnum_top_sound hxLt, hxLt, trivial⟩
  | true =>
    have hLoHi : lo ≤ hi := Nat.le_of_ble_eq_true (bool_and_true_left hFit)
    have hHiLt : hi < modPow2 w := lt_of_blt_true (bool_and_true_right hFit)
    have hLoLt : lo < modPow2 w := Nat.lt_of_le_of_lt hLoHi hHiLt
    apply reduceAbsVal_sound hw
    refine ⟨⟨x, rfl, hxLt⟩, tnum_top_sound hxLt, ?_, trivial⟩
    refine ⟨hLoLt, hHiLt, hxLt, ?_⟩
    rw [Nat.ble_eq_true_of_le hLoHi]
    exact ⟨hLo, hHi⟩

/-- Project cursor position `pos` into `AbsVal` at width `w`. -/
@[expose] def CursorAbs.toPosAbsVal (w : Nat) (c : CursorAbs) : AbsVal :=
  match c.isBot with
  | true => AbsVal.bot
  | false => intervalToAbsVal w c.posLo c.posHi

/-- Project buffer length `len` into `AbsVal` at width `w`. -/
@[expose] def CursorAbs.toLenAbsVal (w : Nat) (c : CursorAbs) : AbsVal :=
  match c.isBot with
  | true => AbsVal.bot
  | false => intervalToAbsVal w c.lenLo c.lenHi

/-- Project remaining length `len - pos` into `AbsVal` at width `w`. -/
@[expose] def CursorAbs.toRemAbsVal (w : Nat) (c : CursorAbs) : AbsVal :=
  match c.isBot with
  | true => AbsVal.bot
  | false => intervalToAbsVal w c.remLo c.remHi

/-- Soundness of `CursorAbs.toPosAbsVal`. -/
theorem cursor_toPosAbsVal_sound {w pos len : Nat} {c : CursorAbs}
    (hw : validWidth w = true) (hc : c.denote pos len)
    (hLt : pos < modPow2 w) :
    (c.toPosAbsVal w).denote w (some pos) := by
  dsimp only [CursorAbs.toPosAbsVal]
  rw [hc.1]
  exact intervalToAbsVal_sound hw hc.2.2.1 hc.2.2.2.1 hLt

/-- Soundness of `CursorAbs.toLenAbsVal`. -/
theorem cursor_toLenAbsVal_sound {w pos len : Nat} {c : CursorAbs}
    (hw : validWidth w = true) (hc : c.denote pos len)
    (hLt : len < modPow2 w) :
    (c.toLenAbsVal w).denote w (some len) := by
  dsimp only [CursorAbs.toLenAbsVal]
  rw [hc.1]
  exact intervalToAbsVal_sound hw hc.2.2.2.2.1 hc.2.2.2.2.2.1 hLt

/-- Soundness of `CursorAbs.toRemAbsVal`. -/
theorem cursor_toRemAbsVal_sound {w pos len : Nat} {c : CursorAbs}
    (hw : validWidth w = true) (hc : c.denote pos len)
    (hLt : len - pos < modPow2 w) :
    (c.toRemAbsVal w).denote w (some (len - pos)) := by
  dsimp only [CursorAbs.toRemAbsVal]
  rw [hc.1]
  exact intervalToAbsVal_sound hw hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2 hLt

/-- Bundled projection soundness when `c.lenHi < 2^w`: discharges `pos`, `len`,
and `len - pos` projections simultaneously. -/
theorem cursor_toAbsVal_all_sound {w pos len : Nat} {c : CursorAbs}
    (hw : validWidth w = true) (hc : c.denote pos len)
    (hLenHiLt : c.lenHi < modPow2 w) :
    (c.toPosAbsVal w).denote w (some pos) ∧
    (c.toLenAbsVal w).denote w (some len) ∧
    (c.toRemAbsVal w).denote w (some (len - pos)) := by
  have hLenLt : len < modPow2 w := Nat.lt_of_le_of_lt hc.2.2.2.2.2.1 hLenHiLt
  have hPosLt : pos < modPow2 w := Nat.lt_of_le_of_lt hc.2.1 hLenLt
  have hRemLt : len - pos < modPow2 w :=
    Nat.lt_of_le_of_lt (Nat.sub_le len pos) hLenLt
  exact ⟨cursor_toPosAbsVal_sound hw hc hPosLt,
    cursor_toLenAbsVal_sound hw hc hLenLt,
    cursor_toRemAbsVal_sound hw hc hRemLt⟩

/-! ## 5. Bounded Varint-Step Abstract Domain (`VarintAbs`) -/

/-- Abstract domain for LEB128 varint decoding loops tracking step range
`[stepLo, stepHi] ⊆ [0, maxSteps]`, bit-shift range `[shiftLo, shiftHi]` with
`shift = 7 * step`, and optional completion flag `done`. -/
structure VarintAbs where
  stepLo   : Nat
  stepHi   : Nat
  maxSteps : Nat
  shiftLo  : Nat
  shiftHi  : Nat
  done     : Option Bool
  isBot    : Bool

/-- Empty / unreachable varint-loop state. -/
@[expose] def VarintAbs.bot : VarintAbs :=
  ⟨1, 0, 0, 1, 0, none, true⟩

/-- Initial varint-loop state before byte `0` (`step = 0`, `shift = 0`,
`done = some false`). -/
@[expose] def VarintAbs.init (maxSteps : Nat) : VarintAbs :=
  ⟨0, 0, maxSteps, 0, 0, some false, false⟩

/-- Concretization of `VarintAbs` over concrete `(step, shift, isDone)`
states. -/
@[expose] def VarintAbs.denote (v : VarintAbs) (step shift : Nat)
    (isDone : Bool) : Prop :=
  v.isBot = false ∧
  step ≤ v.maxSteps ∧
  shift = 7 * step ∧
  v.stepLo ≤ step ∧ step ≤ v.stepHi ∧
  v.shiftLo ≤ shift ∧ shift ≤ v.shiftHi ∧
  match v.done with
  | none => True
  | some d => isDone = d

/-- True iff `done = some true` (explicit arms, zero `_sparseCasesOn`). -/
@[expose] def isDoneTrue : Option Bool → Bool
  | none => false
  | some false => false
  | some true => true

/-- Continuation transfer for a non-terminal LEB128 byte (`high bit = 1`):
refines `step < maxSteps`, increments `step` by `1` and `shift` by `7`, and
sets `done = some false`. Yields `.bot` whenever `stepLo ≥ maxSteps`,
`maxSteps = 0`, or `done = some true`. -/
@[expose] def VarintAbs.stepContinuation (v : VarintAbs) : VarintAbs :=
  match v.isBot with
  | true => VarintAbs.bot
  | false =>
    match isDoneTrue v.done with
    | true => VarintAbs.bot
    | false =>
      match v.maxSteps with
      | 0 => VarintAbs.bot
      | maxPrev + 1 =>
        let hiCap := Nat.min v.stepHi maxPrev
        match Nat.ble v.stepLo hiCap with
        | false => VarintAbs.bot
        | true =>
          let stepLo' := v.stepLo + 1
          let stepHi' := hiCap + 1
          let shiftLo' := Nat.max (v.shiftLo + 7) (7 * stepLo')
          let shiftHi' := Nat.min (v.shiftHi + 7) (7 * stepHi')
          match Nat.ble shiftLo' shiftHi' with
          | true =>
            ⟨stepLo', stepHi', maxPrev + 1, shiftLo', shiftHi',
              some false, false⟩
          | false => VarintAbs.bot

/-- Terminal transfer for the final LEB128 byte (`high bit = 0`): refines
`step < maxSteps` (so the shift applied to the final chunk stays strictly below
the bitwidth ceiling) and sets `done = some true`. Yields `.bot` whenever
`stepLo ≥ maxSteps`, `maxSteps = 0`, or `done = some true`. -/
@[expose] def VarintAbs.stepTerminal (v : VarintAbs) : VarintAbs :=
  match v.isBot with
  | true => VarintAbs.bot
  | false =>
    match isDoneTrue v.done with
    | true => VarintAbs.bot
    | false =>
      match v.maxSteps with
      | 0 => VarintAbs.bot
      | maxPrev + 1 =>
        let hiCap := Nat.min v.stepHi maxPrev
        match Nat.ble v.stepLo hiCap with
        | false => VarintAbs.bot
        | true =>
          let shiftLo' := Nat.max v.shiftLo (7 * v.stepLo)
          let shiftHi' := Nat.min v.shiftHi (7 * hiCap)
          match Nat.ble shiftLo' shiftHi' with
          | true =>
            ⟨v.stepLo, hiCap, maxPrev + 1, shiftLo', shiftHi',
              some true, false⟩
          | false => VarintAbs.bot

/-- Partial order on `Option Bool` (`some d ⊑ none`, `some d ⊑ some d`). -/
@[expose] def optBoolLe (a b : Option Bool) : Bool :=
  match b with
  | none => true
  | some db =>
    match a with
    | some da => da == db
    | none => false

/-- Join on `Option Bool`. -/
@[expose] def optBoolJoin (a b : Option Bool) : Option Bool :=
  match a, b with
  | some da, some db =>
    match da == db with
    | true => some da
    | false => none
  | _, _ => none

/-- Decidable partial order `a ⊑ b` on `VarintAbs`. -/
@[expose] def VarintAbs.le (a b : VarintAbs) : Bool :=
  match a.isBot with
  | true => true
  | false =>
    match b.isBot with
    | true => false
    | false =>
      Nat.ble a.maxSteps b.maxSteps &&
      Nat.ble b.stepLo a.stepLo && Nat.ble a.stepHi b.stepHi &&
      Nat.ble b.shiftLo a.shiftLo && Nat.ble a.shiftHi b.shiftHi &&
      optBoolLe a.done b.done

/-- Least upper bound `a ⊔ b` on `VarintAbs`. -/
@[expose] def VarintAbs.join (a b : VarintAbs) : VarintAbs :=
  match a.isBot, b.isBot with
  | true, _ => b
  | _, true => a
  | false, false =>
    ⟨ Nat.min a.stepLo b.stepLo
    , Nat.max a.stepHi b.stepHi
    , Nat.max a.maxSteps b.maxSteps
    , Nat.min a.shiftLo b.shiftLo
    , Nat.max a.shiftHi b.shiftHi
    , optBoolJoin a.done b.done
    , false ⟩

/-- Soundness of `VarintAbs.init`. -/
theorem varint_init_sound (maxSteps : Nat) :
    (VarintAbs.init maxSteps).denote 0 0 false :=
  ⟨rfl, Nat.zero_le maxSteps, rfl,
    Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, rfl⟩

/-- Soundness of `VarintAbs.stepContinuation`. -/
theorem varint_stepContinuation_sound {v : VarintAbs} {step shift : Nat}
    (hv : v.denote step shift false) (hLt : step < v.maxSteps) :
    v.stepContinuation.denote (step + 1) (shift + 7) false := by
  let ⟨hBot, _, hShiftEq, hStepLo, hStepHi, hShiftLo, hShiftHi, hDone⟩ := hv
  dsimp only [VarintAbs.stepContinuation]
  rw [hBot]
  have hDT : isDoneTrue v.done = false := by
    cases hD : v.done with
    | none => rfl
    | some b =>
      cases b with
      | false => rfl
      | true => rw [hD] at hDone; nomatch hDone
  rw [hDT]
  dsimp only
  cases hMax : v.maxSteps with
  | zero => rw [hMax] at hLt; exact False.elim (Nat.not_lt_zero _ hLt)
  | succ maxPrev =>
    dsimp only
    rw [hMax] at hLt
    have hStepLePrev : step ≤ maxPrev := Nat.le_of_lt_succ hLt
    have hStepLeCap : step ≤ Nat.min v.stepHi maxPrev :=
      nat_le_min hStepHi hStepLePrev
    have hBleCap : Nat.ble v.stepLo (Nat.min v.stepHi maxPrev) = true :=
      Nat.ble_eq_true_of_le (Nat.le_trans hStepLo hStepLeCap)
    rw [hBleCap]
    dsimp only
    have hShift' : shift + 7 = 7 * (step + 1) := by
      rw [hShiftEq, Nat.mul_succ]
    have hShiftLo' :
        Nat.max (v.shiftLo + 7) (7 * (v.stepLo + 1)) ≤ shift + 7 := by
      apply nat_max_le (Nat.add_le_add_right hShiftLo 7)
      rw [hShift']
      exact Nat.mul_le_mul_left 7 (Nat.succ_le_succ hStepLo)
    have hShiftHi' :
        shift + 7 ≤
          Nat.min (v.shiftHi + 7) (7 * (Nat.min v.stepHi maxPrev + 1)) := by
      apply nat_le_min (Nat.add_le_add_right hShiftHi 7)
      rw [hShift']
      exact Nat.mul_le_mul_left 7 (Nat.succ_le_succ hStepLeCap)
    rw [Nat.ble_eq_true_of_le (Nat.le_trans hShiftLo' hShiftHi')]
    exact ⟨rfl, Nat.succ_le_succ hStepLePrev, hShift',
      Nat.succ_le_succ hStepLo, Nat.succ_le_succ hStepLeCap,
      hShiftLo', hShiftHi', rfl⟩

/-- Soundness of `VarintAbs.stepTerminal`. -/
theorem varint_stepTerminal_sound {v : VarintAbs} {step shift : Nat}
    (hv : v.denote step shift false) (hLt : step < v.maxSteps) :
    v.stepTerminal.denote step shift true := by
  let ⟨hBot, _, hShiftEq, hStepLo, hStepHi, hShiftLo, hShiftHi, hDone⟩ := hv
  dsimp only [VarintAbs.stepTerminal]
  rw [hBot]
  have hDT : isDoneTrue v.done = false := by
    cases hD : v.done with
    | none => rfl
    | some b =>
      cases b with
      | false => rfl
      | true => rw [hD] at hDone; nomatch hDone
  rw [hDT]
  dsimp only
  cases hMax : v.maxSteps with
  | zero => rw [hMax] at hLt; exact False.elim (Nat.not_lt_zero _ hLt)
  | succ maxPrev =>
    dsimp only
    rw [hMax] at hLt
    have hStepLePrev : step ≤ maxPrev := Nat.le_of_lt_succ hLt
    have hStepLeCap : step ≤ Nat.min v.stepHi maxPrev :=
      nat_le_min hStepHi hStepLePrev
    have hBleCap : Nat.ble v.stepLo (Nat.min v.stepHi maxPrev) = true :=
      Nat.ble_eq_true_of_le (Nat.le_trans hStepLo hStepLeCap)
    rw [hBleCap]
    dsimp only
    have hShiftLo' : Nat.max v.shiftLo (7 * v.stepLo) ≤ shift := by
      apply nat_max_le hShiftLo
      rw [hShiftEq]
      exact Nat.mul_le_mul_left 7 hStepLo
    have hShiftHi' : shift ≤ Nat.min v.shiftHi (7 * Nat.min v.stepHi maxPrev) := by
      apply nat_le_min hShiftHi
      rw [hShiftEq]
      exact Nat.mul_le_mul_left 7 hStepLeCap
    rw [Nat.ble_eq_true_of_le (Nat.le_trans hShiftLo' hShiftHi')]
    exact ⟨rfl, Nat.le_of_lt hLt, hShiftEq,
      hStepLo, hStepLeCap, hShiftLo', hShiftHi', rfl⟩

/-- Soundness of `VarintAbs.le`. -/
theorem varint_le_sound {a b : VarintAbs} {step shift : Nat} {isDone : Bool}
    (hLe : VarintAbs.le a b = true) (ha : a.denote step shift isDone) :
    b.denote step shift isDone := by
  let ⟨haBot, haMax, hShiftEq, haStepLo, haStepHi, haShiftLo, haShiftHi, haDone⟩ := ha
  dsimp only [VarintAbs.le] at hLe
  rw [haBot] at hLe
  cases hbBot : b.isBot with
  | true => rw [hbBot] at hLe; nomatch hLe
  | false =>
    rw [hbBot] at hLe
    have h12345 := bool_and_true_left hLe
    have h1234 := bool_and_true_left h12345
    have h123 := bool_and_true_left h1234
    have h12 := bool_and_true_left h123
    have hDoneLe : optBoolLe a.done b.done = true := bool_and_true_right hLe
    refine ⟨hbBot,
      Nat.le_trans haMax (Nat.le_of_ble_eq_true (bool_and_true_left h12)),
      hShiftEq,
      Nat.le_trans (Nat.le_of_ble_eq_true (bool_and_true_right h12)) haStepLo,
      Nat.le_trans haStepHi (Nat.le_of_ble_eq_true (bool_and_true_right h123)),
      Nat.le_trans (Nat.le_of_ble_eq_true (bool_and_true_right h1234)) haShiftLo,
      Nat.le_trans haShiftHi (Nat.le_of_ble_eq_true (bool_and_true_right h12345)),
      ?_⟩
    cases hbd : b.done with
    | none => exact trivial
    | some db =>
      rw [hbd] at hDoneLe
      cases had : a.done with
      | none => rw [had] at hDoneLe; nomatch hDoneLe
      | some da =>
        rw [had] at hDoneLe haDone
        dsimp only [optBoolLe] at hDoneLe
        have hEqB : da = db := by
          cases da <;> cases db <;> first | rfl | nomatch hDoneLe
        rw [haDone, hEqB]

/-- Left upper-bound soundness of `VarintAbs.join`. -/
theorem varint_join_sound_left {a b : VarintAbs} {step shift : Nat}
    {isDone : Bool} (ha : a.denote step shift isDone) :
    (VarintAbs.join a b).denote step shift isDone := by
  dsimp only [VarintAbs.join]
  rw [ha.1]
  cases hbBot : b.isBot with
  | true => exact ha
  | false =>
    let ⟨_, haMax, hShiftEq, haStepLo, haStepHi, haShiftLo, haShiftHi, haDone⟩ := ha
    refine ⟨rfl,
      Nat.le_trans haMax (nat_le_max_left _ _),
      hShiftEq,
      Nat.le_trans (nat_min_le_left _ _) haStepLo,
      Nat.le_trans haStepHi (nat_le_max_left _ _),
      Nat.le_trans (nat_min_le_left _ _) haShiftLo,
      Nat.le_trans haShiftHi (nat_le_max_left _ _),
      ?_⟩
    cases had : a.done with
    | none => exact trivial
    | some da =>
      cases hbd : b.done with
      | none => exact trivial
      | some db =>
        rw [had] at haDone
        dsimp only [optBoolJoin]
        cases hEq : (da == db) with
        | false => exact trivial
        | true => exact haDone

/-- Right upper-bound soundness of `VarintAbs.join`. -/
theorem varint_join_sound_right {a b : VarintAbs} {step shift : Nat}
    {isDone : Bool} (hb : b.denote step shift isDone) :
    (VarintAbs.join a b).denote step shift isDone := by
  dsimp only [VarintAbs.join]
  cases haBot : a.isBot with
  | true => exact hb
  | false =>
    rw [hb.1]
    let ⟨_, hbMax, hShiftEq, hbStepLo, hbStepHi, hbShiftLo, hbShiftHi, hbDone⟩ := hb
    refine ⟨rfl,
      Nat.le_trans hbMax (nat_le_max_right _ _),
      hShiftEq,
      Nat.le_trans (nat_min_le_right _ _) hbStepLo,
      Nat.le_trans hbStepHi (nat_le_max_right _ _),
      Nat.le_trans (nat_min_le_right _ _) hbShiftLo,
      Nat.le_trans hbShiftHi (nat_le_max_right _ _),
      ?_⟩
    cases had : a.done with
    | none => exact trivial
    | some da =>
      cases hbd : b.done with
      | none => exact trivial
      | some db =>
        rw [hbd] at hbDone
        dsimp only [optBoolJoin]
        cases hEq : (da == db) with
        | false => exact trivial
        | true =>
          have hDaDb : da = db := by
            cases da <;> cases db <;> first | rfl | nomatch hEq
          rw [hbDone, hDaDb]

/-! ## 6. Shift-Overflow Freedom and Bounded Termination Theorems -/

/-- Bounded step-count theorem (`varintAbs_steps_le_max`): every concrete state
admitted by `v : VarintAbs` satisfies `step ≤ v.maxSteps`. -/
theorem varintAbs_steps_le_max {v : VarintAbs} {step shift : Nat}
    {isDone : Bool} (hv : v.denote step shift isDone) :
    step ≤ v.maxSteps :=
  hv.2.1

/-- General shift-overflow freedom theorem (`varintAbs_shift_lt_width`): when a
concrete step satisfies `step < v.maxSteps` and `7 * (v.maxSteps - 1) < width`,
the bit-shift amount `shift` is strictly less than `width`. -/
theorem varintAbs_shift_lt_width {v : VarintAbs} {step shift width : Nat}
    {isDone : Bool} (hv : v.denote step shift isDone)
    (hStepLt : step < v.maxSteps)
    (hWidth : 7 * (v.maxSteps - 1) < width) :
    shift < width := by
  have hLePrev : step ≤ v.maxSteps - 1 := by
    cases hM : v.maxSteps with
    | zero => rw [hM] at hStepLt; exact False.elim (Nat.not_lt_zero _ hStepLt)
    | succ m' =>
      rw [hM] at hStepLt
      exact Nat.le_of_lt_succ hStepLt
  have hShiftLe : shift ≤ 7 * (v.maxSteps - 1) := by
    rw [hv.2.2.1]
    exact Nat.mul_le_mul_left 7 hLePrev
  exact Nat.lt_of_le_of_lt hShiftLe hWidth

/-- Upper-bound shift theorem from abstract `stepHi < v.maxSteps`: discharges
`shift < width` directly from the abstract state without an extra concrete
assumption. -/
theorem varintAbs_shift_lt_width_of_stepHi {v : VarintAbs}
    {step shift width : Nat} {isDone : Bool}
    (hv : v.denote step shift isDone)
    (hHiLt : v.stepHi < v.maxSteps)
    (hWidth : 7 * (v.maxSteps - 1) < width) :
    shift < width :=
  varintAbs_shift_lt_width hv (Nat.lt_of_le_of_lt hv.2.2.2.2.1 hHiLt) hWidth

/-- 32-bit LEB128 (`maxSteps = 5`) shift-overflow freedom: for every active
byte (`step < 5`), `shift < 32` (at most `28` before the final 4-bit chunk),
and `shift < 35` across all `step < 5` (`shift ≤ 35` for all `step ≤ 5`). -/
theorem varintAbs_u32_shift_lt_32 {v : VarintAbs} {step shift : Nat}
    {isDone : Bool} (hMax : v.maxSteps = 5)
    (hv : v.denote step shift isDone) (hStepLt : step < 5) :
    shift < 32 ∧ shift < 35 := by
  have hLtM : step < v.maxSteps := by rw [hMax]; exact hStepLt
  have h32 : shift < 32 :=
    varintAbs_shift_lt_width hv hLtM (by rw [hMax]; decide)
  have h35 : shift < 35 :=
    Nat.lt_trans h32 (by decide)
  exact ⟨h32, h35⟩

/-- 64-bit LEB128 (`maxSteps = 10`) shift-overflow freedom: for every active
byte (`step < 10`), `shift < 64` (at most `63` before the final 1-bit chunk),
and `shift < 70` across all `step < 10` (`shift ≤ 70` for all `step ≤ 10`). -/
theorem varintAbs_u64_shift_lt_64 {v : VarintAbs} {step shift : Nat}
    {isDone : Bool} (hMax : v.maxSteps = 10)
    (hv : v.denote step shift isDone) (hStepLt : step < 10) :
    shift < 64 ∧ shift < 70 := by
  have hLtM : step < v.maxSteps := by rw [hMax]; exact hStepLt
  have h64 : shift < 64 :=
    varintAbs_shift_lt_width hv hLtM (by rw [hMax]; decide)
  have h70 : shift < 70 :=
    Nat.lt_trans h64 (by decide)
  exact ⟨h64, h70⟩

/-- Project `VarintAbs` step counter into `AbsVal` at width `w`. -/
@[expose] def VarintAbs.toStepAbsVal (w : Nat) (v : VarintAbs) : AbsVal :=
  match v.isBot with
  | true => AbsVal.bot
  | false => intervalToAbsVal w v.stepLo v.stepHi

/-- Project `VarintAbs` shift amount into `AbsVal` at width `w`. -/
@[expose] def VarintAbs.toShiftAbsVal (w : Nat) (v : VarintAbs) : AbsVal :=
  match v.isBot with
  | true => AbsVal.bot
  | false => intervalToAbsVal w v.shiftLo v.shiftHi

/-- Soundness of `VarintAbs.toShiftAbsVal`. -/
theorem varint_toShiftAbsVal_sound {w step shift : Nat} {isDone : Bool}
    {v : VarintAbs} (hw : validWidth w = true)
    (hv : v.denote step shift isDone) (hLt : shift < modPow2 w) :
    (v.toShiftAbsVal w).denote w (some shift) := by
  dsimp only [VarintAbs.toShiftAbsVal]
  rw [hv.1]
  exact intervalToAbsVal_sound hw hv.2.2.2.2.2.1 hv.2.2.2.2.2.2.1 hLt

end Anneal.AiPcc

end
