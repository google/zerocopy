-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec
import Expected
import Anneal.MirWp

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

private theorem reachesUndefined_of_exec {p : Program} {q : Query} {fuel : Nat}
    (h : match initStateV2 p q with
         | .error _ => False
         | .ok s₀ =>
           execOutcomeStateV2 p (fun _ => False) (fun k => k = .undefined)
             fuel s₀) :
    ReachesResultV2 p q (.fault .undefined) := by
  cases h_init : initStateV2 p q with
  | error _ => rw [h_init] at h; exact False.elim h
  | ok s₀ =>
    rw [h_init] at h
    let ⟨s_end, res, h_reach, h_term, h_res⟩ :=
      exists_terminal_of_execOutcomeStateV2 h
    cases res with
    | step _ => exact False.elim h_res
    | done _ => exact False.elim h_res
    | fault k =>
      subst h_res
      unfold ReachesResultV2
      rw [h_init]
      exact ⟨s_end, h_reach, h_term⟩

theorem verify : Expected.claim := by
  have hTailOk :=
    spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 0)
      (q := Spec.qTailReadValid)
      (out := TerminalOut.returned ⟨Spec.u64Val 42, Spec.live4Shared⟩)
      (fuel := 16) rfl
  have hArrTailOk :=
    spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 1)
      (q := Spec.qArrTailReadValid)
      (out := TerminalOut.returned ⟨Spec.u64Val 43, Spec.live8SharedAlign2⟩)
      (fuel := 16) rfl
  have hHeadDangling :=
    spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 2)
      (q := Spec.qHeadReadDangling)
      (out := TerminalOut.returned ⟨Spec.u64Val 44, Spec.emptyMem⟩)
      (fuel := 16) rfl
  have hHeadLive :=
    spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 2)
      (q := Spec.qHeadReadLive)
      (out := TerminalOut.returned ⟨Spec.u64Val 44, Spec.live4Shared⟩)
      (fuel := 16) rfl
  have hHeadOnePast :=
    spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 2)
      (q := Spec.qHeadReadOnePast)
      (out := TerminalOut.returned ⟨Spec.u64Val 44, Spec.live4Mut⟩)
      (fuel := 16) rfl
  have hAddrAMisalignedConst :=
    spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 3)
      (q := Spec.qAddrAMisalignedConst)
      (out := TerminalOut.returned
        ⟨.ptr ⟨some 2, 1, .isize⟩, Spec.live8SharedAlign0⟩)
      (fuel := 16) rfl
  have hAddrAUndersized :=
    spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 3)
      (q := Spec.qAddrAUndersized)
      (out := TerminalOut.returned ⟨.ptr ⟨some 2, 0, .isize⟩, Spec.live4Shared⟩)
      (fuel := 16) rfl
  have hAddrAOnePast :=
    spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 3)
      (q := Spec.qAddrAOnePast)
      (out := TerminalOut.returned ⟨.ptr ⟨some 2, 4, .isize⟩, Spec.live4Mut⟩)
      (fuel := 16) rfl
  have hAddrADead :=
    spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 3)
      (q := Spec.qAddrADead)
      (out := TerminalOut.returned ⟨.ptr ⟨some 2, 0, .isize⟩, Spec.dead8Mut⟩)
      (fuel := 16) rfl
  have hAddrAMisalignedMut :=
    spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 4)
      (q := Spec.qAddrAMisalignedMut)
      (out := TerminalOut.returned
        ⟨.ptr ⟨some 2, 1, .isize⟩, Spec.live8MutAlign0⟩)
      (fuel := 16) rfl
  have hAddrBMisaligned :=
    spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 5)
      (q := Spec.qAddrBMisaligned)
      (out := TerminalOut.returned
        ⟨.ptr ⟨some 2, 5, .isize⟩, Spec.live8SharedAlign0⟩)
      (fuel := 16) rfl
  have hAddrArrElem :=
    spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 6)
      (q := Spec.qAddrArrElemMisaligned)
      (out := TerminalOut.returned
        ⟨.ptr ⟨some 2, 1, .isize⟩, Spec.live8SharedAlign0⟩)
      (fuel := 16) rfl
  have hReadFieldAValid :=
    spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 7)
      (q := Spec.qReadFieldAValid)
      (out := TerminalOut.returned ⟨Spec.u32Val 99, Spec.live4Written99⟩)
      (fuel := 16) rfl
  have hWriteFieldAUndersized :=
    spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 8)
      (q := Spec.qWriteFieldAUndersized)
      (out := TerminalOut.returned ⟨Spec.u32Val 99, Spec.live4Written99⟩)
      (fuel := 16) rfl
  have hWriteFieldAFull :=
    spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 8)
      (q := Spec.qWriteFieldAFull)
      (out := TerminalOut.returned ⟨Spec.u32Val 99, Spec.live8Written99⟩)
      (fuel := 16) rfl
  have hWriteTailZstValid :=
    spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 9)
      (q := Spec.qWriteTailZstValid)
      (out := TerminalOut.returned ⟨Spec.u64Val 55, Spec.live4Mut⟩)
      (fuel := 16) rfl
  have hWriteHeadZstDangling :=
    spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 10)
      (q := Spec.qWriteHeadZstDangling)
      (out := TerminalOut.returned ⟨Spec.u64Val 56, Spec.emptyMem⟩)
      (fuel := 16) rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      cases hBody
      refine ⟨rfl, rfl, fun q _ hSafe => ?_⟩
      have hEq : q = Spec.qTailReadValid := hSafe rfl
      subst hEq; exact hTailOk.1
    | succ d1 => cases d1 with
    | zero =>
      cases hBody
      refine ⟨rfl, rfl, fun q _ hSafe => ?_⟩
      have hEq : q = Spec.qArrTailReadValid := hSafe rfl
      subst hEq; exact hArrTailOk.1
    | succ d2 => cases d2 with
    | zero =>
      cases hBody
      refine ⟨rfl, rfl, fun q _ hSafe => ?_⟩
      have hDisj : q = Spec.qHeadReadDangling ∨
          q = Spec.qHeadReadLive ∨ q = Spec.qHeadReadOnePast := hSafe rfl
      cases hDisj with
      | inl h => subst h; exact hHeadDangling.1
      | inr h =>
        cases h with
        | inl h => subst h; exact hHeadLive.1
        | inr h => subst h; exact hHeadOnePast.1
    | succ d3 => cases d3 with
    | zero =>
      cases hBody
      refine ⟨rfl, rfl, fun q _ hSafe => ?_⟩
      have hDisj : q = Spec.qAddrAMisalignedConst ∨
          q = Spec.qAddrAUndersized ∨
          q = Spec.qAddrAOnePast ∨ q = Spec.qAddrADead := hSafe rfl
      cases hDisj with
      | inl h => subst h; exact hAddrAMisalignedConst.1
      | inr h =>
        cases h with
        | inl h => subst h; exact hAddrAUndersized.1
        | inr h =>
          cases h with
          | inl h => subst h; exact hAddrAOnePast.1
          | inr h => subst h; exact hAddrADead.1
    | succ d4 => cases d4 with
    | zero =>
      cases hBody
      refine ⟨rfl, rfl, fun q _ hSafe => ?_⟩
      have hEq : q = Spec.qAddrAMisalignedMut := hSafe rfl
      subst hEq; exact hAddrAMisalignedMut.1
    | succ d5 => cases d5 with
    | zero =>
      cases hBody
      refine ⟨rfl, rfl, fun q _ hSafe => ?_⟩
      have hEq : q = Spec.qAddrBMisaligned := hSafe rfl
      subst hEq; exact hAddrBMisaligned.1
    | succ d6 => cases d6 with
    | zero =>
      cases hBody
      refine ⟨rfl, rfl, fun q _ hSafe => ?_⟩
      have hEq : q = Spec.qAddrArrElemMisaligned := hSafe rfl
      subst hEq; exact hAddrArrElem.1
    | succ d7 => cases d7 with
    | zero =>
      cases hBody
      refine ⟨rfl, rfl, fun q _ hSafe => ?_⟩
      have hEq : q = Spec.qReadFieldAValid := hSafe rfl
      subst hEq; exact hReadFieldAValid.1
    | succ d8 => cases d8 with
    | zero =>
      cases hBody
      refine ⟨rfl, rfl, fun q _ hSafe => ?_⟩
      have hDisj : q = Spec.qWriteFieldAUndersized ∨
          q = Spec.qWriteFieldAFull := hSafe rfl
      cases hDisj with
      | inl h => subst h; exact hWriteFieldAUndersized.1
      | inr h => subst h; exact hWriteFieldAFull.1
    | succ d9 => cases d9 with
    | zero =>
      cases hBody
      refine ⟨rfl, rfl, fun q _ hSafe => ?_⟩
      have hEq : q = Spec.qWriteTailZstValid := hSafe rfl
      subst hEq; exact hWriteTailZstValid.1
    | succ d10 => cases d10 with
    | zero =>
      cases hBody
      refine ⟨rfl, rfl, fun q _ hSafe => ?_⟩
      have hEq : q = Spec.qWriteHeadZstDangling := hSafe rfl
      subst hEq; exact hWriteHeadZstDangling.1
    | succ _ => cases hBody
  · refine ⟨hTailOk.2.1, ?_, ?_, ?_, ?_,
      hArrTailOk.2.1, ?_,
      hHeadDangling.2.1, hHeadLive.2.1, hHeadOnePast.2.1,
      hAddrAMisalignedConst.2.1, hAddrAUndersized.2.1,
      hAddrAOnePast.2.1, hAddrADead.2.1,
      hAddrAMisalignedMut.2.1, hAddrBMisaligned.2.1, ?_,
      hAddrArrElem.2.1, hReadFieldAValid.2.1, ?_,
      hWriteFieldAUndersized.2.1, hWriteFieldAFull.2.1, ?_,
      hWriteTailZstValid.2.1, ?_, hWriteHeadZstDangling.2.1, trivial⟩
    · exact reachesUndefined_of_exec (fuel := 16) rfl
    · exact reachesUndefined_of_exec (fuel := 16) rfl
    · exact reachesUndefined_of_exec (fuel := 16) rfl
    · exact reachesUndefined_of_exec (fuel := 16) rfl
    · exact reachesUndefined_of_exec (fuel := 16) rfl
    · exact reachesUndefined_of_exec (fuel := 16) rfl
    · exact reachesUndefined_of_exec (fuel := 16) rfl
    · exact reachesUndefined_of_exec (fuel := 16) rfl
    · exact reachesUndefined_of_exec (fuel := 16) rfl

end Proof
