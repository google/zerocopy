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
public import Init.Data.List.Basic
public import Trusted.Framework
public import Trusted.Framework.Link
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Anneal.MirWp.Core

public section

/-!
# Profile v2 Adapter- and Observation-Aware `SafeTwin` (`Anneal.SafeTwin.V2`)

Extends `Anneal.SafeTwin.Equiv` to Profile v2 (`CallerMemory`, references,
slices, raw pointers) with input coupling, `AllocId` alpha-equivalence, and
fixed-polarity non-vacuity:

1. **Input Coupling (`InputAdapter`) & `SimConv` Bridge:** Explicit domain
   `dom`, relation `relIn`, and `totalOnDom`, with total/partial/identity/comp
   and `Trusted.Framework.SimConv` constructors.
2. **`AllocId` Alpha-Renaming (`AllocAlpha`, `CallerMemAlphaEquiv`,
   `TerminalOutAlphaRel`):** Bijective `AllocId` renaming (`[]` axioms) lifted
   over `AllocByte`, `Allocation`, and `CallerMemory` via inductive `ListRel`
   (`0` `._unsafe_rec`), quotienting caller `AllocId` numbering while preserving
   bytes, mutability, alignment, liveness, return values, and terminal kinds.
3. **Profile v2 Equivalence (`SafeTwinV2QueryEquiv`,
   `TotalSafeTwinV2BodyEquiv`):** Enforces `WellFormedV2`, bidirectional
   `BehaviorV2` modulo `relOut`, `DivergesV2` parity, and `adapterCovers`;
   discharges `BodyVerifiedV2` and bridges asymmetric-fuel `execProgV2`.
4. **Non-Vacuity & Pole-B Refutation (`ObsNonTrivial`,
   `refute_safeTwinV2QueryEquiv_of_execV2`):** Strips passthrough `CallerMemory`
   from pairwise variation (`PairwiseObsNonTrivial` over `RetKind`) and compares
   entry vs. normal-return `CallerMemory` under one `memProj`
   (`MutatorObsNonTrivial`). Proves constant-`RetKind`, memory-preserving
   programs (e.g. no-op mutators and constant getters) cannot satisfy
   `ObsNonTrivial`
   (`not_obsNonTrivial_of_const_retKind_and_preserves_callerMem`), alongside
   constructive `execProgV2` and Profile v2 fault refutations.
-/

namespace Anneal.SafeTwin

open Trusted.Framework Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! ## Part I: Input Coupling Adapters (`InputAdapter`) & `SimConv` Bridge -/

/-- Input-coupling adapter mapping queries from `Q₁` to `Q₂` with an explicit
validity domain `dom` and constructive totality on `dom`. -/
structure InputAdapter (Q₁ Q₂ : Type) where
  dom        : Q₁ → Prop
  relIn      : Q₁ → Q₂ → Prop
  totalOnDom : ∀ q₁ : Q₁, dom q₁ → ∃ q₂ : Q₂, relIn q₁ q₂

/-- Identity input adapter (`dom := True`, `relIn := Eq`). -/
@[expose] def InputAdapter.id (Q : Type) : InputAdapter Q Q where
  dom := fun _ => True
  relIn := fun q₁ q₂ => q₁ = q₂
  totalOnDom := fun q _ => ⟨q, rfl⟩

/-- Total conversion-function adapter (`dom := True`, totality by `rfl`). -/
@[expose] def InputAdapter.ofTotalFn {Q₁ Q₂ : Type} (f : Q₁ → Q₂) :
    InputAdapter Q₁ Q₂ where
  dom := fun _ => True
  relIn := fun q₁ q₂ => q₂ = f q₁
  totalOnDom := fun q _ => ⟨f q, rfl⟩

/-- Partial conversion-function adapter carrying its explicit validity domain
`dom` (e.g. non-null, aligned, initialized slice validity for
`c_ptr_len_to_slice`). -/
@[expose] def InputAdapter.ofPartialFn {Q₁ Q₂ : Type}
    (dom : Q₁ → Prop) (f : Q₁ → Q₂) : InputAdapter Q₁ Q₂ where
  dom := dom
  relIn := fun q₁ q₂ => dom q₁ ∧ q₂ = f q₁
  totalOnDom := fun q h => ⟨f q, h, rfl⟩

/-- Sequential composition of two `InputAdapter`s when every `a₁.relIn`-image
of a domain element satisfies `a₂.dom`. -/
@[expose] def InputAdapter.comp {Q₁ Q₂ Q₃ : Type}
    (a₁ : InputAdapter Q₁ Q₂) (a₂ : InputAdapter Q₂ Q₃)
    (hCompat : ∀ q₁ q₂, a₁.dom q₁ → a₁.relIn q₁ q₂ → a₂.dom q₂) :
    InputAdapter Q₁ Q₃ where
  dom := a₁.dom
  relIn := fun q₁ q₃ => ∃ q₂, a₁.relIn q₁ q₂ ∧ a₂.relIn q₂ q₃
  totalOnDom := fun q₁ hDom₁ => by
    cases a₁.totalOnDom q₁ hDom₁ with
    | intro q₂ hRel₁ =>
      cases a₂.totalOnDom q₂ (hCompat q₁ q₂ hDom₁ hRel₁) with
      | intro q₃ hRel₂ => exact ⟨q₃, q₂, hRel₁, hRel₂⟩

/-- Lift a `Trusted.Framework.SimConv` into an `InputAdapter` by existentially
bundling its frame witness and proving domain totality over `dom`. -/
@[expose] def InputAdapter.ofSimConv
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    (sim : SimConv SigA QA RA MA SigB QB RB MB Frame)
    (dom : QA → Prop)
    (hTotal : ∀ qa : QA, dom qa →
      ∃ fr : Frame, ∃ qb : QB, sim.relQuery fr qa qb) :
    InputAdapter QA QB where
  dom := dom
  relIn := fun qa qb => ∃ fr : Frame, sim.relQuery fr qa qb
  totalOnDom := fun qa hDom => by
    cases hTotal qa hDom with
    | intro fr hRest =>
      cases hRest with
      | intro qb hRel => exact ⟨qb, fr, hRel⟩

/-! ## Part II: `AllocId` Alpha-Renaming & `CallerMemory` Quotient -/

/-- Structural pairwise list relation (`0` `._unsafe_rec`). -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

theorem listRel_refl {α : Type} {R : α → α → Prop}
    (hRefl : ∀ x, R x x) : ∀ xs : List α, ListRel R xs xs
  | [] => .nil
  | x :: xs => .cons (hRefl x) (listRel_refl hRefl xs)

theorem listRel_symm {α β : Type} {R : α → β → Prop} {S : β → α → Prop}
    (hSymm : ∀ a b, R a b → S b a) {xs : List α} {ys : List β}
    (h : ListRel R xs ys) : ListRel S ys xs := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (hSymm _ _ hab) ih

theorem listRel_trans {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop}
    {T : α → γ → Prop} (hTrans : ∀ a b c, R a b → S b c → T a c)
    {xs : List α} {ys : List β} {zs : List γ}
    (h₁ : ListRel R xs ys) (h₂ : ListRel S ys zs) : ListRel T xs zs := by
  induction h₁ generalizing zs with
  | nil =>
    cases h₂ with
    | nil => exact .nil
  | cons hab _ ih =>
    cases h₂ with
    | cons hbc hRest => exact .cons (hTrans _ _ _ hab hbc) (ih hRest)

/-- Bijection on `AllocId` witnessing alpha-renaming of caller allocation
identifiers. -/
structure AllocAlpha where
  fwd      : AllocId → AllocId
  inv      : AllocId → AllocId
  leftInv  : ∀ id : AllocId, inv (fwd id) = id
  rightInv : ∀ id : AllocId, fwd (inv id) = id

/-- Identity `AllocId` bijection. -/
@[expose] def AllocAlpha.refl : AllocAlpha where
  fwd := fun id => id
  inv := fun id => id
  leftInv := fun _ => rfl
  rightInv := fun _ => rfl

/-- Inverse `AllocId` bijection. -/
@[expose] def AllocAlpha.symm (bij : AllocAlpha) : AllocAlpha where
  fwd := bij.inv
  inv := bij.fwd
  leftInv := bij.rightInv
  rightInv := bij.leftInv

/-- Composition of two `AllocId` bijections. -/
@[expose] def AllocAlpha.trans (b₁ b₂ : AllocAlpha) : AllocAlpha where
  fwd := fun id => b₂.fwd (b₁.fwd id)
  inv := fun id => b₁.inv (b₂.inv id)
  leftInv := fun id => by
    rw [b₂.leftInv, b₁.leftInv]
  rightInv := fun id => by
    rw [b₁.rightInv, b₂.rightInv]

/-- Optional `AllocId` relation induced by `bij : AllocAlpha`. -/
@[expose] def OptAllocIdRel (bij : AllocAlpha) :
    Option AllocId → Option AllocId → Prop
  | none, none => True
  | some id₁, some id₂ => bij.fwd id₁ = id₂
  | none, some _ => False
  | some _, none => False

theorem optAllocIdRel_refl (o : Option AllocId) :
    OptAllocIdRel AllocAlpha.refl o o := by
  cases o with
  | none => exact True.intro
  | some _ => rfl

theorem optAllocIdRel_symm {bij : AllocAlpha} {o₁ o₂ : Option AllocId}
    (h : OptAllocIdRel bij o₁ o₂) : OptAllocIdRel bij.symm o₂ o₁ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => exact True.intro
    | some _ => exact False.elim h
  | some id₁ =>
    cases o₂ with
    | none => exact False.elim h
    | some id₂ =>
      dsimp only [OptAllocIdRel, AllocAlpha.symm]
      dsimp only [OptAllocIdRel] at h
      rw [← h, bij.leftInv]

theorem optAllocIdRel_trans {b₁ b₂ : AllocAlpha}
    {o₁ o₂ o₃ : Option AllocId}
    (h₁ : OptAllocIdRel b₁ o₁ o₂) (h₂ : OptAllocIdRel b₂ o₂ o₃) :
    OptAllocIdRel (b₁.trans b₂) o₁ o₃ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none =>
      cases o₃ with
      | none => exact True.intro
      | some _ => exact False.elim h₂
    | some _ => exact False.elim h₁
  | some id₁ =>
    cases o₂ with
    | none => exact False.elim h₁
    | some id₂ =>
      cases o₃ with
      | none => exact False.elim h₂
      | some id₃ =>
        dsimp only [OptAllocIdRel, AllocAlpha.trans]
        dsimp only [OptAllocIdRel] at h₁ h₂
        rw [h₁, h₂]

/-- Alpha-equivalence of individual abstract bytes in caller memory. -/
@[expose] def AllocByteAlphaRel (bij : AllocAlpha) :
    AllocByte → AllocByte → Prop
  | .uninit, .uninit => True
  | .init b₁ p₁, .init b₂ p₂ => b₁ = b₂ ∧ OptAllocIdRel bij p₁ p₂
  | .uninit, .init _ _ => False
  | .init _ _, .uninit => False

theorem allocByteAlphaRel_refl (b : AllocByte) :
    AllocByteAlphaRel AllocAlpha.refl b b := by
  cases b with
  | uninit => exact True.intro
  | init _ p => exact ⟨rfl, optAllocIdRel_refl p⟩

theorem allocByteAlphaRel_symm {bij : AllocAlpha} {b₁ b₂ : AllocByte}
    (h : AllocByteAlphaRel bij b₁ b₂) : AllocByteAlphaRel bij.symm b₂ b₁ := by
  cases b₁ with
  | uninit =>
    cases b₂ with
    | uninit => exact True.intro
    | init _ _ => exact False.elim h
  | init x₁ p₁ =>
    cases b₂ with
    | uninit => exact False.elim h
    | init x₂ p₂ => exact ⟨h.1.symm, optAllocIdRel_symm h.2⟩

theorem allocByteAlphaRel_trans {b₁ b₂ : AllocAlpha}
    {x y z : AllocByte}
    (h₁ : AllocByteAlphaRel b₁ x y) (h₂ : AllocByteAlphaRel b₂ y z) :
    AllocByteAlphaRel (b₁.trans b₂) x z := by
  cases x with
  | uninit =>
    cases y with
    | uninit =>
      cases z with
      | uninit => exact True.intro
      | init _ _ => exact False.elim h₂
    | init _ _ => exact False.elim h₁
  | init vx px =>
    cases y with
    | uninit => exact False.elim h₁
    | init vy py =>
      cases z with
      | uninit => exact False.elim h₂
      | init vz pz =>
        exact ⟨h₁.1.trans h₂.1, optAllocIdRel_trans h₁.2 h₂.2⟩

/-- Alpha-equivalence of two `Allocation` records under `bij`. -/
@[expose] def AllocationAlphaRel (bij : AllocAlpha)
    (a₁ a₂ : Allocation) : Prop :=
  bij.fwd a₁.allocId = a₂.allocId ∧
  a₁.alignLog2 = a₂.alignLog2 ∧
  a₁.mutability = a₂.mutability ∧
  a₁.live = a₂.live ∧
  ListRel (AllocByteAlphaRel bij) a₁.bytes a₂.bytes

theorem allocationAlphaRel_refl (a : Allocation) :
    AllocationAlphaRel AllocAlpha.refl a a :=
  ⟨rfl, rfl, rfl, rfl, listRel_refl allocByteAlphaRel_refl a.bytes⟩

theorem allocationAlphaRel_symm {bij : AllocAlpha} {a₁ a₂ : Allocation}
    (ha : AllocationAlphaRel bij a₁ a₂) :
    AllocationAlphaRel bij.symm a₂ a₁ := by
  refine ⟨?_, ha.2.1.symm, ha.2.2.1.symm, ha.2.2.2.1.symm,
    listRel_symm (R := AllocByteAlphaRel bij) (S := AllocByteAlphaRel bij.symm)
      (fun _ _ hb => allocByteAlphaRel_symm hb) ha.2.2.2.2⟩
  dsimp only [AllocAlpha.symm]
  rw [← ha.1, bij.leftInv]

theorem allocationAlphaRel_trans {b₁ b₂ : AllocAlpha} {a₁ a₂ a₃ : Allocation}
    (ha₁ : AllocationAlphaRel b₁ a₁ a₂) (ha₂ : AllocationAlphaRel b₂ a₂ a₃) :
    AllocationAlphaRel (b₁.trans b₂) a₁ a₃ := by
  refine ⟨?_, ha₁.2.1.trans ha₂.2.1, ha₁.2.2.1.trans ha₂.2.2.1,
    ha₁.2.2.2.1.trans ha₂.2.2.2.1,
    listRel_trans (R := AllocByteAlphaRel b₁) (S := AllocByteAlphaRel b₂)
      (T := AllocByteAlphaRel (b₁.trans b₂))
      (fun _ _ _ hb₁ hb₂ => allocByteAlphaRel_trans hb₁ hb₂)
      ha₁.2.2.2.2 ha₂.2.2.2.2⟩
  dsimp only [AllocAlpha.trans]
  rw [ha₁.1, ha₂.1]

/-- Alpha-equivalence of `CallerMemory` snapshots under `bij`. -/
@[expose] def CallerMemAlphaRel (bij : AllocAlpha)
    (m₁ m₂ : CallerMemory) : Prop :=
  ListRel (AllocationAlphaRel bij) m₁.allocations m₂.allocations

/-- Existential `alloc_alpha` relation on `CallerMemory`: caller allocations
agree modulo some bijective `AllocId` renaming, ignoring internal scratch
allocations that are already projected out of `CallerMemory`. -/
@[expose] def CallerMemAlphaEquiv (m₁ m₂ : CallerMemory) : Prop :=
  ∃ bij : AllocAlpha, CallerMemAlphaRel bij m₁ m₂

theorem callerMemAlphaEquiv_refl (m : CallerMemory) :
    CallerMemAlphaEquiv m m :=
  ⟨AllocAlpha.refl, listRel_refl allocationAlphaRel_refl m.allocations⟩

theorem callerMemAlphaEquiv_symm {m₁ m₂ : CallerMemory}
    (h : CallerMemAlphaEquiv m₁ m₂) : CallerMemAlphaEquiv m₂ m₁ := by
  cases h with
  | intro bij hRel =>
    exact ⟨bij.symm, listRel_symm (R := AllocationAlphaRel bij)
      (S := AllocationAlphaRel bij.symm)
      (fun _ _ ha => allocationAlphaRel_symm ha) hRel⟩

theorem callerMemAlphaEquiv_trans {m₁ m₂ m₃ : CallerMemory}
    (h₁ : CallerMemAlphaEquiv m₁ m₂) (h₂ : CallerMemAlphaEquiv m₂ m₃) :
    CallerMemAlphaEquiv m₁ m₃ := by
  cases h₁ with
  | intro b₁ hr₁ =>
    cases h₂ with
    | intro b₂ hr₂ =>
      exact ⟨b₁.trans b₂, listRel_trans (R := AllocationAlphaRel b₁)
        (S := AllocationAlphaRel b₂) (T := AllocationAlphaRel (b₁.trans b₂))
        (fun _ _ _ ha₁ ha₂ => allocationAlphaRel_trans ha₁ ha₂) hr₁ hr₂⟩

/-- Exact `TerminalOut` relation modulo `CallerMemAlphaEquiv` and a bijection-
aware return-value relation `retRel : AllocAlpha → Val → Val → Prop` (for
example `Eq` on scalar/byte returns, or pointer-ID renaming under `bij`). -/
@[expose] def TerminalOutAlphaRel (retRel : AllocAlpha → Val → Val → Prop)
    (o₁ o₂ : TerminalOut) : Prop :=
  match o₁, o₂ with
  | .returned r₁, .returned r₂ =>
    ∃ bij : AllocAlpha, retRel bij r₁.ret r₂.ret ∧
      CallerMemAlphaRel bij r₁.callerMem r₂.callerMem
  | .unwound m₁, .unwound m₂ => CallerMemAlphaEquiv m₁ m₂
  | .aborted m₁, .aborted m₂ => CallerMemAlphaEquiv m₁ m₂
  | .returned _, .unwound _ => False
  | .returned _, .aborted _ => False
  | .unwound _, .returned _ => False
  | .unwound _, .aborted _ => False
  | .aborted _, .returned _ => False
  | .aborted _, .unwound _ => False

/-- Default `alloc_alpha` outcome relation equating non-pointer / fixed-ID
return values identically (`v₁ = v₂`) and caller memory modulo bijective
`AllocId` renaming. Functions returning alpha-renamed pointer values should
instantiate `TerminalOutAlphaRel` with a bijection-aware `retRel`. -/
@[expose] def exactAllocAlphaRel : TerminalOut → TerminalOut → Prop :=
  TerminalOutAlphaRel (fun _ v₁ v₂ => v₁ = v₂)

theorem exactAllocAlphaRel_refl (o : TerminalOut) :
    exactAllocAlphaRel o o := by
  cases o with
  | returned r =>
    cases callerMemAlphaEquiv_refl r.callerMem with
    | intro bij hM => exact ⟨bij, rfl, hM⟩
  | unwound m => exact callerMemAlphaEquiv_refl m
  | aborted m => exact callerMemAlphaEquiv_refl m

/-- Syntactic equality implies `exactAllocAlphaRel`. -/
theorem exactAllocAlphaRel_of_eq {o₁ o₂ : TerminalOut} (h : o₁ = o₂) :
    exactAllocAlphaRel o₁ o₂ := by
  rw [h]
  exact exactAllocAlphaRel_refl o₂

theorem exactAllocAlphaRel_symm {o₁ o₂ : TerminalOut}
    (h : exactAllocAlphaRel o₁ o₂) : exactAllocAlphaRel o₂ o₁ := by
  cases o₁ with
  | returned r₁ =>
    cases o₂ with
    | returned r₂ =>
      cases h with
      | intro bij hb =>
        exact ⟨bij.symm, hb.1.symm, listRel_symm (R := AllocationAlphaRel bij)
          (S := AllocationAlphaRel bij.symm)
          (fun _ _ ha => allocationAlphaRel_symm ha) hb.2⟩
    | unwound _ => exact False.elim h
    | aborted _ => exact False.elim h
  | unwound _ =>
    cases o₂ with
    | returned _ => exact False.elim h
    | unwound _ => exact callerMemAlphaEquiv_symm h
    | aborted _ => exact False.elim h
  | aborted _ =>
    cases o₂ with
    | returned _ => exact False.elim h
    | unwound _ => exact False.elim h
    | aborted _ => exact callerMemAlphaEquiv_symm h

theorem exactAllocAlphaRel_trans {o₁ o₂ o₃ : TerminalOut}
    (h₁ : exactAllocAlphaRel o₁ o₂) (h₂ : exactAllocAlphaRel o₂ o₃) :
    exactAllocAlphaRel o₁ o₃ := by
  cases o₁ with
  | returned r₁ =>
    cases o₂ with
    | returned r₂ =>
      cases o₃ with
      | returned r₃ =>
        cases h₁ with
        | intro b₁ hb₁ =>
          cases h₂ with
          | intro b₂ hb₂ =>
            exact ⟨b₁.trans b₂, hb₁.1.trans hb₂.1,
              listRel_trans (R := AllocationAlphaRel b₁)
                (S := AllocationAlphaRel b₂)
                (T := AllocationAlphaRel (b₁.trans b₂))
                (fun _ _ _ ha₁ ha₂ => allocationAlphaRel_trans ha₁ ha₂)
                hb₁.2 hb₂.2⟩
      | unwound _ => exact False.elim h₂
      | aborted _ => exact False.elim h₂
    | unwound _ => exact False.elim h₁
    | aborted _ => exact False.elim h₁
  | unwound _ =>
    cases o₂ with
    | returned _ => exact False.elim h₁
    | unwound _ =>
      cases o₃ with
      | returned _ => exact False.elim h₂
      | unwound _ => exact callerMemAlphaEquiv_trans h₁ h₂
      | aborted _ => exact False.elim h₂
    | aborted _ => exact False.elim h₁
  | aborted _ =>
    cases o₂ with
    | returned _ => exact False.elim h₁
    | unwound _ => exact False.elim h₁
    | aborted _ =>
      cases o₃ with
      | returned _ => exact False.elim h₂
      | unwound _ => exact False.elim h₂
      | aborted _ => exact callerMemAlphaEquiv_trans h₁ h₂

/-! ## Part III: Profile v2 `SafeTwinV2QueryEquiv` & Body Equivalence -/

/-- Profile v2 relational equivalence between `pSafe` at `qSafe` and `pCand` at
`qCand` modulo an explicit outcome relation `relOut`: both are `WellFormedV2`,
their `BehaviorV2` outcomes correspond bidirectionally via `relOut`, and they
agree on `DivergesV2`. -/
structure SafeTwinV2QueryEquiv
    (pSafe pCand : Program) (qSafe qCand : Query)
    (relOut : TerminalOut → TerminalOut → Prop) : Prop where
  wfSafe      : WellFormedV2 pSafe qSafe
  wfCand      : WellFormedV2 pCand qCand
  forward     : ∀ outC : TerminalOut, BehaviorV2 pCand qCand outC →
                  ∃ outS : TerminalOut, BehaviorV2 pSafe qSafe outS ∧
                    relOut outS outC
  backward    : ∀ outS : TerminalOut, BehaviorV2 pSafe qSafe outS →
                  ∃ outC : TerminalOut, BehaviorV2 pCand qCand outC ∧
                    relOut outS outC
  divergesIff : DivergesV2 pCand qCand ↔ DivergesV2 pSafe qSafe

/-- Reflexivity of `SafeTwinV2QueryEquiv` for any reflexive `relOut`. -/
theorem safeTwinV2QueryEquiv_refl {p : Program} {q : Query}
    {relOut : TerminalOut → TerminalOut → Prop}
    (hRefl : ∀ o, relOut o o) (hWf : WellFormedV2 p q) :
    SafeTwinV2QueryEquiv p p q q relOut :=
  ⟨hWf, hWf,
    fun o hB => ⟨o, hB, hRefl o⟩,
    fun o hB => ⟨o, hB, hRefl o⟩,
    Iff.rfl⟩

/-- Symmetry of `SafeTwinV2QueryEquiv` for any symmetric `relOut`. -/
theorem safeTwinV2QueryEquiv_symm {p₁ p₂ : Program} {q₁ q₂ : Query}
    {relOut : TerminalOut → TerminalOut → Prop}
    (hSymm : ∀ o₁ o₂, relOut o₁ o₂ → relOut o₂ o₁)
    (h : SafeTwinV2QueryEquiv p₁ p₂ q₁ q₂ relOut) :
    SafeTwinV2QueryEquiv p₂ p₁ q₂ q₁ relOut :=
  ⟨h.wfCand, h.wfSafe,
    fun oS hBS => by
      cases h.backward oS hBS with
      | intro oC hC => exact ⟨oC, hC.1, hSymm oS oC hC.2⟩,
    fun oC hBC => by
      cases h.forward oC hBC with
      | intro oS hS => exact ⟨oS, hS.1, hSymm oS oC hS.2⟩,
    h.divergesIff.symm⟩

/-- Transitivity of `SafeTwinV2QueryEquiv` across composable outcome
relations. -/
theorem safeTwinV2QueryEquiv_trans {p₁ p₂ p₃ : Program} {q₁ q₂ q₃ : Query}
    {r₁₂ r₂₃ r₁₃ : TerminalOut → TerminalOut → Prop}
    (hTrans : ∀ o₁ o₂ o₃, r₁₂ o₁ o₂ → r₂₃ o₂ o₃ → r₁₃ o₁ o₃)
    (h₁₂ : SafeTwinV2QueryEquiv p₁ p₂ q₁ q₂ r₁₂)
    (h₂₃ : SafeTwinV2QueryEquiv p₂ p₃ q₂ q₃ r₂₃) :
    SafeTwinV2QueryEquiv p₁ p₃ q₁ q₃ r₁₃ :=
  ⟨h₁₂.wfSafe, h₂₃.wfCand,
    fun o₃ hB₃ => by
      cases h₂₃.forward o₃ hB₃ with
      | intro o₂ h₂ =>
        cases h₁₂.forward o₂ h₂.1 with
        | intro o₁ h₁ => exact ⟨o₁, h₁.1, hTrans o₁ o₂ o₃ h₁.2 h₂.2⟩,
    fun o₁ hB₁ => by
      cases h₁₂.backward o₁ hB₁ with
      | intro o₂ h₂ =>
        cases h₂₃.backward o₂ h₂.1 with
        | intro o₃ h₃ => exact ⟨o₃, h₃.1, hTrans o₁ o₂ o₃ h₂.2 h₃.2⟩,
    Iff.trans h₂₃.divergesIff h₁₂.divergesIff⟩

/-- Monotonicity of `SafeTwinV2QueryEquiv` under weakening of `relOut`. -/
theorem safeTwinV2QueryEquiv_mono_relOut {pSafe pCand : Program}
    {qSafe qCand : Query} {r₁ r₂ : TerminalOut → TerminalOut → Prop}
    (hMono : ∀ o₁ o₂, r₁ o₁ o₂ → r₂ o₁ o₂)
    (h : SafeTwinV2QueryEquiv pSafe pCand qSafe qCand r₁) :
    SafeTwinV2QueryEquiv pSafe pCand qSafe qCand r₂ :=
  ⟨h.wfSafe, h.wfCand,
    fun oC hBC => by
      cases h.forward oC hBC with
      | intro oS hS => exact ⟨oS, hS.1, hMono oS oC hS.2⟩,
    fun oS hBS => by
      cases h.backward oS hBS with
      | intro oC hC => exact ⟨oC, hC.1, hMono oS oC hC.2⟩,
    h.divergesIff⟩

/-- Forward transfer of any `relOut`-respecting postcondition across
`SafeTwinV2QueryEquiv`. -/
theorem satisfiesPostV2_transfer {pSafe pCand : Program} {qSafe qCand : Query}
    {relOut : TerminalOut → TerminalOut → Prop}
    {postS postC : TerminalOut → Prop}
    (hEq : SafeTwinV2QueryEquiv pSafe pCand qSafe qCand relOut)
    (hResp : ∀ oS oC, relOut oS oC → postS oS → postC oC)
    (hSatS : SatisfiesPostV2 pSafe qSafe postS) :
    SatisfiesPostV2 pCand qCand postC := by
  refine ⟨hEq.wfCand, ?_⟩
  intro oC hBC
  cases hEq.forward oC hBC with
  | intro oS hS => exact hResp oS oC hS.2 (hSatS.2 oS hS.1)

/-- Asymmetric-fuel Profile v2 `execProgV2` bridge into unbounded
`SafeTwinV2QueryEquiv`. -/
theorem safeTwinV2QueryEquiv_of_execProgV2 {pSafe pCand : Program}
    {qSafe qCand : Query} {fuelSafe fuelCand : Nat}
    {outSafe outCand : TerminalOut}
    {relOut : TerminalOut → TerminalOut → Prop}
    (hSafe : execProgV2 pSafe fuelSafe qSafe (fun o => o = outSafe))
    (hCand : execProgV2 pCand fuelCand qCand (fun o => o = outCand))
    (hRel : relOut outSafe outCand) :
    SafeTwinV2QueryEquiv pSafe pCand qSafe qCand relOut := by
  let ⟨hWfS, hBehS, hNdivS, hSatS⟩ := spec_and_behaviorV2_of_exec_eq hSafe
  let ⟨hWfC, hBehC, hNdivC, hSatC⟩ := spec_and_behaviorV2_of_exec_eq hCand
  refine ⟨hWfS, hWfC, ?_, ?_, ?_⟩
  · intro oC hBC
    have hEqC : oC = outCand := (hSatC (fun o => o = outCand) rfl).2 oC hBC
    rw [hEqC]
    exact ⟨outSafe, hBehS, hRel⟩
  · intro oS hBS
    have hEqS : oS = outSafe := (hSatS (fun o => o = outSafe) rfl).2 oS hBS
    rw [hEqS]
    exact ⟨outCand, hBehC, hRel⟩
  · exact ⟨fun hDivC => False.elim (hNdivC hDivC),
           fun hDivS => False.elim (hNdivS hDivS)⟩

/-- Body-level Profile v2 equivalence binding `(pSafe, safeId, bodySafe)` and
`(pCand, candId, bodyCand)` via an `InputAdapter` and `relOut`. -/
structure TotalSafeTwinV2BodyEquiv
    (pSafe : Program) (safeId : DefId) (bodySafe : Body)
    (pCand : Program) (candId : DefId) (bodyCand : Body)
    (adapter : InputAdapter Query Query) (dom : Query → Prop)
    (relOut : TerminalOut → TerminalOut → Prop) : Prop where
  safeLookup    : Trusted.MirSemantics.getElem? pSafe.bodies safeId = some bodySafe
  safeAdmitted  : BodyStaticAdmittedV2 pSafe bodySafe = true
  candLookup    : Trusted.MirSemantics.getElem? pCand.bodies candId = some bodyCand
  candAdmitted  : BodyStaticAdmittedV2 pCand bodyCand = true
  adapterCovers :
    ∀ qSafe : Query, ValidEntryArgsV2 bodySafe qSafe → dom qSafe →
      adapter.dom qSafe ∧
        ∃ qCand : Query,
          adapter.relIn qSafe qCand ∧ ValidEntryArgsV2 bodyCand qCand
  queryEquiv    :
    ∀ qSafe qCand : Query,
      ValidEntryArgsV2 bodySafe qSafe → ValidEntryArgsV2 bodyCand qCand →
      dom qSafe → adapter.relIn qSafe qCand →
      SafeTwinV2QueryEquiv
        (entryProgForBody pSafe safeId) (entryProgForBody pCand candId)
        qSafe qCand relOut

/-- Discharges `Trusted.MirSemantics.BodyVerifiedV2` for `bodyCand` from
`TotalSafeTwinV2BodyEquiv` whenever every valid candidate query has a coupled
valid base query in `dom`. -/
theorem bodyVerifiedV2_of_totalSafeTwinV2BodyEquiv
    {pSafe pCand : Program} {safeId candId : DefId} {bodySafe bodyCand : Body}
    {adapter : InputAdapter Query Query} {dom safetyPre : Query → Prop}
    {relOut : TerminalOut → TerminalOut → Prop}
    (hTwin : TotalSafeTwinV2BodyEquiv
      pSafe safeId bodySafe pCand candId bodyCand adapter dom relOut)
    (hCover : ∀ qCand : Query,
      ValidEntryArgsV2 bodyCand qCand →
      (bodyCand.isUnsafe = true → safetyPre qCand) →
      ∃ qSafe : Query,
        ValidEntryArgsV2 bodySafe qSafe ∧
        dom qSafe ∧ adapter.relIn qSafe qCand) :
    BodyVerifiedV2 pCand candId bodyCand safetyPre := by
  refine ⟨hTwin.candLookup, hTwin.candAdmitted, ?_⟩
  intro qCand hValidC hUnsafePre
  cases hCover qCand hValidC hUnsafePre with
  | intro qSafe hS =>
    exact (hTwin.queryEquiv qSafe qCand hS.1 hValidC hS.2.1 hS.2.2).wfCand

/-! ## Part IV: Fixed-Polarity `ObsNonTrivial` & Pole-B Concrete Refutation -/

/-- Return/termination outcome stripped of passthrough `CallerMemory`, so
memory-preserving no-ops cannot trivially vary across different initial caller
memories. -/
inductive RetKind where
  | returned (ret : Val)
  | unwound
  | aborted

/-- Project `TerminalOut` to its `CallerMemory`-free `RetKind`. -/
@[expose] def terminalRetKind : TerminalOut → RetKind
  | .returned out => .returned out.ret
  | .unwound _    => .unwound
  | .aborted _    => .aborted

/-- Pairwise return/termination variation witness: two domain queries yield
distinct `RetKind` observations under `retProj` (excluding passthrough
`CallerMemory`). -/
@[expose] def PairwiseObsNonTrivial {ObsTy : Type}
    (p : Program) (dom : Query → Prop) (retProj : RetKind → ObsTy) : Prop :=
  ∃ q₁ q₂ : Query, ∃ o₁ o₂ : TerminalOut,
    dom q₁ ∧ dom q₂ ∧ BehaviorV2 p q₁ o₁ ∧ BehaviorV2 p q₂ o₂ ∧
    retProj (terminalRetKind o₁) ≠ retProj (terminalRetKind o₂)

/-- In-place mutator observation witness (e.g. `FromZeros::zero(&mut self)`):
applies one projection `memProj` to both entry `q.callerMem` and normal-return
`out.callerMem`. -/
@[expose] def MutatorObsNonTrivial {MemObsTy : Type}
    (p : Program) (dom : Query → Prop)
    (memProj : CallerMemory → MemObsTy) : Prop :=
  ∃ q : Query, ∃ out : Out,
    dom q ∧ BehaviorV2 p q (.returned out) ∧
    memProj q.callerMem ≠ memProj out.callerMem

/-- Fixed-polarity observation non-triviality: either return/termination varies
across `dom` (`RetKind`, free of passthrough memory), or caller memory changes
on a normal return. Constant-return, memory-preserving programs cannot satisfy
either branch and rely on Pole-B mutation refutations. -/
@[expose] def ObsNonTrivial {ObsTy MemObsTy : Type}
    (p : Program) (dom : Query → Prop)
    (retProj : RetKind → ObsTy)
    (memProj : CallerMemory → MemObsTy) : Prop :=
  PairwiseObsNonTrivial p dom retProj ∨ MutatorObsNonTrivial p dom memProj

/-- A program producing the same `RetKind` across all domain queries (even if
passthrough `callerMem` varies with `q.callerMem`) cannot satisfy
`PairwiseObsNonTrivial` for any `retProj`. -/
theorem not_pairwiseObsNonTrivial_of_const_retKind {ObsTy : Type}
    {p : Program} {dom : Query → Prop} {retProj : RetKind → ObsTy}
    {rk : RetKind}
    (hConst : ∀ q o, dom q → BehaviorV2 p q o → terminalRetKind o = rk) :
    ¬ PairwiseObsNonTrivial p dom retProj := by
  intro hP
  cases hP with
  | intro q₁ h1 => cases h1 with
    | intro q₂ h2 => cases h2 with
      | intro o₁ h3 => cases h3 with
        | intro o₂ h4 =>
          have hE₁ := hConst q₁ o₁ h4.1 h4.2.2.1
          have hE₂ := hConst q₂ o₂ h4.2.1 h4.2.2.2.1
          rw [hE₁, hE₂] at h4
          exact h4.2.2.2.2 rfl

/-- A memory-preserving program cannot satisfy `MutatorObsNonTrivial` for any
caller-memory projection `memProj`. -/
theorem not_mutatorObsNonTrivial_of_preserves_callerMem {MemObsTy : Type}
    {p : Program} {dom : Query → Prop} {memProj : CallerMemory → MemObsTy}
    (hPres : ∀ q out, dom q → BehaviorV2 p q (.returned out) →
      out.callerMem = q.callerMem) :
    ¬ MutatorObsNonTrivial p dom memProj := by
  intro hM
  cases hM with
  | intro q h1 => cases h1 with
    | intro out h2 =>
      have hEq := hPres q out h2.1 h2.2.1
      rw [hEq] at h2
      exact h2.2.2 rfl

/-- A constant-`RetKind`, memory-preserving program (such as a no-op mutator
`fn zero(&mut self) {}` or a constant pure getter) cannot satisfy
`ObsNonTrivial` for any `retProj` or `memProj`. -/
theorem not_obsNonTrivial_of_const_retKind_and_preserves_callerMem
    {ObsTy MemObsTy : Type} {p : Program} {dom : Query → Prop}
    {retProj : RetKind → ObsTy} {memProj : CallerMemory → MemObsTy}
    {rk : RetKind}
    (hConst : ∀ q o, dom q → BehaviorV2 p q o → terminalRetKind o = rk)
    (hPres : ∀ q out, dom q → BehaviorV2 p q (.returned out) →
      out.callerMem = q.callerMem) :
    ¬ ObsNonTrivial p dom retProj memProj :=
  fun h => h.elim
    (not_pairwiseObsNonTrivial_of_const_retKind hConst)
    (not_mutatorObsNonTrivial_of_preserves_callerMem hPres)

/-- Construct `PairwiseObsNonTrivial` from two concrete `execProgV2` runs with
distinct projected `RetKind`s. -/
theorem pairwiseObsNonTrivial_of_execV2 {ObsTy : Type}
    {p : Program} {dom : Query → Prop} {retProj : RetKind → ObsTy}
    {q₁ q₂ : Query} {f₁ f₂ : Nat} {o₁ o₂ : TerminalOut}
    (hd₁ : dom q₁) (hd₂ : dom q₂)
    (h₁ : execProgV2 p f₁ q₁ (fun o => o = o₁))
    (h₂ : execProgV2 p f₂ q₂ (fun o => o = o₂))
    (hNe : retProj (terminalRetKind o₁) ≠ retProj (terminalRetKind o₂)) :
    PairwiseObsNonTrivial p dom retProj :=
  ⟨q₁, q₂, o₁, o₂, hd₁, hd₂,
    (spec_and_behaviorV2_of_exec_eq h₁).2.1,
    (spec_and_behaviorV2_of_exec_eq h₂).2.1, hNe⟩

/-- Construct `MutatorObsNonTrivial` from one concrete `execProgV2` run whose
normal-return `callerMem` differs from entry `q.callerMem` under `memProj`. -/
theorem mutatorObsNonTrivial_of_execV2 {MemObsTy : Type}
    {p : Program} {dom : Query → Prop} {memProj : CallerMemory → MemObsTy}
    {q : Query} {f : Nat} {out : Out} (hd : dom q)
    (hExec : execProgV2 p f q (fun o => o = .returned out))
    (hNe : memProj q.callerMem ≠ memProj out.callerMem) :
    MutatorObsNonTrivial p dom memProj :=
  ⟨q, out, hd, (spec_and_behaviorV2_of_exec_eq hExec).2.1, hNe⟩

/-- Concrete Pole-B refutation of `SafeTwinV2QueryEquiv` from `execProgV2` runs
whose terminal outcomes violate `relOut` (`KilledBySpec`). -/
theorem refute_safeTwinV2QueryEquiv_of_execV2 {pSafe pMut : Program}
    {qSafe qMut : Query} {fuelSafe fuelMut : Nat}
    {outSafe outMut : TerminalOut}
    {relOut : TerminalOut → TerminalOut → Prop}
    (hSafe : execProgV2 pSafe fuelSafe qSafe (fun o => o = outSafe))
    (hMut : execProgV2 pMut fuelMut qMut (fun o => o = outMut))
    (hDisagree : ¬ relOut outSafe outMut) :
    ¬ SafeTwinV2QueryEquiv pSafe pMut qSafe qMut relOut := by
  intro hEq
  let ⟨_, _, _, hSatS⟩ := spec_and_behaviorV2_of_exec_eq hSafe
  let ⟨_, hBehM, _, _⟩ := spec_and_behaviorV2_of_exec_eq hMut
  cases hEq.forward outMut hBehM with
  | intro outS' hS' =>
    have hEqS : outS' = outSafe :=
      (hSatS (fun o => o = outSafe) rfl).2 outS' hS'.1
    rw [hEqS] at hS'
    exact hDisagree hS'.2

/-- Concrete Pole-B refutation of `SafeTwinV2QueryEquiv` when mutant `pMut`
reaches a Profile v2 fault (UB or unsupported). -/
theorem refute_safeTwinV2QueryEquiv_of_faultV2 {pSafe pMut : Program}
    {qSafe qMut : Query} {relOut : TerminalOut → TerminalOut → Prop}
    {k : FaultKind} (hFault : ReachesResultV2 pMut qMut (.fault k)) :
    ¬ SafeTwinV2QueryEquiv pSafe pMut qSafe qMut relOut :=
  fun hEq => hEq.wfCand.2 k hFault

/-- Concrete Pole-B refutation of `TotalSafeTwinV2BodyEquiv` on `(qSafe, qMut)`
when mutant `bodyMut` produces an outcome violating `relOut`. -/
theorem refute_totalSafeTwinV2BodyEquiv_of_execV2
    {pSafe pMut : Program} {safeId mutId : DefId} {bodySafe bodyMut : Body}
    {adapter : InputAdapter Query Query} {dom : Query → Prop}
    {relOut : TerminalOut → TerminalOut → Prop}
    {qSafe qMut : Query} {fuelSafe fuelMut : Nat}
    {outSafe outMut : TerminalOut}
    (hValidS : ValidEntryArgsV2 bodySafe qSafe)
    (hValidM : ValidEntryArgsV2 bodyMut qMut)
    (hDom : dom qSafe) (hRelIn : adapter.relIn qSafe qMut)
    (hSafe : execProgV2 (entryProgForBody pSafe safeId) fuelSafe qSafe
      (fun o => o = outSafe))
    (hMut : execProgV2 (entryProgForBody pMut mutId) fuelMut qMut
      (fun o => o = outMut))
    (hDisagree : ¬ relOut outSafe outMut) :
    ¬ TotalSafeTwinV2BodyEquiv
        pSafe safeId bodySafe pMut mutId bodyMut adapter dom relOut :=
  fun hTwin => refute_safeTwinV2QueryEquiv_of_execV2 hSafe hMut hDisagree
    (hTwin.queryEquiv qSafe qMut hValidS hValidM hDom hRelIn)

/-- Concrete Pole-B refutation of `TotalSafeTwinV2BodyEquiv` on `(qSafe, qMut)`
when mutant `bodyMut` reaches a Profile v2 fault. -/
theorem refute_totalSafeTwinV2BodyEquiv_of_faultV2
    {pSafe pMut : Program} {safeId mutId : DefId} {bodySafe bodyMut : Body}
    {adapter : InputAdapter Query Query} {dom : Query → Prop}
    {relOut : TerminalOut → TerminalOut → Prop}
    {qSafe qMut : Query} {k : FaultKind}
    (hValidS : ValidEntryArgsV2 bodySafe qSafe)
    (hValidM : ValidEntryArgsV2 bodyMut qMut)
    (hDom : dom qSafe) (hRelIn : adapter.relIn qSafe qMut)
    (hFault : ReachesResultV2 (entryProgForBody pMut mutId) qMut (.fault k)) :
    ¬ TotalSafeTwinV2BodyEquiv
        pSafe safeId bodySafe pMut mutId bodyMut adapter dom relOut :=
  fun hTwin => refute_safeTwinV2QueryEquiv_of_faultV2 hFault
    (hTwin.queryEquiv qSafe qMut hValidS hValidM hDom hRelIn)

/-- Refutes `TotalSafeTwinV2BodyEquiv` when a valid `dom` query `qSafe` is
outside `adapter.dom` or has no `ValidEntryArgsV2 bodyCand` image under
`adapter.relIn`. -/
theorem refute_totalSafeTwinV2BodyEquiv_of_uncovered_base
    {pSafe pCand : Program} {safeId candId : DefId} {bodySafe bodyCand : Body}
    {adapter : InputAdapter Query Query} {dom : Query → Prop}
    {relOut : TerminalOut → TerminalOut → Prop} {qSafe : Query}
    (hValidS : ValidEntryArgsV2 bodySafe qSafe) (hDom : dom qSafe)
    (hNoCand : ¬ adapter.dom qSafe ∨
      ∀ qCand, adapter.relIn qSafe qCand → ¬ ValidEntryArgsV2 bodyCand qCand) :
    ¬ TotalSafeTwinV2BodyEquiv
        pSafe safeId bodySafe pCand candId bodyCand adapter dom relOut := by
  intro hTwin
  have hCov := hTwin.adapterCovers qSafe hValidS hDom
  cases hNoCand with
  | inl hNotDom => exact hNotDom hCov.1
  | inr hNoValid =>
    cases hCov.2 with
    | intro qCand hC => exact hNoValid qCand hC.1 hC.2

end Anneal.SafeTwin

end
