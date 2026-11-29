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

/-- Structural check whether `id` names an allocation in `allocs`
(`0` `._unsafe_rec`). -/
@[expose] noncomputable def hasAllocId
    (allocs : List Allocation) (id : AllocId) : Bool :=
  @List.rec Allocation (fun _ => Bool) false
    (fun a _ ih => if Nat.beq a.allocId id then true else ih) allocs

/-- Scoped provenance `AllocId` relation under `(m₁, m₂, bij)`: IDs naming
allocations in `m₁` map via `bij.fwd` to allocations in `m₂`; external/dangling
provenance IDs outside `m₁` and `m₂` are strictly fixed (`id₁ = id₂`). -/
@[expose] def ScopedAllocIdRel (m₁ m₂ : CallerMemory) (bij : AllocAlpha)
    (id₁ id₂ : AllocId) : Prop :=
  (hasAllocId m₁.allocations id₁ = true ∧
    hasAllocId m₂.allocations id₂ = true ∧ bij.fwd id₁ = id₂) ∨
  (hasAllocId m₁.allocations id₁ = false ∧
    hasAllocId m₂.allocations id₂ = false ∧ id₁ = id₂)

theorem scopedAllocIdRel_refl (m : CallerMemory) (id : AllocId) :
    ScopedAllocIdRel m m AllocAlpha.refl id id := by
  cases h : hasAllocId m.allocations id with
  | true => exact Or.inl ⟨h, h, rfl⟩
  | false => exact Or.inr ⟨h, h, rfl⟩

theorem scopedAllocIdRel_symm {m₁ m₂ : CallerMemory} {bij : AllocAlpha}
    {id₁ id₂ : AllocId} (h : ScopedAllocIdRel m₁ m₂ bij id₁ id₂) :
    ScopedAllocIdRel m₂ m₁ bij.symm id₂ id₁ := by
  cases h with
  | inl hIn =>
    refine Or.inl ⟨hIn.2.1, hIn.1, ?_⟩
    dsimp only [AllocAlpha.symm]; rw [← hIn.2.2, bij.leftInv]
  | inr hOut => exact Or.inr ⟨hOut.2.1, hOut.1, hOut.2.2.symm⟩

theorem scopedAllocIdRel_trans {m₁ m₂ m₃ : CallerMemory}
    {b₁ b₂ : AllocAlpha} {id₁ id₂ id₃ : AllocId}
    (h₁ : ScopedAllocIdRel m₁ m₂ b₁ id₁ id₂)
    (h₂ : ScopedAllocIdRel m₂ m₃ b₂ id₂ id₃) :
    ScopedAllocIdRel m₁ m₃ (b₁.trans b₂) id₁ id₃ := by
  cases h₁ with
  | inl h1 =>
    cases h₂ with
    | inl h2 =>
      refine Or.inl ⟨h1.1, h2.2.1, ?_⟩
      dsimp only [AllocAlpha.trans]; rw [h1.2.2, h2.2.2]
    | inr h2 => rw [h1.2.1] at h2; cases h2.1
  | inr h1 =>
    cases h₂ with
    | inl h2 => rw [h1.2.1] at h2; cases h2.1
    | inr h2 => exact Or.inr ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩

/-- Scoped optional `AllocId` relation induced by `(m₁, m₂, bij)`. -/
@[expose] def OptAllocIdRel (m₁ m₂ : CallerMemory) (bij : AllocAlpha) :
    Option AllocId → Option AllocId → Prop
  | none, none => True
  | some id₁, some id₂ => ScopedAllocIdRel m₁ m₂ bij id₁ id₂
  | none, some _ => False
  | some _, none => False

theorem optAllocIdRel_refl (m : CallerMemory) :
    ∀ o : Option AllocId, OptAllocIdRel m m AllocAlpha.refl o o
  | none => True.intro
  | some id => scopedAllocIdRel_refl m id

theorem optAllocIdRel_symm {m₁ m₂ : CallerMemory} {bij : AllocAlpha} :
    ∀ {o₁ o₂ : Option AllocId},
      OptAllocIdRel m₁ m₂ bij o₁ o₂ → OptAllocIdRel m₂ m₁ bij.symm o₂ o₁
  | none, none, _ => True.intro
  | some _, some _, h => scopedAllocIdRel_symm h
  | none, some _, h => False.elim h
  | some _, none, h => False.elim h

theorem optAllocIdRel_trans {m₁ m₂ m₃ : CallerMemory} {b₁ b₂ : AllocAlpha} :
    ∀ {o₁ o₂ o₃ : Option AllocId},
      OptAllocIdRel m₁ m₂ b₁ o₁ o₂ → OptAllocIdRel m₂ m₃ b₂ o₂ o₃ →
      OptAllocIdRel m₁ m₃ (b₁.trans b₂) o₁ o₃
  | none, none, none, _, _ => True.intro
  | some _, some _, some _, h₁, h₂ => scopedAllocIdRel_trans h₁ h₂
  | none, none, some _, _, h₂ => False.elim h₂
  | none, some _, _, h₁, _ => False.elim h₁
  | some _, none, _, h₁, _ => False.elim h₁
  | some _, some _, none, _, h₂ => False.elim h₂

/-- Scoped alpha-equivalence of abstract bytes in caller memory. -/
@[expose] def AllocByteAlphaRel (m₁ m₂ : CallerMemory) (bij : AllocAlpha) :
    AllocByte → AllocByte → Prop
  | .uninit, .uninit => True
  | .init b₁ p₁, .init b₂ p₂ => b₁ = b₂ ∧ OptAllocIdRel m₁ m₂ bij p₁ p₂
  | .uninit, .init _ _ => False
  | .init _ _, .uninit => False

theorem allocByteAlphaRel_refl (m : CallerMemory) :
    ∀ b : AllocByte, AllocByteAlphaRel m m AllocAlpha.refl b b
  | .uninit => True.intro
  | .init _ p => ⟨rfl, optAllocIdRel_refl m p⟩

theorem allocByteAlphaRel_symm {m₁ m₂ : CallerMemory} {bij : AllocAlpha} :
    ∀ {b₁ b₂ : AllocByte},
      AllocByteAlphaRel m₁ m₂ bij b₁ b₂ →
      AllocByteAlphaRel m₂ m₁ bij.symm b₂ b₁
  | .uninit, .uninit, _ => True.intro
  | .init _ _, .init _ _, h => ⟨h.1.symm, optAllocIdRel_symm h.2⟩
  | .uninit, .init _ _, h => False.elim h
  | .init _ _, .uninit, h => False.elim h

theorem allocByteAlphaRel_trans {m₁ m₂ m₃ : CallerMemory} {b₁ b₂ : AllocAlpha} :
    ∀ {x y z : AllocByte},
      AllocByteAlphaRel m₁ m₂ b₁ x y → AllocByteAlphaRel m₂ m₃ b₂ y z →
      AllocByteAlphaRel m₁ m₃ (b₁.trans b₂) x z
  | .uninit, .uninit, .uninit, _, _ => True.intro
  | .init _ _, .init _ _, .init _ _, h₁, h₂ =>
      ⟨h₁.1.trans h₂.1, optAllocIdRel_trans h₁.2 h₂.2⟩
  | .uninit, .uninit, .init _ _, _, h₂ => False.elim h₂
  | .uninit, .init _ _, _, h₁, _ => False.elim h₁
  | .init _ _, .uninit, _, h₁, _ => False.elim h₁
  | .init _ _, .init _ _, .uninit, _, h₂ => False.elim h₂

/-- Alpha-equivalence of two `Allocation` records under `(m₁, m₂, bij)`. -/
@[expose] def AllocationAlphaRel (m₁ m₂ : CallerMemory) (bij : AllocAlpha)
    (a₁ a₂ : Allocation) : Prop :=
  bij.fwd a₁.allocId = a₂.allocId ∧ a₁.alignLog2 = a₂.alignLog2 ∧
  a₁.mutability = a₂.mutability ∧ a₁.live = a₂.live ∧
  ListRel (AllocByteAlphaRel m₁ m₂ bij) a₁.bytes a₂.bytes

theorem allocationAlphaRel_refl (m : CallerMemory) (a : Allocation) :
    AllocationAlphaRel m m AllocAlpha.refl a a :=
  ⟨rfl, rfl, rfl, rfl, listRel_refl (allocByteAlphaRel_refl m) a.bytes⟩

theorem allocationAlphaRel_symm {m₁ m₂ : CallerMemory} {bij : AllocAlpha}
    {a₁ a₂ : Allocation} (ha : AllocationAlphaRel m₁ m₂ bij a₁ a₂) :
    AllocationAlphaRel m₂ m₁ bij.symm a₂ a₁ := by
  refine ⟨?_, ha.2.1.symm, ha.2.2.1.symm, ha.2.2.2.1.symm,
    listRel_symm (R := AllocByteAlphaRel m₁ m₂ bij)
      (S := AllocByteAlphaRel m₂ m₁ bij.symm)
      (fun _ _ hb => allocByteAlphaRel_symm hb) ha.2.2.2.2⟩
  dsimp only [AllocAlpha.symm]; rw [← ha.1, bij.leftInv]

theorem allocationAlphaRel_trans {m₁ m₂ m₃ : CallerMemory}
    {b₁ b₂ : AllocAlpha} {a₁ a₂ a₃ : Allocation}
    (ha₁ : AllocationAlphaRel m₁ m₂ b₁ a₁ a₂)
    (ha₂ : AllocationAlphaRel m₂ m₃ b₂ a₂ a₃) :
    AllocationAlphaRel m₁ m₃ (b₁.trans b₂) a₁ a₃ := by
  refine ⟨?_, ha₁.2.1.trans ha₂.2.1, ha₁.2.2.1.trans ha₂.2.2.1,
    ha₁.2.2.2.1.trans ha₂.2.2.2.1,
    listRel_trans (R := AllocByteAlphaRel m₁ m₂ b₁)
      (S := AllocByteAlphaRel m₂ m₃ b₂)
      (T := AllocByteAlphaRel m₁ m₃ (b₁.trans b₂))
      (fun _ _ _ hb₁ hb₂ => allocByteAlphaRel_trans hb₁ hb₂)
      ha₁.2.2.2.2 ha₂.2.2.2.2⟩
  dsimp only [AllocAlpha.trans]; rw [ha₁.1, ha₂.1]

/-- Alpha-equivalence of `CallerMemory` snapshots under `bij`, anchoring
provenance renaming strictly to allocations in `(m₁, m₂)`. -/
@[expose] def CallerMemAlphaRel (bij : AllocAlpha)
    (m₁ m₂ : CallerMemory) : Prop :=
  ListRel (AllocationAlphaRel m₁ m₂ bij) m₁.allocations m₂.allocations

/-- Existential `alloc_alpha` relation on `CallerMemory`. -/
@[expose] def CallerMemAlphaEquiv (m₁ m₂ : CallerMemory) : Prop :=
  ∃ bij : AllocAlpha, CallerMemAlphaRel bij m₁ m₂

theorem callerMemAlphaEquiv_refl (m : CallerMemory) :
    CallerMemAlphaEquiv m m :=
  ⟨AllocAlpha.refl, listRel_refl (allocationAlphaRel_refl m) m.allocations⟩

theorem callerMemAlphaEquiv_symm {m₁ m₂ : CallerMemory}
    (h : CallerMemAlphaEquiv m₁ m₂) : CallerMemAlphaEquiv m₂ m₁ := by
  cases h with
  | intro bij hRel =>
    exact ⟨bij.symm, listRel_symm (R := AllocationAlphaRel m₁ m₂ bij)
      (S := AllocationAlphaRel m₂ m₁ bij.symm)
      (fun _ _ ha => allocationAlphaRel_symm ha) hRel⟩

theorem callerMemAlphaEquiv_trans {m₁ m₂ m₃ : CallerMemory}
    (h₁ : CallerMemAlphaEquiv m₁ m₂) (h₂ : CallerMemAlphaEquiv m₂ m₃) :
    CallerMemAlphaEquiv m₁ m₃ := by
  cases h₁ with
  | intro b₁ hr₁ =>
    cases h₂ with
    | intro b₂ hr₂ =>
      exact ⟨b₁.trans b₂, listRel_trans (R := AllocationAlphaRel m₁ m₂ b₁)
        (S := AllocationAlphaRel m₂ m₃ b₂)
        (T := AllocationAlphaRel m₁ m₃ (b₁.trans b₂))
        (fun _ _ _ ha₁ ha₂ => allocationAlphaRel_trans ha₁ ha₂) hr₁ hr₂⟩

/-- Scoped alpha-equivalence of `PtrVal` under `(m₁, m₂, bij)`. -/
@[expose] def PtrValAlphaRel (m₁ m₂ : CallerMemory) (bij : AllocAlpha)
    (p₁ p₂ : PtrVal) : Prop :=
  OptAllocIdRel m₁ m₂ bij p₁.allocId p₂.allocId ∧
  p₁.offsetBytes = p₂.offsetBytes ∧ p₁.width = p₂.width

theorem ptrValAlphaRel_refl (m : CallerMemory) (p : PtrVal) :
    PtrValAlphaRel m m AllocAlpha.refl p p :=
  ⟨optAllocIdRel_refl m p.allocId, rfl, rfl⟩

theorem ptrValAlphaRel_symm {m₁ m₂ : CallerMemory} {bij : AllocAlpha}
    {p₁ p₂ : PtrVal} (h : PtrValAlphaRel m₁ m₂ bij p₁ p₂) :
    PtrValAlphaRel m₂ m₁ bij.symm p₂ p₁ :=
  ⟨optAllocIdRel_symm h.1, h.2.1.symm, h.2.2.symm⟩

theorem ptrValAlphaRel_trans {m₁ m₂ m₃ : CallerMemory} {b₁ b₂ : AllocAlpha}
    {p₁ p₂ p₃ : PtrVal} (h₁ : PtrValAlphaRel m₁ m₂ b₁ p₁ p₂)
    (h₂ : PtrValAlphaRel m₂ m₃ b₂ p₂ p₃) :
    PtrValAlphaRel m₁ m₃ (b₁.trans b₂) p₁ p₃ :=
  ⟨optAllocIdRel_trans h₁.1 h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

mutual
/-- Structural alpha-equivalence of returned `Val`s under `(m₁, m₂, bij)`,
renaming every pointer/Box/Vec/slice/byte provenance through the same scoped
bijection `bij` (`0` `._unsafe_rec`). -/
inductive ValAlphaRel (m₁ m₂ : CallerMemory) (bij : AllocAlpha) :
    Val → Val → Prop where
  | scalar (v : ScalarVal) : ValAlphaRel m₁ m₂ bij (.scalar v) (.scalar v)
  | ptr {p₁ p₂} : PtrValAlphaRel m₁ m₂ bij p₁ p₂ →
      ValAlphaRel m₁ m₂ bij (.ptr p₁) (.ptr p₂)
  | slicePtr {p₁ p₂ len} : PtrValAlphaRel m₁ m₂ bij p₁ p₂ →
      ValAlphaRel m₁ m₂ bij (.slicePtr p₁ len) (.slicePtr p₂ len)
  | vec {p₁ p₂ cap len} : PtrValAlphaRel m₁ m₂ bij p₁ p₂ →
      ValAlphaRel m₁ m₂ bij (.vec p₁ cap len) (.vec p₂ cap len)
  | boxPtr {p₁ p₂ len} : PtrValAlphaRel m₁ m₂ bij p₁ p₂ →
      ValAlphaRel m₁ m₂ bij (.boxPtr p₁ len) (.boxPtr p₂ len)
  | rangeTo (e) : ValAlphaRel m₁ m₂ bij (.rangeTo e) (.rangeTo e)
  | rangeFrom (s) : ValAlphaRel m₁ m₂ bij (.rangeFrom s) (.rangeFrom s)
  | range (s e) : ValAlphaRel m₁ m₂ bij (.range s e) (.range s e)
  | optionNone : ValAlphaRel m₁ m₂ bij (.optionVal none) (.optionVal none)
  | optionSome {v₁ v₂} : ValAlphaRel m₁ m₂ bij v₁ v₂ →
      ValAlphaRel m₁ m₂ bij (.optionVal (some v₁)) (.optionVal (some v₂))
  | bool (b) : ValAlphaRel m₁ m₂ bij (.bool b) (.bool b)
  | char (c) : ValAlphaRel m₁ m₂ bij (.char c) (.char c)
  | ordering (o) : ValAlphaRel m₁ m₂ bij (.ordering o) (.ordering o)
  | unit : ValAlphaRel m₁ m₂ bij .unit .unit
  | enumVal (ty v) : ValAlphaRel m₁ m₂ bij (.enumVal ty v) (.enumVal ty v)
  | tuple {fs₁ fs₂} : ValListAlphaRel m₁ m₂ bij fs₁ fs₂ →
      ValAlphaRel m₁ m₂ bij (.tuple fs₁) (.tuple fs₂)
  | array {es₁ es₂} : ValListAlphaRel m₁ m₂ bij es₁ es₂ →
      ValAlphaRel m₁ m₂ bij (.array es₁) (.array es₂)
  | bytes {bs₁ bs₂} : ListRel (AllocByteAlphaRel m₁ m₂ bij) bs₁ bs₂ →
      ValAlphaRel m₁ m₂ bij (.bytes bs₁) (.bytes bs₂)

inductive ValListAlphaRel (m₁ m₂ : CallerMemory) (bij : AllocAlpha) :
    List Val → List Val → Prop where
  | nil : ValListAlphaRel m₁ m₂ bij [] []
  | cons {v₁ v₂ vs₁ vs₂} :
      ValAlphaRel m₁ m₂ bij v₁ v₂ → ValListAlphaRel m₁ m₂ bij vs₁ vs₂ →
      ValListAlphaRel m₁ m₂ bij (v₁ :: vs₁) (v₂ :: vs₂)
end

mutual
theorem valAlphaRel_refl (m : CallerMemory) :
    ∀ v : Val, ValAlphaRel m m AllocAlpha.refl v v
  | .scalar v => .scalar v
  | .ptr p => .ptr (ptrValAlphaRel_refl m p)
  | .slicePtr p _ => .slicePtr (ptrValAlphaRel_refl m p)
  | .vec p _ _ => .vec (ptrValAlphaRel_refl m p)
  | .boxPtr p _ => .boxPtr (ptrValAlphaRel_refl m p)
  | .rangeTo e => .rangeTo e
  | .rangeFrom s => .rangeFrom s
  | .range s e => .range s e
  | .optionVal none => .optionNone
  | .optionVal (some v) => .optionSome (valAlphaRel_refl m v)
  | .bool b => .bool b
  | .char c => .char c
  | .ordering o => .ordering o
  | .unit => .unit
  | .enumVal ty v => .enumVal ty v
  | .tuple fs => .tuple (valListAlphaRel_refl m fs)
  | .array es => .array (valListAlphaRel_refl m es)
  | .bytes bs => .bytes (listRel_refl (allocByteAlphaRel_refl m) bs)

theorem valListAlphaRel_refl (m : CallerMemory) :
    ∀ vs : List Val, ValListAlphaRel m m AllocAlpha.refl vs vs
  | [] => .nil
  | v :: vs => .cons (valAlphaRel_refl m v) (valListAlphaRel_refl m vs)
end

mutual
theorem valAlphaRel_symm {m₁ m₂ : CallerMemory} {bij : AllocAlpha}
    {v₁ v₂ : Val} : ValAlphaRel m₁ m₂ bij v₁ v₂ →
    ValAlphaRel m₂ m₁ bij.symm v₂ v₁
  | .scalar v => .scalar v
  | .ptr hp => .ptr (ptrValAlphaRel_symm hp)
  | .slicePtr hp => .slicePtr (ptrValAlphaRel_symm hp)
  | .vec hp => .vec (ptrValAlphaRel_symm hp)
  | .boxPtr hp => .boxPtr (ptrValAlphaRel_symm hp)
  | .rangeTo e => .rangeTo e
  | .rangeFrom s => .rangeFrom s
  | .range s e => .range s e
  | .optionNone => .optionNone
  | .optionSome hv => .optionSome (valAlphaRel_symm hv)
  | .bool b => .bool b
  | .char c => .char c
  | .ordering o => .ordering o
  | .unit => .unit
  | .enumVal ty v => .enumVal ty v
  | .tuple hfs => .tuple (valListAlphaRel_symm hfs)
  | .array hes => .array (valListAlphaRel_symm hes)
  | .bytes hbs =>
      .bytes (listRel_symm (R := AllocByteAlphaRel m₁ m₂ bij)
        (S := AllocByteAlphaRel m₂ m₁ bij.symm)
        (fun _ _ hb => allocByteAlphaRel_symm hb) hbs)

theorem valListAlphaRel_symm {m₁ m₂ : CallerMemory} {bij : AllocAlpha}
    {vs₁ vs₂ : List Val} : ValListAlphaRel m₁ m₂ bij vs₁ vs₂ →
    ValListAlphaRel m₂ m₁ bij.symm vs₂ vs₁
  | .nil => .nil
  | .cons hv hvs => .cons (valAlphaRel_symm hv) (valListAlphaRel_symm hvs)
end

mutual
theorem valAlphaRel_trans {m₁ m₂ m₃ : CallerMemory} {b₁ b₂ : AllocAlpha}
    {v₁ v₂ v₃ : Val} :
    ValAlphaRel m₁ m₂ b₁ v₁ v₂ → ValAlphaRel m₂ m₃ b₂ v₂ v₃ →
    ValAlphaRel m₁ m₃ (b₁.trans b₂) v₁ v₃
  | .scalar _, .scalar _ => .scalar _
  | .ptr hp₁, .ptr hp₂ => .ptr (ptrValAlphaRel_trans hp₁ hp₂)
  | .slicePtr hp₁, .slicePtr hp₂ => .slicePtr (ptrValAlphaRel_trans hp₁ hp₂)
  | .vec hp₁, .vec hp₂ => .vec (ptrValAlphaRel_trans hp₁ hp₂)
  | .boxPtr hp₁, .boxPtr hp₂ => .boxPtr (ptrValAlphaRel_trans hp₁ hp₂)
  | .rangeTo _, .rangeTo _ => .rangeTo _
  | .rangeFrom _, .rangeFrom _ => .rangeFrom _
  | .range _ _, .range _ _ => .range _ _
  | .optionNone, .optionNone => .optionNone
  | .optionSome hv₁, .optionSome hv₂ => .optionSome (valAlphaRel_trans hv₁ hv₂)
  | .bool _, .bool _ => .bool _
  | .char _, .char _ => .char _
  | .ordering _, .ordering _ => .ordering _
  | .unit, .unit => .unit
  | .enumVal _ _, .enumVal _ _ => .enumVal _ _
  | .tuple hfs₁, .tuple hfs₂ => .tuple (valListAlphaRel_trans hfs₁ hfs₂)
  | .array hes₁, .array hes₂ => .array (valListAlphaRel_trans hes₁ hes₂)
  | .bytes hbs₁, .bytes hbs₂ =>
      .bytes (listRel_trans (R := AllocByteAlphaRel m₁ m₂ b₁)
        (S := AllocByteAlphaRel m₂ m₃ b₂)
        (T := AllocByteAlphaRel m₁ m₃ (b₁.trans b₂))
        (fun _ _ _ x y => allocByteAlphaRel_trans x y) hbs₁ hbs₂)

theorem valListAlphaRel_trans {m₁ m₂ m₃ : CallerMemory} {b₁ b₂ : AllocAlpha}
    {vs₁ vs₂ vs₃ : List Val} :
    ValListAlphaRel m₁ m₂ b₁ vs₁ vs₂ → ValListAlphaRel m₂ m₃ b₂ vs₂ vs₃ →
    ValListAlphaRel m₁ m₃ (b₁.trans b₂) vs₁ vs₃
  | .nil, .nil => .nil
  | .cons hv₁ hvs₁, .cons hv₂ hvs₂ =>
      .cons (valAlphaRel_trans hv₁ hv₂) (valListAlphaRel_trans hvs₁ hvs₂)
end

/-- Exact `TerminalOut` relation modulo `CallerMemAlphaEquiv` and a bijection-
and caller-memory-aware return-value relation `retRel`. -/
@[expose] def TerminalOutAlphaRel
    (retRel : CallerMemory → CallerMemory → AllocAlpha → Val → Val → Prop)
    (o₁ o₂ : TerminalOut) : Prop :=
  match o₁, o₂ with
  | .returned r₁, .returned r₂ =>
    ∃ bij : AllocAlpha, retRel r₁.callerMem r₂.callerMem bij r₁.ret r₂.ret ∧
      CallerMemAlphaRel bij r₁.callerMem r₂.callerMem
  | .unwound m₁, .unwound m₂ => CallerMemAlphaEquiv m₁ m₂
  | .aborted m₁, .aborted m₂ => CallerMemAlphaEquiv m₁ m₂
  | .returned _, .unwound _ => False
  | .returned _, .aborted _ => False
  | .unwound _, .returned _ => False
  | .unwound _, .aborted _ => False
  | .aborted _, .returned _ => False
  | .aborted _, .unwound _ => False

/-- Default `alloc_alpha` outcome relation equating returned values (including
pointer/Box/Vec/slice/byte provenances) and caller memory under the same scoped
`AllocId` bijection, fixing all external `AllocId`s outside `callerMem`. -/
@[expose] def exactAllocAlphaRel : TerminalOut → TerminalOut → Prop :=
  TerminalOutAlphaRel ValAlphaRel

theorem exactAllocAlphaRel_refl : ∀ o : TerminalOut, exactAllocAlphaRel o o
  | .returned r =>
    ⟨AllocAlpha.refl, valAlphaRel_refl r.callerMem r.ret,
      listRel_refl (allocationAlphaRel_refl r.callerMem)
        r.callerMem.allocations⟩
  | .unwound m => callerMemAlphaEquiv_refl m
  | .aborted m => callerMemAlphaEquiv_refl m

/-- Syntactic equality implies `exactAllocAlphaRel`. -/
theorem exactAllocAlphaRel_of_eq {o₁ o₂ : TerminalOut} (h : o₁ = o₂) :
    exactAllocAlphaRel o₁ o₂ := by
  rw [h]; exact exactAllocAlphaRel_refl o₂

theorem exactAllocAlphaRel_symm :
    ∀ {o₁ o₂ : TerminalOut},
      exactAllocAlphaRel o₁ o₂ → exactAllocAlphaRel o₂ o₁
  | .returned r₁, .returned r₂, ⟨bij, hRet, hMem⟩ =>
    ⟨bij.symm, valAlphaRel_symm hRet,
      listRel_symm (R := AllocationAlphaRel r₁.callerMem r₂.callerMem bij)
        (S := AllocationAlphaRel r₂.callerMem r₁.callerMem bij.symm)
        (fun _ _ ha => allocationAlphaRel_symm ha) hMem⟩
  | .unwound _, .unwound _, h => callerMemAlphaEquiv_symm h
  | .aborted _, .aborted _, h => callerMemAlphaEquiv_symm h
  | .returned _, .unwound _, h => False.elim h
  | .returned _, .aborted _, h => False.elim h
  | .unwound _, .returned _, h => False.elim h
  | .unwound _, .aborted _, h => False.elim h
  | .aborted _, .returned _, h => False.elim h
  | .aborted _, .unwound _, h => False.elim h

theorem exactAllocAlphaRel_trans :
    ∀ {o₁ o₂ o₃ : TerminalOut},
      exactAllocAlphaRel o₁ o₂ → exactAllocAlphaRel o₂ o₃ →
      exactAllocAlphaRel o₁ o₃
  | .returned r₁, .returned r₂, .returned r₃,
      ⟨b₁, hR₁, hM₁⟩, ⟨b₂, hR₂, hM₂⟩ =>
    ⟨b₁.trans b₂, valAlphaRel_trans hR₁ hR₂,
      listRel_trans (R := AllocationAlphaRel r₁.callerMem r₂.callerMem b₁)
        (S := AllocationAlphaRel r₂.callerMem r₃.callerMem b₂)
        (T := AllocationAlphaRel r₁.callerMem r₃.callerMem (b₁.trans b₂))
        (fun _ _ _ ha₁ ha₂ => allocationAlphaRel_trans ha₁ ha₂) hM₁ hM₂⟩
  | .unwound _, .unwound _, .unwound _, h₁, h₂ =>
    callerMemAlphaEquiv_trans h₁ h₂
  | .aborted _, .aborted _, .aborted _, h₁, h₂ =>
    callerMemAlphaEquiv_trans h₁ h₂
  | .returned _, .returned _, .unwound _, _, h₂ => False.elim h₂
  | .returned _, .returned _, .aborted _, _, h₂ => False.elim h₂
  | .returned _, .unwound _, _, h₁, _ => False.elim h₁
  | .returned _, .aborted _, _, h₁, _ => False.elim h₁
  | .unwound _, .returned _, _, h₁, _ => False.elim h₁
  | .unwound _, .aborted _, _, h₁, _ => False.elim h₁
  | .unwound _, .unwound _, .returned _, _, h₂ => False.elim h₂
  | .unwound _, .unwound _, .aborted _, _, h₂ => False.elim h₂
  | .aborted _, .returned _, _, h₁, _ => False.elim h₁
  | .aborted _, .unwound _, _, h₁, _ => False.elim h₁
  | .aborted _, .aborted _, .returned _, _, h₂ => False.elim h₂
  | .aborted _, .aborted _, .unwound _, _, h₂ => False.elim h₂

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
  safeLookup    :
    Trusted.MirSemantics.getElem? pSafe.bodies safeId = some bodySafe
  safeAdmitted  : BodyStaticAdmittedV2 pSafe bodySafe = true
  candLookup    :
    Trusted.MirSemantics.getElem? pCand.bodies candId = some bodyCand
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
