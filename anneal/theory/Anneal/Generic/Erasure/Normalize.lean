-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.NotationExtra
public import Init.Data.BitVec.BasicAux
public import Init.Data.Char.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Anneal.Generic.Syntax
public import Anneal.Generic.TypeSpec
public import Anneal.Generic.OpenSemantics

public section

namespace Anneal.Generic

open Trusted.MirAst Trusted.MirSemantics

/-!
# Erased Day-1 AST Translation & Type Normalization
(`Anneal.Generic.Erasure.Normalize`)

Part I (erased Day-1 AST translation: `eraseOpenTy`, `eraseOpenBody`,
`eraseOpenProgram`, `evalSubstSpecs`), Part II (pure layout, registry, list,
and bool lemmas), and the type-normalization and `evalOpenTySpec`
substitution lemmas of Part III.
-/

/-! ## Part I: Erased Day-1 AST Translation -/

/-- Erase a closed `OpenMirTy` to `MirTy`, mapping open or extended types to
`.unsupported`. -/
@[expose] noncomputable def eraseOpenTy (ty : OpenMirTy) : MirTy :=
  match OpenMirTy.toClosedMirTy? ty with
  | some mty => mty
  | none => .unsupported

/-- Total Day-1 erasure of `OpenProjectionElem`. -/
@[expose] noncomputable def eraseOpenProjectionElem :
    OpenProjectionElem → ProjectionElem
  | .deref => .deref
  | .field idx ty => .field idx (eraseOpenTy ty)
  | .unsupported => .unsupported

/-- Total Day-1 erasure of `OpenPlace`. -/
@[expose] noncomputable def eraseOpenPlace (p : OpenPlace) : Place :=
  { localId := p.localId
  , projection := p.projection.map eraseOpenProjectionElem }

/-- Total Day-1 erasure of `OpenOperand`. -/
@[expose] noncomputable def eraseOpenOperand : OpenOperand → Operand
  | .copy p => .copy (eraseOpenPlace p)
  | .move p => .move (eraseOpenPlace p)
  | .constant c => .constant { ty := eraseOpenTy c.ty, lit := c.lit }

/-- Total Day-1 erasure of `OpenRvalue`. -/
@[expose] noncomputable def eraseOpenRvalue : OpenRvalue → Rvalue
  | .use op => .use (eraseOpenOperand op)
  | .binaryOp op lhs rhs =>
      .binaryOp op (eraseOpenOperand lhs) (eraseOpenOperand rhs)
  | .unaryOp op opnd => .unaryOp op (eraseOpenOperand opnd)
  | .cast kind opnd ty => .cast kind (eraseOpenOperand opnd) (eraseOpenTy ty)
  | .discriminant p => .discriminant (eraseOpenPlace p)
  | .ref m p => .ref m (eraseOpenPlace p)
  | .addressOf m p => .addressOf m (eraseOpenPlace p)
  | .aggregateTuple fs => .aggregateTuple (fs.map eraseOpenOperand)
  | .unsupported => .unsupported

/-- Total Day-1 erasure of `OpenStatementKind`. -/
@[expose] noncomputable def eraseOpenStatementKind :
    OpenStatementKind → StatementKind
  | .assign dst rv => .assign (eraseOpenPlace dst) (eraseOpenRvalue rv)
  | .storageLive l => .storageLive l
  | .storageDead l => .storageDead l
  | .nop => .nop
  | .unsupported => .unsupported

/-- Total Day-1 erasure of `OpenTerminatorKind`. `.traitCall` and generic
`.call` with non-empty substitutions erase to `.unsupported`. -/
@[expose] noncomputable def eraseOpenTerminatorKind :
    OpenTerminatorKind → TerminatorKind
  | .goto t => .goto t
  | .switchInt d tgts => .switchInt (eraseOpenOperand d) tgts
  | .return_ => .return_
  | .unreachable => .unreachable
  | .unwindResume => .unwindResume
  | .assert cond exp msg tgt uw =>
      .assert (eraseOpenOperand cond) exp msg tgt uw
  | .call callee substs args dst tgt uw =>
      match substs with
      | [] =>
          .call callee (args.map eraseOpenOperand) (eraseOpenPlace dst) tgt uw
      | _ :: _ => .unsupported
  | .traitCall _ _ _ _ _ _ _ _ => .unsupported
  | .unsupported => .unsupported

/-- Total Day-1 erasure of `OpenBasicBlock`. -/
@[expose] noncomputable def eraseOpenBasicBlock (bb : OpenBasicBlock) :
    BasicBlock :=
  { statements := bb.statements.map eraseOpenStatementKind
  , terminator := eraseOpenTerminatorKind bb.terminator
  , cleanup := bb.cleanup }

/-- Substitute `σ` using `reg`, normalize associated projections, and erase
an `OpenBody` to a closed Day-1 `Body`. -/
@[expose] noncomputable def eraseOpenBody (reg : TraitRegistry)
    (σ : List OpenMirTy) (ob : OpenBody) : Body :=
  let inst := OpenBody.subst reg normFuel σ ob
  { argumentCount := inst.argumentCount
  , locals := inst.locals.map eraseOpenTy
  , basicBlocks := inst.basicBlocks.map eraseOpenBasicBlock
  , isUnsafe := inst.isUnsafe
  , identity := inst.identity }

/-- Substitute `σ` across every body in `prog` and erase to a closed Day-1
`Program`. -/
@[expose] noncomputable def eraseOpenProgram (σ : List OpenMirTy)
    (prog : OpenProgram) : Program :=
  { bodies := prog.bodies.map (eraseOpenBody prog.traitRegistry σ)
  , entryDefId := prog.entryDefId
  , pointerWidthBits := prog.pointerWidthBits
  , mirProfileVersion := prog.mirProfileVersion
  , scope := prog.scope }

/-- Evaluate a list of closed `OpenMirTy`s to `TypeLayoutSpec`s. -/
@[expose] noncomputable def evalSubstSpecs (prog : OpenProgram)
    (env : OpenExecEnv) (σ : List OpenMirTy) : Option (List TypeLayoutSpec) :=
  evalNormOpenTySpecList env.typeSpecs
    (σ.map (normalizeOpenTy prog.traitRegistry normFuel))

/-! ## Part II: Pure Layout, Registry, List, and Bool Lemmas -/

theorem length_map_eq {α β : Type} (f : α → β) :
    ∀ xs : List α, (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (length_map_eq f xs)

/-- Length of `repeatItem x n` equals `n`. -/
theorem length_repeatItem {α : Type} (x : α) :
    ∀ n : Nat, (repeatItem x n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (length_repeatItem x n)

/-- Length of `xs ++ ys` equals `xs.length + ys.length`. -/
theorem length_append_eq {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], _ => Eq.symm (Nat.zero_add _)
  | _ :: xs, ys =>
      Eq.trans (congrArg Nat.succ (length_append_eq xs ys))
        (Eq.symm (Nat.succ_add xs.length ys.length))

/-- Length of `repeatConcat xs m` equals `xs.length * m`. -/
theorem length_repeatConcat {α : Type} (xs : List α) :
    ∀ m : Nat, (repeatConcat xs m).length = xs.length * m
  | 0 => Eq.symm (Nat.mul_zero xs.length)
  | m + 1 =>
      Eq.trans (length_append_eq xs (repeatConcat xs m))
        (Eq.trans
          (Nat.add_comm xs.length (repeatConcat xs m).length)
          (Eq.trans
            (congrArg (fun k => k + xs.length) (length_repeatConcat xs m))
            (Eq.symm (Nat.mul_succ xs.length m))))

/-- Exponent step `Nat.pow a (n + 1) = Nat.pow a n * a`. -/
theorem nat_pow_succ_eq (a n : Nat) : Nat.pow a (n + 1) = Nat.pow a n * a :=
  rfl

/-- Exponent addition law `Nat.pow a (b + c) = Nat.pow a b * Nat.pow a c`. -/
theorem nat_pow_add (a b : Nat) :
    ∀ c : Nat, Nat.pow a (b + c) = Nat.pow a b * Nat.pow a c
  | 0 => Eq.symm (Nat.mul_one (Nat.pow a b))
  | c + 1 => by
      rw [← Nat.add_assoc, nat_pow_succ_eq a (b + c), nat_pow_add a b c,
        nat_pow_succ_eq a c, Nat.mul_assoc]

/-- Witness that `32 ≤ isizeMax`. -/
theorem le_isizeMax_32 : 32 ≤ isizeMax :=
  Nat.le_sub_of_add_le
    (Nat.le_trans (show 32 + 1 ≤ Nat.pow 2 6 from by decide)
      (Nat.pow_le_pow_right (by decide) (by decide)))

/-- Any `n ≤ 32` fits within `isizeMax`. -/
theorem le_isizeMax_of_le_32 {n : Nat} (h : n ≤ 32) : n ≤ isizeMax :=
  Nat.le_trans h le_isizeMax_32

/-- `Bool.and` left conjunct helper. -/
theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => cases h

/-- `Bool.and` right conjunct helper. -/
theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => cases h

/-- `Bool.and` constructor helper. -/
theorem bool_and_eq_true {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  subst ha hb; rfl

/-- `Bool.or` left-false helper. -/
theorem bool_or_eq_false_left {a b : Bool} (h : (a || b) = false) :
    a = false := by
  cases a with
  | false => rfl
  | true => cases h

/-- `Bool.or` right-false helper. -/
theorem bool_or_eq_false_right {a b : Bool} (h : (a || b) = false) :
    b = false := by
  cases a with
  | false => exact h
  | true => cases h

/-- Negated boolean helper: `!b = true → b = false`. -/
theorem not_bool_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => cases h

/-- Negated boolean helper: `!b = false → b = true`. -/
theorem not_bool_eq_false {b : Bool} (h : (!b) = false) : b = true := by
  cases b with
  | true => rfl
  | false => cases h

/-- `Nat.beq a b = true` implies `a = b`. -/
theorem nat_beq_eq {a b : Nat} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

/-- `Trusted.MirSemantics.getElem?` coincides with `openListGet?`. -/
theorem getElem?_eq_openListGet? {α : Type} :
    ∀ (xs : List α) (i : Nat),
      Trusted.MirSemantics.getElem? xs i = openListGet? xs i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => getElem?_eq_openListGet? xs i

/-- Lookup in `xs.map f` via `Trusted.MirSemantics.getElem?`. -/
theorem mirGetElem?_map {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat),
      Trusted.MirSemantics.getElem? (xs.map f) i =
        (Trusted.MirSemantics.getElem? xs i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => mirGetElem?_map f xs i

/-- Lookup in `xs.map f` via `openListGet?`. -/
theorem openListGet?_map {α β : Type} (f : α → β) (xs : List α) (i : Nat) :
    openListGet? (xs.map f) i = (openListGet? xs i).map f := by
  rw [← getElem?_eq_openListGet?, ← getElem?_eq_openListGet?]
  exact mirGetElem?_map f xs i

/-- Lookup in `List.replicate ys.length x` when `openListGet? ys i = some y`.
-/
theorem openListGet?_replicate {α β : Type} (x : β) :
    ∀ (ys : List α) (i : Nat) (y : α),
      openListGet? ys i = some y →
      openListGet? (List.replicate ys.length x) i = some x
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => rfl
  | _ :: ys, i + 1, y, h => openListGet?_replicate x ys i y h

/-- Membership in `xs.map f`. -/
theorem mem_of_mem_map {α β : Type} (f : α → β) :
    ∀ {xs : List α} {y : β}, y ∈ xs.map f → ∃ x, x ∈ xs ∧ f x = y
  | [], _, h => by cases h
  | x :: xs, y, h => by
      cases h with
      | head _ => exact ⟨x, List.Mem.head xs, rfl⟩
      | tail _ hMem =>
          let ⟨x', hx', hEq⟩ := mem_of_mem_map f hMem
          exact ⟨x', List.Mem.tail x hx', hEq⟩

theorem openTyListNoOpenTuple_mem :
    ∀ (xs : List OpenMirTy) (a : OpenMirTy),
      openTyListNoOpenTuple xs = true → a ∈ xs → openTyNoOpenTuple a = true
  | [], _, _, h => by cases h
  | x :: xs, a, hTup, hMem => by
      dsimp only [openTyListNoOpenTuple] at hTup
      cases hMem with
      | head _ => exact bool_and_left hTup
      | tail _ ht => exact openTyListNoOpenTuple_mem xs a (bool_and_right hTup) ht

theorem mem_map_of_mem {α β : Type} (f : α → β) :
    ∀ {xs : List α} {a : α}, a ∈ xs → f a ∈ xs.map f
  | [], _, h => by cases h
  | _ :: _, _, .head _ => List.Mem.head _
  | x :: _, _, .tail _ ht => List.Mem.tail (f x) (mem_map_of_mem f ht)

/-- `xs.all p = true` yields `p x = true` at indexed element `x`. -/
theorem all_getElem?_eq_true {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {i : Nat} {x : α},
      xs.all p = true → Trusted.MirSemantics.getElem? xs i = some x →
      p x = true
  | [], _, _, _, h => by cases h
  | x :: _, 0, y, hAll, hEq => by
      cases hEq
      simp only [List.all_cons] at hAll
      exact bool_and_left hAll
  | _ :: xs, i + 1, y, hAll, hEq => by
      simp only [List.all_cons] at hAll
      exact all_getElem?_eq_true (bool_and_right hAll) hEq

/-- `natListBeq xs xs = true`. -/
theorem natListBeq_self : ∀ xs : List Nat, natListBeq xs xs = true
  | [] => rfl
  | x :: xs => by
      unfold natListBeq
      rw [Nat.beq_refl, natListBeq_self xs]
      rfl

/-- `natListBeq xs ys = true → xs = ys`. -/
theorem natListBeq_eq :
    ∀ {xs ys : List Nat}, natListBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      unfold natListBeq at h
      have hxy := nat_beq_eq (bool_and_left h)
      have hxs := natListBeq_eq (bool_and_right h)
      subst hxy hxs; rfl

/-- `IntWidth.beq` is reflexive. -/
theorem intWidth_beq_self : ∀ w : IntWidth, IntWidth.beq w w = true
  | .i8 | .i16 | .i32 | .i64 | .i128 | .isize => rfl

/-- `IntWidth.beq` implies equality. -/
theorem intWidth_beq_eq : ∀ {a b : IntWidth}, IntWidth.beq a b = true → a = b
  | .i8, .i8, _ => rfl | .i16, .i16, _ => rfl | .i32, .i32, _ => rfl
  | .i64, .i64, _ => rfl | .i128, .i128, _ => rfl | .isize, .isize, _ => rfl

/-- `Mutability.beq` implies equality. -/
theorem mutability_beq_eq :
    ∀ {a b : Mutability}, Mutability.beq a b = true → a = b
  | .shared, .shared, _ => rfl
  | .mut, .mut, _ => rfl

/-- `EnumTagRepr.beq` is reflexive. -/
theorem enumTagRepr_beq_self :
    ∀ r : EnumTagRepr, EnumTagRepr.beq r r = true
  | .zeroSized => rfl
  | .scalar w s => by
      dsimp only [EnumTagRepr.beq]
      rw [intWidth_beq_self w]
      cases s <;> rfl

/-- `EnumTagRepr.beq` implies equality. -/
theorem enumTagRepr_beq_eq :
    ∀ {a b : EnumTagRepr}, EnumTagRepr.beq a b = true → a = b
  | .zeroSized, .zeroSized, _ => rfl
  | .scalar w₁ s₁, .scalar w₂ s₂, h => by
      dsimp only [EnumTagRepr.beq] at h
      have hw := intWidth_beq_eq (bool_and_left h)
      have hs := eq_of_beq (bool_and_right h)
      subst hw hs; rfl

/-- `EnumTy.beq` is reflexive. -/
theorem enumTy_beq_self (e : EnumTy) : EnumTy.beq e e = true := by
  unfold EnumTy.beq
  rw [Nat.beq_refl e.id, intWidth_beq_self e.discrWidth,
    enumTagRepr_beq_self e.tagRepr, natListBeq_self e.discriminants]
  cases e.discrSigned <;> rfl

/-- `StructLayout.beq` is reflexive. -/
theorem structLayout_beq_self (l : StructLayout) :
    StructLayout.beq l l = true := by
  unfold StructLayout.beq
  rw [Nat.beq_refl l.id, Nat.beq_refl l.size, Nat.beq_refl l.alignLog2,
    natListBeq_self l.fieldOffsets]
  rfl

/-- `EnumTy.beq` implies equality. -/
theorem enumTy_beq_eq : ∀ {a b : EnumTy}, EnumTy.beq a b = true → a = b
  | ⟨id₁, w₁, s₁, t₁, d₁⟩, ⟨id₂, w₂, s₂, t₂, d₂⟩, h => by
      unfold EnumTy.beq at h
      have hd := natListBeq_eq (bool_and_right h)
      have h1 := bool_and_left h
      have ht := enumTagRepr_beq_eq (bool_and_right h1)
      have h2 := bool_and_left h1
      have hs := eq_of_beq (bool_and_right h2)
      have h3 := bool_and_left h2
      have hi := nat_beq_eq (bool_and_left h3)
      have hw := intWidth_beq_eq (bool_and_right h3)
      subst hi hw hs ht hd; rfl

/-- `ByteRole.beq` is reflexive. -/
theorem byteRole_beq_self : ∀ r : ByteRole, ByteRole.beq r r = true
  | .padding => rfl
  | .valueByte .anyByte | .valueByte .boolByte
  | .valueByte .orderingByte => rfl
  | .valueByte (.charScalar p) => Nat.beq_refl p
  | .valueByte (.intRange lo hi w) => by
      change (Nat.beq lo lo && Nat.beq hi hi && IntWidth.beq w w) = true
      rw [Nat.beq_refl, Nat.beq_refl, intWidth_beq_self w]
      rfl
  | .valueByte (.enumDiscr ety) => enumTy_beq_self ety
  | .valueByte (.refPtr al r) => by
      change (Nat.beq al al && (r == r)) = true
      rw [Nat.beq_refl]
      cases r <;> rfl

/-- `byteRolesBeq rs rs = true` for any `rs`. -/
theorem byteRolesBeq_self : ∀ rs : List ByteRole, byteRolesBeq rs rs = true
  | [] => rfl
  | r :: rs => by
      change (ByteRole.beq r r && byteRolesBeq rs rs) = true
      rw [byteRole_beq_self r, byteRolesBeq_self rs]
      rfl

/-- `allRolesMatchExact r (repeatItem r n) = true`. -/
theorem allRolesMatchExact_repeatItem (r : ByteRole) :
    ∀ n : Nat, allRolesMatchExact r (repeatItem r n) = true
  | 0 => rfl
  | n + 1 => by
      change (ByteRole.beq r r &&
        allRolesMatchExact r (repeatItem r n)) = true
      rw [byteRole_beq_self r, allRolesMatchExact_repeatItem r n]
      rfl

mutual
/-- `OpenMirTy.beq` implies equality (with `OpenMirTy.beqList`). -/
theorem openMirTy_beq_eq :
    ∀ {a b : OpenMirTy}, OpenMirTy.beq a b = true → a = b
  | .bool, b, h => by
      cases b with
      | bool => exact rfl
      | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | slice _ | array _ _ | adt _ _ | ref _ _ | rawPtr _ _ | param _
      | assocProj _ _ _ _ | unsupported =>
          nomatch h
  | .int w₁ s₁, b, h => by
      cases b with
      | int w₂ s₂ =>
          change (IntWidth.beq w₁ w₂ && (s₁ == s₂)) = true at h
          have hw := intWidth_beq_eq (bool_and_left h)
          have hs := eq_of_beq (bool_and_right h)
          subst hw hs; rfl
      | bool | unit | never | char | ordering | enum _ | tuple _ | slice _
      | array _ _ | adt _ _ | ref _ _ | rawPtr _ _ | param _
      | assocProj _ _ _ _ | unsupported =>
          nomatch h
  | .unit, b, h => by
      cases b with
      | unit => exact rfl
      | bool | int _ _ | never | char | ordering | enum _ | tuple _
      | slice _ | array _ _ | adt _ _ | ref _ _ | rawPtr _ _ | param _
      | assocProj _ _ _ _ | unsupported =>
          nomatch h
  | .never, b, h => by
      cases b with
      | never => exact rfl
      | bool | int _ _ | unit | char | ordering | enum _ | tuple _
      | slice _ | array _ _ | adt _ _ | ref _ _ | rawPtr _ _ | param _
      | assocProj _ _ _ _ | unsupported =>
          nomatch h
  | .char, b, h => by
      cases b with
      | char => exact rfl
      | bool | int _ _ | unit | never | ordering | enum _ | tuple _
      | slice _ | array _ _ | adt _ _ | ref _ _ | rawPtr _ _ | param _
      | assocProj _ _ _ _ | unsupported =>
          nomatch h
  | .ordering, b, h => by
      cases b with
      | ordering => exact rfl
      | bool | int _ _ | unit | never | char | enum _ | tuple _ | slice _
      | array _ _ | adt _ _ | ref _ _ | rawPtr _ _ | param _
      | assocProj _ _ _ _ | unsupported =>
          nomatch h
  | .enum e₁, b, h => by
      cases b with
      | enum e₂ => exact congrArg OpenMirTy.enum (enumTy_beq_eq h)
      | bool | int _ _ | unit | never | char | ordering | tuple _
      | slice _ | array _ _ | adt _ _ | ref _ _ | rawPtr _ _ | param _
      | assocProj _ _ _ _ | unsupported =>
          nomatch h
  | .tuple fs₁, b, h => by
      cases b with
      | tuple fs₂ =>
          exact
            congrArg OpenMirTy.tuple (openMirTyList_beq_eq h)
      | bool | int _ _ | unit | never | char | ordering | enum _ | slice _
      | array _ _ | adt _ _ | ref _ _ | rawPtr _ _ | param _
      | assocProj _ _ _ _ | unsupported =>
          nomatch h
  | .slice e₁, b, h => by
      cases b with
      | slice e₂ =>
          exact
            congrArg OpenMirTy.slice (openMirTy_beq_eq h)
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | array _ _ | adt _ _ | ref _ _ | rawPtr _ _ | param _
      | assocProj _ _ _ _ | unsupported =>
          nomatch h
  | .array e₁ n₁, b, h => by
      cases b with
      | array e₂ n₂ =>
          change (OpenMirTy.beq e₁ e₂ && Nat.beq n₁ n₂) = true at h
          have he := openMirTy_beq_eq (bool_and_left h)
          have hn := nat_beq_eq (bool_and_right h)
          subst he hn; rfl
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | slice _ | adt _ _ | ref _ _ | rawPtr _ _ | param _
      | assocProj _ _ _ _ | unsupported =>
          nomatch h
  | .adt id₁ as₁, b, h => by
      cases b with
      | adt id₂ as₂ =>
          change (Nat.beq id₁ id₂ && OpenMirTy.beqList as₁ as₂) = true at h
          have hi := nat_beq_eq (bool_and_left h)
          have ha := openMirTyList_beq_eq (bool_and_right h)
          subst hi ha; rfl
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | slice _ | array _ _ | ref _ _ | rawPtr _ _ | param _
      | assocProj _ _ _ _ | unsupported =>
          nomatch h
  | .ref m₁ p₁, b, h => by
      cases b with
      | ref m₂ p₂ =>
          change (Mutability.beq m₁ m₂ && OpenMirTy.beq p₁ p₂) = true at h
          have hm := mutability_beq_eq (bool_and_left h)
          have hp := openMirTy_beq_eq (bool_and_right h)
          subst hm hp; rfl
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | slice _ | array _ _ | adt _ _ | rawPtr _ _ | param _
      | assocProj _ _ _ _ | unsupported =>
          nomatch h
  | .rawPtr m₁ p₁, b, h => by
      cases b with
      | rawPtr m₂ p₂ =>
          change (Mutability.beq m₁ m₂ && OpenMirTy.beq p₁ p₂) = true at h
          have hm := mutability_beq_eq (bool_and_left h)
          have hp := openMirTy_beq_eq (bool_and_right h)
          subst hm hp; rfl
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | slice _ | array _ _ | adt _ _ | ref _ _ | param _
      | assocProj _ _ _ _ | unsupported =>
          nomatch h
  | .param id₁, b, h => by
      cases b with
      | param id₂ =>
          exact
            congrArg OpenMirTy.param (nat_beq_eq h)
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | slice _ | array _ _ | adt _ _ | ref _ _ | rawPtr _ _
      | assocProj _ _ _ _ | unsupported =>
          nomatch h
  | .assocProj s₁ tr₁ as₁ i₁, b, h => by
      cases b with
      | assocProj s₂ tr₂ as₂ i₂ =>
          change (OpenMirTy.beq s₁ s₂ && Nat.beq tr₁ tr₂ &&
            OpenMirTy.beqList as₁ as₂ && Nat.beq i₁ i₂) = true at h
          have hi := nat_beq_eq (bool_and_right h)
          have h1 := bool_and_left h
          have ha := openMirTyList_beq_eq (bool_and_right h1)
          have h2 := bool_and_left h1
          have hs := openMirTy_beq_eq (bool_and_left h2)
          have ht := nat_beq_eq (bool_and_right h2)
          subst hs ht ha hi; rfl
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | slice _ | array _ _ | adt _ _ | ref _ _ | rawPtr _ _ | param _
      | unsupported =>
          nomatch h
  | .unsupported, b, h => by
      cases b with
      | unsupported => exact rfl
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | slice _ | array _ _ | adt _ _ | ref _ _ | rawPtr _ _ | param _
      | assocProj _ _ _ _ =>
          nomatch h

theorem openMirTyList_beq_eq :
      ∀ {xs ys : List OpenMirTy}, OpenMirTy.beqList xs ys = true → xs = ys
    | [], [], _ => rfl
    | x :: xs, y :: ys, h => by
        change (OpenMirTy.beq x y && OpenMirTy.beqList xs ys) = true at h
        rw [openMirTy_beq_eq (bool_and_left h),
          openMirTyList_beq_eq (bool_and_right h)]
end

/-- `ImplKey.beq a b = true` implies `a = b`. -/
theorem implKey_beq_eq :
    ∀ {a b : ImplKey}, ImplKey.beq a b = true → a = b
  | ⟨s₁, t₁, a₁⟩, ⟨s₂, t₂, a₂⟩, h => by
      unfold ImplKey.beq at h
      have ha := openMirTyList_beq_eq (bool_and_right h)
      have h1 := bool_and_left h
      have hs := openMirTy_beq_eq (bool_and_left h1)
      have ht := nat_beq_eq (bool_and_right h1)
      subst hs ht ha; rfl

/-- If `implKeyInRegistry key reg = false`, then `lookupImpl reg key = none`. -/
theorem implKeyInRegistry_false_lookupImpl_none (key : ImplKey) :
    ∀ reg : TraitRegistry,
      implKeyInRegistry key reg = false → lookupImpl reg key = none
  | [], _ => rfl
  | (k, b) :: rest, h => by
      have hNeq := bool_or_eq_false_left h
      have hTail := bool_or_eq_false_right h
      change (if ImplKey.beq k key then some b else lookupImpl rest key) = none
      rw [hNeq]
      exact implKeyInRegistry_false_lookupImpl_none key rest hTail

/-- Coherence uniqueness: in any well-formed `TraitRegistry`, the head entry
`k` cannot be shadowed or duplicated anywhere in `rest`. -/
theorem traitRegistryWf_no_tail_shadow (k : ImplKey) (b : ImplBinding)
    (rest : TraitRegistry)
    (hWf : TraitRegistryWf ((k, b) :: rest) = true) :
    lookupImpl rest k = none := by
  have hDistinct := bool_and_left hWf
  have hNotIn := bool_and_left hDistinct
  revert hNotIn
  cases hIn : implKeyInRegistry k rest with
  | false =>
      intro hNotIn
      exact implKeyInRegistry_false_lookupImpl_none k rest hIn
  | true =>
      intro hNotIn
      cases hNotIn

/-- Look up element `idx` in `xs` while proving `WellFormedTypeLayoutSpec` if
`AllParamSpecsWf xs` holds. -/
theorem allParamSpecsWf_get? :
    ∀ (xs : List TypeLayoutSpec) (idx : Nat) (spec : TypeLayoutSpec),
      AllParamSpecsWf xs → openListGet? xs idx = some spec →
        WellFormedTypeLayoutSpec spec
  | [], _, _, _, h => by cases h
  | s :: _, 0, spec, hWf, hEq => by
      cases hEq
      exact hWf.1
  | _ :: xs, n + 1, spec, hWf, hEq =>
      allParamSpecsWf_get? xs n spec hWf.2 hEq

/-- Helper proving `Nat.mod (2^56) (2^al) = 0` for `al ≤ 29`. -/
theorem pow56_mod_pow_eq_zero (al : Nat) (hAl : al ≤ 29) :
    Nat.mod (Nat.pow 2 56) (Nat.pow 2 al) = 0 := by
  have hSub : al ≤ 56 := Nat.le_trans hAl (by decide)
  have hAdd : al + (56 - al) = 56 := Nat.add_sub_of_le hSub
  have hComm : (56 - al) + al = 56 := by
    rw [Nat.add_comm]; exact hAdd
  rw [← hComm, nat_pow_add 2 (56 - al) al]
  exact Nat.mul_mod_left (Nat.pow 2 (56 - al)) (Nat.pow 2 al)

/-- Helper proving `LangValid` succeeds on plain zero bytes for `intRoles w`.
-/
theorem int_zero_bytes_valid :
    ∀ w : IntWidth,
      LangValid (intTypeLayoutSpec w) .none
        (repeatItem (.init (0 : UInt8) none) w.byteSize)
  | .i8 => by unfold LangValid; rfl
  | .i16 => by unfold LangValid; rfl
  | .i32 => by unfold LangValid; rfl
  | .i64 => by unfold LangValid; rfl
  | .isize => by unfold LangValid; rfl
  | .i128 => by unfold LangValid; rfl

/-- `boolTypeLayoutSpec` satisfies `WellFormedTypeLayoutSpec`. -/
theorem wellFormed_boolTypeLayoutSpec :
    WellFormedTypeLayoutSpec boolTypeLayoutSpec := by
  refine ⟨fun _ => ⟨1, [.valueByte .boolByte], rfl, rfl, rfl⟩,
    ?_, ?_, by decide,
    fun _ => ⟨fun _ => ⟨[.init 0 none], by unfold LangValid; rfl⟩,
      fun h => by cases h⟩⟩
  · intro m sz h
    cases m with
    | none => cases h; exact ⟨le_isizeMax_of_le_32 (by decide), _, rfl, rfl⟩
    | sliceLen _ | vtable _ => cases h
  · intro m rs h
    cases m with
    | none => cases h; exact ⟨1, rfl, rfl⟩
    | sliceLen _ | vtable _ => cases h

/-- `unitTypeLayoutSpec` satisfies `WellFormedTypeLayoutSpec`. -/
theorem wellFormed_unitTypeLayoutSpec :
    WellFormedTypeLayoutSpec unitTypeLayoutSpec := by
  refine ⟨fun _ => ⟨0, [], rfl, rfl, rfl⟩, ?_, ?_, by decide,
    fun _ => ⟨fun _ => ⟨[], by unfold LangValid; rfl⟩,
      fun h => by cases h⟩⟩
  · intro m sz h
    cases m with
    | none => cases h; exact ⟨le_isizeMax_of_le_32 (by decide), _, rfl, rfl⟩
    | sliceLen _ | vtable _ => cases h
  · intro m rs h
    cases m with
    | none => cases h; exact ⟨0, rfl, rfl⟩
    | sliceLen _ | vtable _ => cases h

/-- `intTypeLayoutSpec w` satisfies `WellFormedTypeLayoutSpec`. -/
theorem wellFormed_intTypeLayoutSpec (w : IntWidth) :
    WellFormedTypeLayoutSpec (intTypeLayoutSpec w) := by
  have hSz : (intLayout w).size = w.byteSize := by
    cases w <;> rfl
  have hSzLe : (intLayout w).size ≤ 32 := by
    cases w <;> decide
  have hAl : (intLayout w).alignLog2 ≤ maxAlignLog2 := by
    cases w <;> decide
  have hRolesLen : (intRoles w).length = (intLayout w).size := by
    rw [intRoles, length_repeatItem, hSz]
  refine ⟨fun _ => ⟨(intLayout w).size, intRoles w, rfl, rfl, hRolesLen⟩,
    ?_, ?_, hAl, fun _ => ⟨fun _ => ?_, fun h => by cases h⟩⟩
  · intro m sz h
    cases m with
    | none =>
        cases h
        exact ⟨le_isizeMax_of_le_32 hSzLe, intRoles w, rfl, hRolesLen⟩
    | sliceLen _ | vtable _ => cases h
  · intro m rs h
    cases m with
    | none =>
        cases h
        exact ⟨(intLayout w).size, rfl, hRolesLen⟩
    | sliceLen _ | vtable _ => cases h
  · exact ⟨repeatItem (.init 0 none) w.byteSize, int_zero_bytes_valid w⟩

/-- Witness of a valid 8-byte aligned provenance-carrying reference (`2^56`).
-/
@[expose] noncomputable def validRefPtrBytes8 : List AllocByte :=
  [ .init 1 (some 1), .init 0 (some 1), .init 0 (some 1), .init 0 (some 1),
    .init 0 (some 1), .init 0 (some 1), .init 0 (some 1), .init 0 (some 1) ]

/-- `checkRefPtrSpan al validRefPtrBytes8 = true` whenever `al ≤ 29`. -/
theorem checkRefPtrSpan_validRefPtrBytes8 (al : Nat) (hAl : al ≤ 29) :
    checkRefPtrSpan al validRefPtrBytes8 = true := by
  unfold checkRefPtrSpan validRefPtrBytes8
  have hProv :
      initProvBytes?
          [ AllocByte.init 1 (some 1), AllocByte.init 0 (some 1),
            AllocByte.init 0 (some 1), AllocByte.init 0 (some 1),
            AllocByte.init 0 (some 1), AllocByte.init 0 (some 1),
            AllocByte.init 0 (some 1), AllocByte.init 0 (some 1) ] =
        some [1, 0, 0, 0, 0, 0, 0, 0] := rfl
  rw [hProv]
  dsimp only
  have hDec :
      decodeUInt profileTargetEndian [1, 0, 0, 0, 0, 0, 0, 0] =
        Nat.pow 2 56 := rfl
  rw [hDec, pow56_mod_pow_eq_zero al hAl]
  rfl

/-- `allBytesMatchRolesAux` helper for 8-byte `rawPtr` roles followed by
`rTail`. -/
theorem allBytesMatchRolesAux_rawPtr8 (f : Nat) (al : Nat)
    (bTail : List AllocByte) (rTail : List ByteRole)
    (hTail : allBytesMatchRolesAux f bTail rTail = true) :
    allBytesMatchRolesAux (f + 8)
      (repeatItem (.init (0 : UInt8) none) 8 ++ bTail)
      (repeatItem (ByteRole.valueByte (.refPtr al false)) 8 ++ rTail) =
      true := by
  simp [repeatItem, allBytesMatchRolesAux, ByteMatchesRoleBool, hTail]

/-- `allBytesMatchRolesAux` helper for 8-byte `refPtr al true` span followed by
`rTail`. -/
theorem allBytesMatchRolesAux_refPtr8 (f : Nat) (al : Nat) (hAl : al ≤ 29)
    (bTail : List AllocByte) (rTail : List ByteRole)
    (hTail : allBytesMatchRolesAux f bTail rTail = true) :
    allBytesMatchRolesAux (f + 1)
      (validRefPtrBytes8 ++ bTail)
      (repeatItem (ByteRole.valueByte (.refPtr al true)) 8 ++ rTail) =
      true := by
  have hSpan : checkRefPtrSpan al validRefPtrBytes8 = true :=
    checkRefPtrSpan_validRefPtrBytes8 al hAl
  have hRoles :
      allRolesMatchExact (ByteRole.valueByte (.refPtr al true))
        (repeatItem (ByteRole.valueByte (.refPtr al true)) 8) = true :=
    allRolesMatchExact_repeatItem (ByteRole.valueByte (.refPtr al true)) 8
  have hHead :
      ByteMatchesRoleBool (AllocByte.init 1 (some 1))
        (ByteRole.valueByte (.refPtr al true)) = true := rfl
  let r := ByteRole.valueByte (.refPtr al true)
  have hSplitB :
      takeSplit? 8
          (AllocByte.init 1 (some 1) :: AllocByte.init 0 (some 1) ::
            AllocByte.init 0 (some 1) :: AllocByte.init 0 (some 1) ::
            AllocByte.init 0 (some 1) :: AllocByte.init 0 (some 1) ::
            AllocByte.init 0 (some 1) :: AllocByte.init 0 (some 1) :: bTail) =
        some (validRefPtrBytes8, bTail) := rfl
  have hSplitR :
      takeSplit? 8 (r :: r :: r :: r :: r :: r :: r :: r :: rTail) =
        some (repeatItem r 8, rTail) := rfl
  unfold validRefPtrBytes8 repeatItem
  simp only [List.cons_append, List.nil_append]
  unfold allBytesMatchRolesAux
  change (if !ByteMatchesRoleBool (AllocByte.init 1 (some 1)) r then false
    else
      match takeSplit? 8
              (AllocByte.init 1 (some 1) :: AllocByte.init 0 (some 1) ::
                AllocByte.init 0 (some 1) :: AllocByte.init 0 (some 1) ::
                AllocByte.init 0 (some 1) :: AllocByte.init 0 (some 1) ::
                AllocByte.init 0 (some 1) :: AllocByte.init 0 (some 1) :: bTail),
            takeSplit? 8 (r :: r :: r :: r :: r :: r :: r :: r :: rTail) with
      | some (bSpan, bRest), some (rSpan, rRest) =>
          allRolesMatchExact r rSpan && checkRefPtrSpan al bSpan &&
            allBytesMatchRolesAux f bRest rRest
      | _, _ => false) = true
  rw [hHead]
  rw [hSplitB, hSplitR]
  dsimp only
  rw [hRoles, hSpan, hTail]
  rfl

/-- `allBytesMatchRolesAux` helper for 8-byte `isize` metadata slice zeros. -/
theorem allBytesMatchRolesAux_meta8 :
    allBytesMatchRolesAux 9
      (repeatItem (.init (0 : UInt8) none) 8)
      (repeatItem (ByteRole.valueByte (.intRange 0 isizeMax .isize)) 8) =
      true := by
  rfl

/-- Helper: unsized `pointerTypeLayoutSpec` is well-formed. -/
theorem wellFormed_pointerTypeLayoutSpec_unsized (al : Nat) (isRef : Bool)
    (hAl : al ≤ maxAlignLog2) :
    WellFormedTypeLayoutSpec
      { isSized := true, alignLog2 := 3
      , sizeForMeta := fun m => match m with | .none => some 16 | _ => none
      , inhabited := true, hasUnsafeCell := false
      , rolesForMeta := fun m => match m with
        | .none =>
            some (repeatItem (ByteRole.valueByte (.refPtr al isRef)) 8 ++
              repeatItem (ByteRole.valueByte (.intRange 0 isizeMax .isize)) 8)
        | _ => none } := by
  let rs :=
    repeatItem (ByteRole.valueByte (.refPtr al isRef)) 8 ++
      repeatItem (ByteRole.valueByte (.intRange 0 isizeMax .isize)) 8
  have hRolesLen : rs.length = 16 := by
    rw [length_append_eq, length_repeatItem, length_repeatItem]
  refine ⟨fun _ => ⟨16, rs, rfl, rfl, hRolesLen⟩, ?_, ?_,
    (show (3 : Nat) ≤ maxAlignLog2 from by decide), ?_⟩
  · intro m sz h
    cases m with
    | none =>
        cases h; exact ⟨le_isizeMax_of_le_32 (by decide), rs, rfl, hRolesLen⟩
    | sliceLen _ | vtable _ => cases h
  · intro m rs' h
    cases m with
    | none => cases h; exact ⟨16, rfl, hRolesLen⟩
    | sliceLen _ | vtable _ => cases h
  · intro _
    refine ⟨fun _ => ?_, fun h => by cases h⟩
    cases isRef
    · refine ⟨repeatItem (AllocByte.init 0 none) 8 ++
          repeatItem (AllocByte.init 0 none) 8, ?_⟩
      dsimp only [LangValid, LangValidBool, allBytesMatchRolesBool]
      have hLen : (repeatItem (AllocByte.init 0 none) 8 ++
          repeatItem (AllocByte.init 0 none) 8).length = 16 := rfl
      have hP := allBytesMatchRolesAux_rawPtr8 9 al
        (repeatItem (AllocByte.init 0 none) 8)
        (repeatItem (ByteRole.valueByte (.intRange 0 isizeMax .isize)) 8)
        allBytesMatchRolesAux_meta8
      rw [hLen, hRolesLen]
      exact hP
    · refine ⟨validRefPtrBytes8 ++ repeatItem (AllocByte.init 0 none) 8, ?_⟩
      dsimp only [LangValid, LangValidBool, allBytesMatchRolesBool]
      have hLen : (validRefPtrBytes8 ++
          repeatItem (AllocByte.init 0 none) 8).length = 16 := rfl
      have hTail : allBytesMatchRolesAux 16
          (repeatItem (AllocByte.init 0 none) 8)
          (repeatItem (ByteRole.valueByte (.intRange 0 isizeMax .isize)) 8) =
          true := rfl
      have hP := allBytesMatchRolesAux_refPtr8 16 al hAl
        (repeatItem (AllocByte.init 0 none) 8)
        (repeatItem (ByteRole.valueByte (.intRange 0 isizeMax .isize)) 8)
        hTail
      rw [hLen, hRolesLen]
      exact hP

/-- Helper: sized `pointerTypeLayoutSpec` is well-formed. -/
theorem wellFormed_pointerTypeLayoutSpec_sized (al : Nat) (isRef : Bool)
    (hAl : al ≤ maxAlignLog2) :
    WellFormedTypeLayoutSpec
      { isSized := true, alignLog2 := 3
      , sizeForMeta := fun m => match m with | .none => some 8 | _ => none
      , inhabited := true, hasUnsafeCell := false
      , rolesForMeta := fun m => match m with
        | .none => some (repeatItem (ByteRole.valueByte (.refPtr al isRef)) 8)
        | _ => none } := by
  let rs := repeatItem (ByteRole.valueByte (.refPtr al isRef)) 8
  have hRolesLen : rs.length = 8 := length_repeatItem _ 8
  refine ⟨fun _ => ⟨8, rs, rfl, rfl, hRolesLen⟩, ?_, ?_,
    (show (3 : Nat) ≤ maxAlignLog2 from by decide), ?_⟩
  · intro m sz h
    cases m with
    | none =>
        cases h; exact ⟨le_isizeMax_of_le_32 (by decide), rs, rfl, hRolesLen⟩
    | sliceLen _ | vtable _ => cases h
  · intro m rs' h
    cases m with
    | none => cases h; exact ⟨8, rfl, hRolesLen⟩
    | sliceLen _ | vtable _ => cases h
  · intro _
    refine ⟨fun _ => ?_, fun h => by cases h⟩
    cases isRef
    · refine ⟨repeatItem (AllocByte.init 0 none) 8, ?_⟩
      dsimp only [LangValid, LangValidBool, allBytesMatchRolesBool]
      have hLen : (repeatItem (AllocByte.init 0 none) 8).length = 8 := rfl
      have hBase : allBytesMatchRolesAux 1 [] [] = true := rfl
      have h8 := allBytesMatchRolesAux_rawPtr8 1 al [] [] hBase
      simp only [List.append_nil] at h8
      rw [hLen, hRolesLen]
      exact h8
    · refine ⟨validRefPtrBytes8, ?_⟩
      dsimp only [LangValid, LangValidBool, allBytesMatchRolesBool]
      have hLen : validRefPtrBytes8.length = 8 := rfl
      have hBase : allBytesMatchRolesAux 8 [] [] = true := rfl
      have h8 := allBytesMatchRolesAux_refPtr8 8 al hAl [] [] hBase
      simp only [List.append_nil] at h8
      rw [hLen, hRolesLen]
      exact h8

/-- `pointerTypeLayoutSpec pointeeSpec isRef` satisfies
`WellFormedTypeLayoutSpec` whenever `pointeeSpec.alignLog2 ≤ maxAlignLog2`. -/
theorem wellFormed_pointerTypeLayoutSpec (pointeeSpec : TypeLayoutSpec)
    (isRef : Bool) (hAl : pointeeSpec.alignLog2 ≤ maxAlignLog2) :
    WellFormedTypeLayoutSpec (pointerTypeLayoutSpec pointeeSpec isRef) := by
  unfold pointerTypeLayoutSpec
  cases pointeeSpec.isSized with
  | false =>
      exact wellFormed_pointerTypeLayoutSpec_unsized pointeeSpec.alignLog2 isRef
        hAl
  | true =>
      exact wellFormed_pointerTypeLayoutSpec_sized pointeeSpec.alignLog2 isRef hAl

/-! ## Part III: Normalization Idempotence and Instantiation Transfer -/

mutual
/-- Any `isClosed` `OpenMirTy` satisfies `openMirTyNoParam = true`. -/
theorem openMirTy_isClosed_noParam :
    ∀ ty : OpenMirTy, OpenMirTy.isClosed ty = true →
      openMirTyNoParam ty = true
  | .bool, _ | .int _ _, _ | .unit, _ | .never, _ | .char, _ | .ordering, _
  | .enum _, _ => rfl
  | .param _, h | .assocProj _ _ _ _, h | .unsupported, h => by cases h
  | .slice e, h | .array e _, h | .ref _ e, h | .rawPtr _ e, h =>
      openMirTy_isClosed_noParam e h
  | .tuple fs, h | .adt _ fs, h => openMirTyList_isClosed_noParam fs h

theorem openMirTyList_isClosed_noParam :
      ∀ fs : List OpenMirTy, OpenMirTy.isClosedList fs = true →
        openMirTyListNoParam fs = true
    | [], _ => rfl
    | x :: xs, h => by
        dsimp only [OpenMirTy.isClosedList] at h
        dsimp only [openMirTyListNoParam]
        exact bool_and_eq_true (openMirTy_isClosed_noParam x (bool_and_left h))
          (openMirTyList_isClosed_noParam xs (bool_and_right h))
end

mutual
/-- Any `OpenMirTy` with `isClosed = true` is invariant under
`normalizeOpenTyStep`. -/
theorem normalizeOpenTyStep_isClosed (reg : TraitRegistry) :
    ∀ ty : OpenMirTy, OpenMirTy.isClosed ty = true →
      normalizeOpenTyStep reg ty = ty
  | .bool, _ | .int _ _, _ | .unit, _ | .never, _ | .char, _ | .ordering, _
  | .enum _, _ => rfl
  | .param _, h | .assocProj _ _ _ _, h | .unsupported, h => by cases h
  | .slice e, h => congrArg OpenMirTy.slice (normalizeOpenTyStep_isClosed reg e h)
  | .array e n, h =>
      congrArg (fun x => OpenMirTy.array x n)
        (normalizeOpenTyStep_isClosed reg e h)
  | .ref m p, h =>
      congrArg (OpenMirTy.ref m) (normalizeOpenTyStep_isClosed reg p h)
  | .rawPtr m p, h =>
      congrArg (OpenMirTy.rawPtr m) (normalizeOpenTyStep_isClosed reg p h)
  | .tuple fs, h =>
      congrArg OpenMirTy.tuple (normalizeOpenTyStepList_isClosed reg fs h)
  | .adt id args, h =>
      congrArg (OpenMirTy.adt id) (normalizeOpenTyStepList_isClosed reg args h)

theorem normalizeOpenTyStepList_isClosed (reg : TraitRegistry) :
      ∀ fs : List OpenMirTy, OpenMirTy.isClosedList fs = true →
        normalizeOpenTyStepList reg fs = fs
    | [], _ => rfl
    | x :: xs, h => by
        dsimp only [OpenMirTy.isClosedList] at h
        change normalizeOpenTyStep reg x ::
            normalizeOpenTyStepList reg xs = x :: xs
        rw [normalizeOpenTyStep_isClosed reg x (bool_and_left h),
          normalizeOpenTyStepList_isClosed reg xs (bool_and_right h)]
end

/-- Any `OpenMirTy` with `isClosed = true` is invariant under
`normalizeOpenTy`. -/
theorem normalizeOpenTy_isClosed (reg : TraitRegistry) :
    ∀ k : Nat, ∀ ty : OpenMirTy, OpenMirTy.isClosed ty = true →
      normalizeOpenTy reg k ty = ty
  | 0, _, _ => rfl
  | k + 1, ty, h => by
      unfold normalizeOpenTy
      rw [normalizeOpenTyStep_isClosed reg ty h]
      exact normalizeOpenTy_isClosed reg k ty h

mutual
/-- Any `OpenMirTy` with `isClosed = true` is invariant under
`OpenMirTy.subst σ`. -/
theorem openMirTy_subst_isClosed (σ : List OpenMirTy) :
    ∀ ty : OpenMirTy, OpenMirTy.isClosed ty = true →
      OpenMirTy.subst σ ty = ty
  | .bool, _ | .int _ _, _ | .unit, _ | .never, _ | .char, _ | .ordering, _
  | .enum _, _ => rfl
  | .param _, h | .assocProj _ _ _ _, h | .unsupported, h => by cases h
  | .slice e, h => congrArg OpenMirTy.slice (openMirTy_subst_isClosed σ e h)
  | .array e n, h =>
      congrArg (fun x => OpenMirTy.array x n) (openMirTy_subst_isClosed σ e h)
  | .ref m p, h =>
      congrArg (OpenMirTy.ref m) (openMirTy_subst_isClosed σ p h)
  | .rawPtr m p, h =>
      congrArg (OpenMirTy.rawPtr m) (openMirTy_subst_isClosed σ p h)
  | .tuple fs, h =>
      congrArg OpenMirTy.tuple (openMirTy_substList_isClosed σ fs h)
  | .adt id args, h =>
      congrArg (OpenMirTy.adt id) (openMirTy_substList_isClosed σ args h)

theorem openMirTy_substList_isClosed (σ : List OpenMirTy) :
      ∀ fs : List OpenMirTy, OpenMirTy.isClosedList fs = true →
        OpenMirTy.substList σ fs = fs
    | [], _ => rfl
    | x :: xs, h => by
        dsimp only [OpenMirTy.isClosedList] at h
        change OpenMirTy.subst σ x :: OpenMirTy.substList σ xs = x :: xs
        rw [openMirTy_subst_isClosed σ x (bool_and_left h),
          openMirTy_substList_isClosed σ xs (bool_and_right h)]
end

mutual
/-- Any `OpenMirTy` with `openMirTyNoParam = true` is invariant under
`OpenMirTy.subst σ`. -/
theorem openMirTy_subst_noParam (σ : List OpenMirTy) :
    ∀ ty : OpenMirTy, openMirTyNoParam ty = true →
      OpenMirTy.subst σ ty = ty
  | .bool, _ | .int _ _, _ | .unit, _ | .never, _ | .char, _ | .ordering, _
  | .enum _, _ | .unsupported, _ => rfl
  | .param _, h => by cases h
  | .slice e, h => congrArg OpenMirTy.slice (openMirTy_subst_noParam σ e h)
  | .array e n, h =>
      congrArg (fun x => OpenMirTy.array x n) (openMirTy_subst_noParam σ e h)
  | .ref m p, h =>
      congrArg (OpenMirTy.ref m) (openMirTy_subst_noParam σ p h)
  | .rawPtr m p, h =>
      congrArg (OpenMirTy.rawPtr m) (openMirTy_subst_noParam σ p h)
  | .tuple fs, h =>
      congrArg OpenMirTy.tuple (openMirTyList_subst_noParam σ fs h)
  | .adt id args, h =>
      congrArg (OpenMirTy.adt id) (openMirTyList_subst_noParam σ args h)
  | .assocProj s tr args idx, h => by
      have hs := bool_and_left h
      have hargs := bool_and_right h
      change OpenMirTy.assocProj (OpenMirTy.subst σ s) tr
          (OpenMirTy.substList σ args) idx = .assocProj s tr args idx
      rw [openMirTy_subst_noParam σ s hs, openMirTyList_subst_noParam σ args hargs]

theorem openMirTyList_subst_noParam (σ : List OpenMirTy) :
      ∀ fs : List OpenMirTy, openMirTyListNoParam fs = true →
        OpenMirTy.substList σ fs = fs
    | [], _ => rfl
    | x :: xs, h => by
        dsimp only [openMirTyListNoParam] at h
        change OpenMirTy.subst σ x :: OpenMirTy.substList σ xs = x :: xs
        rw [openMirTy_subst_noParam σ x (bool_and_left h),
          openMirTyList_subst_noParam σ xs (bool_and_right h)]
end

/-- Any `assocTypesWf` list guarantees `isClosed = true` for every resolved
associated-type RHS. -/
theorem assocTypesWf_lookup_isClosed :
    ∀ (xs : List AssocTypeBinding) (idx : AssocItemIdx) (rhs : OpenMirTy),
      assocTypesWf xs = true → lookupAssocType xs idx = some rhs →
      OpenMirTy.isClosed rhs = true
  | [], _, _, _, h => by cases h
  | b :: rest, idx, rhs, hWf, hLook => by
      simp only [assocTypesWf] at hWf
      have hRhs := bool_and_right (bool_and_left hWf)
      have hRest := bool_and_right hWf
      simp only [lookupAssocType] at hLook
      revert hLook
      cases hEq : Nat.beq b.assocIdx idx with
      | true =>
          intro hLook
          cases hLook
          exact hRhs
      | false =>
          intro hLook
          exact assocTypesWf_lookup_isClosed rest idx rhs hRest hLook

/-- Well-formed registry entries guarantee `assocTypesWf` and closed keys on
any matching `lookupImpl`. -/
theorem implRegistryEntriesWf_lookupImpl :
    ∀ (reg : TraitRegistry) (key : ImplKey) (binding : ImplBinding),
      ImplRegistryEntriesWf reg = true → lookupImpl reg key = some binding →
      OpenMirTy.isClosed key.selfTy = true ∧
      OpenMirTy.isClosedList key.args = true ∧
      assocTypesWf binding.assocTypes = true
  | [], _, _, _, h => by cases h
  | (k, b) :: rest, key, binding, hWf, hLook => by
      simp only [ImplRegistryEntriesWf] at hWf
      have hRest := bool_and_right hWf
      have h5 := bool_and_left hWf
      have hAssoc := bool_and_right (bool_and_left h5)
      have h4 := bool_and_left (bool_and_left h5)
      have h3 := bool_and_left h4
      have h2 := bool_and_left h3
      have hSelf := bool_and_left h2
      have hArgs := bool_and_right h2
      simp only [lookupImpl] at hLook
      revert hLook
      cases hEq : ImplKey.beq k key with
      | true =>
          intro hLook
          have hKey := implKey_beq_eq hEq
          cases hLook
          rw [← hKey]
          exact ⟨hSelf, hArgs, hAssoc⟩
      | false =>
          intro hLook
          exact implRegistryEntriesWf_lookupImpl rest key binding hRest hLook

/-- Well-formed registry entries guarantee `WhereClause.isClosedList` on any
matching `lookupImpl`. -/
theorem implRegistryEntriesWf_whereClosed :
    ∀ (reg : TraitRegistry) (key : ImplKey) (binding : ImplBinding),
      ImplRegistryEntriesWf reg = true → lookupImpl reg key = some binding →
      WhereClause.isClosedList binding.whereClauses = true
  | [], _, _, _, h => by cases h
  | (k, b) :: rest, key, binding, hWf, hLook => by
      simp only [ImplRegistryEntriesWf] at hWf
      have hRest := bool_and_right hWf
      have h5 := bool_and_left hWf
      have h4 := bool_and_left (bool_and_left h5)
      have hWcs := bool_and_right h4
      simp only [lookupImpl] at hLook
      revert hLook
      cases hEq : ImplKey.beq k key with
      | true =>
          intro hLook
          cases hLook
          exact hWcs
      | false =>
          intro hLook
          exact implRegistryEntriesWf_whereClosed rest key binding hRest hLook

/-- Any successful `resolveAssocType` in a `TraitRegistryWf` registry implies
closed keys `(s, args)` and closed RHS `rhs`. -/
theorem resolveAssocType_wf_info (reg : TraitRegistry)
    (hWf : TraitRegistryWf reg = true) (s : OpenMirTy) (tr : TraitDefId)
    (args : List OpenMirTy) (idx : AssocItemIdx) (rhs : OpenMirTy)
    (hRes : resolveAssocType reg s tr args idx = some rhs) :
    OpenMirTy.isClosed s = true ∧
    OpenMirTy.isClosedList args = true ∧
    OpenMirTy.isClosed rhs = true := by
  have hEntries := bool_and_right hWf
  unfold resolveAssocType at hRes
  revert hRes
  cases hImpl : lookupImpl reg ⟨s, tr, args⟩ with
  | none => intro hRes; cases hRes
  | some b =>
      intro hRes
      have hInfo := implRegistryEntriesWf_lookupImpl reg ⟨s, tr, args⟩ b
        hEntries hImpl
      exact ⟨hInfo.1, hInfo.2.1,
        assocTypesWf_lookup_isClosed b.assocTypes idx rhs hInfo.2.2 hRes⟩

mutual
/-- `normalizeOpenTyStep` preserves `openMirTyNoParam` when
`TraitRegistryWf reg = true`. -/
theorem normalizeOpenTyStep_noParam (reg : TraitRegistry)
    (hWf : TraitRegistryWf reg = true) :
    ∀ ty : OpenMirTy, openMirTyNoParam ty = true →
      openMirTyNoParam (normalizeOpenTyStep reg ty) = true
  | .bool, _ | .int _ _, _ | .unit, _ | .never, _ | .char, _ | .ordering, _
  | .enum _, _ | .unsupported, _ => rfl
  | .param _, h => by cases h
  | .slice e, h | .array e _, h | .ref _ e, h | .rawPtr _ e, h =>
      normalizeOpenTyStep_noParam reg hWf e h
  | .tuple fs, h | .adt _ fs, h =>
      normalizeOpenTyStepList_noParam reg hWf fs h
  | .assocProj s tr args idx, h => by
      dsimp only [openMirTyNoParam] at h
      dsimp only [normalizeOpenTyStep]
      cases hRes : resolveAssocType reg (normalizeOpenTyStep reg s) tr
          (normalizeOpenTyStepList reg args) idx with
      | some rhs =>
          have hInfo := resolveAssocType_wf_info reg hWf
            (normalizeOpenTyStep reg s) tr
            (normalizeOpenTyStepList reg args) idx rhs hRes
          exact openMirTy_isClosed_noParam rhs hInfo.2.2
      | none =>
          dsimp only [openMirTyNoParam]
          exact bool_and_eq_true
            (normalizeOpenTyStep_noParam reg hWf s (bool_and_left h))
            (normalizeOpenTyStepList_noParam reg hWf args (bool_and_right h))

theorem normalizeOpenTyStepList_noParam (reg : TraitRegistry)
      (hWf : TraitRegistryWf reg = true) :
      ∀ fs : List OpenMirTy, openMirTyListNoParam fs = true →
        openMirTyListNoParam (normalizeOpenTyStepList reg fs) = true
    | [], _ => rfl
    | x :: xs, h => by
        dsimp only [openMirTyListNoParam] at h
        dsimp only [normalizeOpenTyStepList, openMirTyListNoParam]
        exact bool_and_eq_true
          (normalizeOpenTyStep_noParam reg hWf x (bool_and_left h))
          (normalizeOpenTyStepList_noParam reg hWf xs (bool_and_right h))
end

mutual
/-- Single-step bottom-up normalization is idempotent on any `OpenMirTy` when
`TraitRegistryWf reg = true`. -/
theorem normalizeOpenTyStep_idempotent (reg : TraitRegistry)
    (hWf : TraitRegistryWf reg = true) :
    ∀ ty : OpenMirTy,
      normalizeOpenTyStep reg (normalizeOpenTyStep reg ty) =
        normalizeOpenTyStep reg ty
  | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _
  | .param _ | .unsupported => rfl
  | .slice e => congrArg OpenMirTy.slice (normalizeOpenTyStep_idempotent reg hWf e)
  | .array e n =>
      congrArg (fun x => OpenMirTy.array x n)
        (normalizeOpenTyStep_idempotent reg hWf e)
  | .ref m p =>
      congrArg (OpenMirTy.ref m) (normalizeOpenTyStep_idempotent reg hWf p)
  | .rawPtr m p =>
      congrArg (OpenMirTy.rawPtr m) (normalizeOpenTyStep_idempotent reg hWf p)
  | .tuple fs =>
      congrArg OpenMirTy.tuple (normalizeOpenTyStepList_idempotent reg hWf fs)
  | .adt id args =>
      congrArg (OpenMirTy.adt id)
        (normalizeOpenTyStepList_idempotent reg hWf args)
  | .assocProj s tr args idx => by
      dsimp only [normalizeOpenTyStep]
      cases hRes : resolveAssocType reg (normalizeOpenTyStep reg s) tr
          (normalizeOpenTyStepList reg args) idx with
      | some rhs =>
          have hInfo := resolveAssocType_wf_info reg hWf
            (normalizeOpenTyStep reg s) tr
            (normalizeOpenTyStepList reg args) idx rhs hRes
          exact normalizeOpenTyStep_isClosed reg rhs hInfo.2.2
      | none =>
          dsimp only [normalizeOpenTyStep]
          rw [normalizeOpenTyStep_idempotent reg hWf s,
            normalizeOpenTyStepList_idempotent reg hWf args, hRes]

theorem normalizeOpenTyStepList_idempotent (reg : TraitRegistry)
      (hWf : TraitRegistryWf reg = true) :
      ∀ fs : List OpenMirTy,
        normalizeOpenTyStepList reg (normalizeOpenTyStepList reg fs) =
          normalizeOpenTyStepList reg fs
    | [] => rfl
    | x :: xs => by
        change normalizeOpenTyStep reg (normalizeOpenTyStep reg x) ::
            normalizeOpenTyStepList reg (normalizeOpenTyStepList reg xs) =
          normalizeOpenTyStep reg x :: normalizeOpenTyStepList reg xs
        rw [normalizeOpenTyStep_idempotent reg hWf x,
          normalizeOpenTyStepList_idempotent reg hWf xs]
end

/-- Any non-zero normalization fuel agrees with one `normalizeOpenTyStep` pass
when `TraitRegistryWf reg = true`. -/
theorem normalizeOpenTy_succ_eq_step (reg : TraitRegistry)
    (hWf : TraitRegistryWf reg = true) :
    ∀ (k : Nat) (ty : OpenMirTy),
      normalizeOpenTy reg (k + 1) ty = normalizeOpenTyStep reg ty
  | 0, _ => rfl
  | k + 1, ty => by
      unfold normalizeOpenTy
      rw [normalizeOpenTy_succ_eq_step reg hWf k (normalizeOpenTyStep reg ty),
        normalizeOpenTyStep_idempotent reg hWf ty]

/-- `normalizeOpenTy reg normFuel ty` reduces cleanly to
`normalizeOpenTyStep reg ty`. -/
theorem normalizeOpenTy_normFuel_eq_step (reg : TraitRegistry)
    (hWf : TraitRegistryWf reg = true) (ty : OpenMirTy) :
    normalizeOpenTy reg normFuel ty = normalizeOpenTyStep reg ty := by
  have hF : normFuel = 15 + 1 := rfl
  rw [hF]
  exact normalizeOpenTy_succ_eq_step reg hWf 15 ty

mutual
/-- Whenever the normalized result `normalizeOpenTyStep reg ty` is closed, `ty`
contains zero `.param`s (`openMirTyNoParam`) and `normalizeOpenTyStep` on
`OpenMirTy.subst σ ty` produces that same closed type. -/
theorem normalizeOpenTyStep_closed_subst (reg : TraitRegistry)
    (hWf : TraitRegistryWf reg = true) (σ : List OpenMirTy) :
    ∀ ty : OpenMirTy,
      OpenMirTy.isClosed (normalizeOpenTyStep reg ty) = true →
      openMirTyNoParam ty = true ∧
      normalizeOpenTyStep reg (OpenMirTy.subst σ ty) =
        normalizeOpenTyStep reg ty
  | .bool, _ | .int _ _, _ | .unit, _ | .never, _ | .char, _ | .ordering, _
  | .enum _, _ => ⟨rfl, rfl⟩
  | .param _, h | .unsupported, h => by cases h
  | .slice e, h => by
      have ih := normalizeOpenTyStep_closed_subst reg hWf σ e h
      exact ⟨ih.1, congrArg OpenMirTy.slice ih.2⟩
  | .array e n, h => by
      have ih := normalizeOpenTyStep_closed_subst reg hWf σ e h
      exact ⟨ih.1, congrArg (fun x => OpenMirTy.array x n) ih.2⟩
  | .ref m p, h => by
      have ih := normalizeOpenTyStep_closed_subst reg hWf σ p h
      exact ⟨ih.1, congrArg (OpenMirTy.ref m) ih.2⟩
  | .rawPtr m p, h => by
      have ih := normalizeOpenTyStep_closed_subst reg hWf σ p h
      exact ⟨ih.1, congrArg (OpenMirTy.rawPtr m) ih.2⟩
  | .tuple fs, h => by
      have ih := normalizeOpenTyStepList_closed_subst reg hWf σ fs h
      exact ⟨ih.1, congrArg OpenMirTy.tuple ih.2⟩
  | .adt id args, h => by
      have ih := normalizeOpenTyStepList_closed_subst reg hWf σ args h
      exact ⟨ih.1, congrArg (OpenMirTy.adt id) ih.2⟩
  | .assocProj s tr args idx, h => by
      dsimp only [normalizeOpenTyStep] at h
      dsimp only [normalizeOpenTyStep]
      revert h
      cases hRes : resolveAssocType reg (normalizeOpenTyStep reg s) tr
          (normalizeOpenTyStepList reg args) idx with
      | none =>
          intro h
          cases h
      | some rhs =>
          intro h; have hInfo := resolveAssocType_wf_info reg hWf
            (normalizeOpenTyStep reg s) tr
            (normalizeOpenTyStepList reg args) idx rhs hRes
          have ihS := normalizeOpenTyStep_closed_subst reg hWf σ s hInfo.1
          have ihA := normalizeOpenTyStepList_closed_subst reg hWf σ args
            hInfo.2.1
          refine ⟨bool_and_eq_true ihS.1 ihA.1, ?_⟩
          dsimp only [OpenMirTy.subst, normalizeOpenTyStep]
          rw [ihS.2, ihA.2, hRes]

theorem normalizeOpenTyStepList_closed_subst (reg : TraitRegistry)
      (hWf : TraitRegistryWf reg = true) (σ : List OpenMirTy) :
      ∀ fs : List OpenMirTy,
        OpenMirTy.isClosedList (normalizeOpenTyStepList reg fs) = true →
        openMirTyListNoParam fs = true ∧
        normalizeOpenTyStepList reg (OpenMirTy.substList σ fs) =
          normalizeOpenTyStepList reg fs
    | [], _ => ⟨rfl, rfl⟩
    | x :: xs, h => by
        dsimp only [normalizeOpenTyStepList, OpenMirTy.isClosedList] at h
        have ihX := normalizeOpenTyStep_closed_subst reg hWf σ x
          (bool_and_left h)
        have ihXs := normalizeOpenTyStepList_closed_subst reg hWf σ xs
          (bool_and_right h)
        refine ⟨bool_and_eq_true ihX.1 ihXs.1, ?_⟩
        change normalizeOpenTyStep reg (OpenMirTy.subst σ x) ::
            normalizeOpenTyStepList reg (OpenMirTy.substList σ xs) =
          normalizeOpenTyStep reg x :: normalizeOpenTyStepList reg xs
        rw [ihX.2, ihXs.2]
end

mutual
/-- Normalization commutes cleanly with `OpenMirTy.subst σ`: normalizing before
substitution does not alter the final normalized substituted type. -/
theorem normalizeOpenTyStep_subst_idem (reg : TraitRegistry)
    (hWf : TraitRegistryWf reg = true) (σ : List OpenMirTy) :
    ∀ ty : OpenMirTy,
      normalizeOpenTyStep reg (OpenMirTy.subst σ (normalizeOpenTyStep reg ty)) =
        normalizeOpenTyStep reg (OpenMirTy.subst σ ty)
  | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _
  | .param _ | .unsupported => rfl
  | .slice e =>
      congrArg OpenMirTy.slice (normalizeOpenTyStep_subst_idem reg hWf σ e)
  | .array e n =>
      congrArg (fun x => OpenMirTy.array x n)
        (normalizeOpenTyStep_subst_idem reg hWf σ e)
  | .ref m p =>
      congrArg (OpenMirTy.ref m) (normalizeOpenTyStep_subst_idem reg hWf σ p)
  | .rawPtr m p =>
      congrArg (OpenMirTy.rawPtr m)
        (normalizeOpenTyStep_subst_idem reg hWf σ p)
  | .tuple fs =>
      congrArg OpenMirTy.tuple
        (normalizeOpenTyStepList_subst_idem reg hWf σ fs)
  | .adt id args =>
      congrArg (OpenMirTy.adt id)
        (normalizeOpenTyStepList_subst_idem reg hWf σ args)
  | .assocProj s tr args idx => by
      dsimp only [normalizeOpenTyStep]
      cases hRes : resolveAssocType reg (normalizeOpenTyStep reg s) tr
          (normalizeOpenTyStepList reg args) idx with
      | some rhs =>
          have hInfo := resolveAssocType_wf_info reg hWf
            (normalizeOpenTyStep reg s) tr
            (normalizeOpenTyStepList reg args) idx rhs hRes
          have hSubRhs := openMirTy_subst_isClosed σ rhs hInfo.2.2
          have hNormRhs := normalizeOpenTyStep_isClosed reg rhs hInfo.2.2
          have hS := normalizeOpenTyStep_closed_subst reg hWf σ s hInfo.1
          have hA :=
            (normalizeOpenTyStepList_closed_subst
              reg hWf σ args hInfo.2.1).2
          dsimp only [OpenMirTy.subst, normalizeOpenTyStep]
          rw [hSubRhs, hNormRhs, hS.2, hA, hRes]
      | none =>
          dsimp only [OpenMirTy.subst, normalizeOpenTyStep]
          rw [normalizeOpenTyStep_subst_idem reg hWf σ s,
            normalizeOpenTyStepList_subst_idem reg hWf σ args]

theorem normalizeOpenTyStepList_subst_idem (reg : TraitRegistry)
      (hWf : TraitRegistryWf reg = true) (σ : List OpenMirTy) :
      ∀ fs : List OpenMirTy,
        normalizeOpenTyStepList reg
            (OpenMirTy.substList σ (normalizeOpenTyStepList reg fs)) =
          normalizeOpenTyStepList reg (OpenMirTy.substList σ fs)
    | [] => rfl
    | x :: xs => by
        change normalizeOpenTyStep reg
              (OpenMirTy.subst σ (normalizeOpenTyStep reg x)) ::
            normalizeOpenTyStepList reg
              (OpenMirTy.substList σ (normalizeOpenTyStepList reg xs)) =
          normalizeOpenTyStep reg (OpenMirTy.subst σ x) ::
            normalizeOpenTyStepList reg (OpenMirTy.substList σ xs)
        rw [normalizeOpenTyStep_subst_idem reg hWf σ x,
          normalizeOpenTyStepList_subst_idem reg hWf σ xs]
end

/-- Congruence of `substAndNormalize` with pre-normalization. -/
theorem substAndNormalize_normalize_eq (reg : TraitRegistry)
    (hWf : TraitRegistryWf reg = true) (σ : List OpenMirTy) (ty : OpenMirTy) :
    OpenMirTy.substAndNormalize reg normFuel σ
        (normalizeOpenTy reg normFuel ty) =
      OpenMirTy.substAndNormalize reg normFuel σ ty := by
  unfold OpenMirTy.substAndNormalize
  rw [normalizeOpenTy_normFuel_eq_step reg hWf ty,
    normalizeOpenTy_normFuel_eq_step reg hWf (OpenMirTy.subst σ ty),
    normalizeOpenTy_normFuel_eq_step reg hWf
      (OpenMirTy.subst σ (normalizeOpenTyStep reg ty)),
    normalizeOpenTyStep_subst_idem reg hWf σ ty]

/-- Helper avoiding exponential `cases` on `.tuple fs` in `evalNormOpenTySpec`
congruence. -/
theorem evalNormOpenTySpec_tuple_congr (env₁ env₂ : TypeSpecEnv) :
    ∀ fs : List OpenMirTy,
      evalNormOpenTySpec env₁ (.tuple fs) =
        evalNormOpenTySpec env₂ (.tuple fs)
  | [] => rfl
  | [a] => by cases a <;> rfl
  | a :: b :: [] => by
      cases a with
      | int w s =>
          cases b with
          | bool => rfl
          | int _ _ | unit | never | char | ordering | enum _
          | tuple _ | slice _ | array _ _ | adt _ _ | ref _ _ | rawPtr _ _
          | param _ | assocProj _ _ _ _ | unsupported => rfl
      | bool | unit | never | char | ordering | enum _
      | tuple _ | slice _ | array _ _ | adt _ _ | ref _ _ | rawPtr _ _
      | param _ | assocProj _ _ _ _ | unsupported => rfl
  | a :: b :: _ :: _ => by
      cases a with
      | int w s => cases b <;> rfl
      | bool | unit | never | char | ordering | enum _
      | tuple _ | slice _ | array _ _ | adt _ _ | ref _ _ | rawPtr _ _
      | param _ | assocProj _ _ _ _ | unsupported => rfl

mutual
/-- Closedness under `evalNormOpenTySpec`: `paramSpecs` and `assocSpecs` are
not inspected when evaluating a `TypeLayoutSpec` for a closed `OpenMirTy`. -/
theorem evalNormOpenTySpec_isClosed_env_congr (env₁ env₂ : TypeSpecEnv)
    (hAdt : env₁.adtSpecs = env₂.adtSpecs) :
    ∀ ty : OpenMirTy, OpenMirTy.isClosed ty = true →
      evalNormOpenTySpec env₁ ty = evalNormOpenTySpec env₂ ty
  | .bool, _ | .int _ _, _ | .unit, _ | .never, _ | .char, _ | .ordering, _
  | .enum _, _ => rfl
  | .param _, h | .assocProj _ _ _ _, h | .unsupported, h => by cases h
  | .tuple fs, _ => evalNormOpenTySpec_tuple_congr env₁ env₂ fs
  | .slice e, h => by
      unfold evalNormOpenTySpec
      rw [evalNormOpenTySpec_isClosed_env_congr env₁ env₂ hAdt e h]
  | .array e n, h => by
      unfold evalNormOpenTySpec
      rw [evalNormOpenTySpec_isClosed_env_congr env₁ env₂ hAdt e h]
  | .ref m p, h => by
      unfold evalNormOpenTySpec
      rw [evalNormOpenTySpec_isClosed_env_congr env₁ env₂ hAdt p h]
  | .rawPtr m p, h => by
      unfold evalNormOpenTySpec
      rw [evalNormOpenTySpec_isClosed_env_congr env₁ env₂ hAdt p h]
  | .adt id args, h => by
      unfold evalNormOpenTySpec
      rw [hAdt, evalNormOpenTySpecList_isClosed_env_congr env₁ env₂ hAdt args h]

theorem evalNormOpenTySpecList_isClosed_env_congr (env₁ env₂ : TypeSpecEnv)
      (hAdt : env₁.adtSpecs = env₂.adtSpecs) :
      ∀ fs : List OpenMirTy, OpenMirTy.isClosedList fs = true →
        evalNormOpenTySpecList env₁ fs = evalNormOpenTySpecList env₂ fs
    | [], _ => rfl
    | x :: xs, h => by
        dsimp only [OpenMirTy.isClosedList] at h
        unfold evalNormOpenTySpecList
        rw [evalNormOpenTySpec_isClosed_env_congr env₁ env₂ hAdt x
              (bool_and_left h),
          evalNormOpenTySpecList_isClosed_env_congr env₁ env₂ hAdt xs
            (bool_and_right h)]
end

mutual
/-- `evalNormOpenTySpec` commutes with `env₁.adtSpecs = env₂.adtSpecs` and
`env₁.assocSpecs = env₂.assocSpecs` on all `openMirTyNoParam` types. -/
theorem evalNormOpenTySpec_noParam_congr (env₁ env₂ : TypeSpecEnv)
    (hAdt : env₁.adtSpecs = env₂.adtSpecs)
    (hAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
      openMirTyListNoParam as = true →
      env₁.assocSpecs s tr as idx = env₂.assocSpecs s tr as idx) :
    ∀ ty : OpenMirTy, openMirTyNoParam ty = true →
      evalNormOpenTySpec env₁ ty = evalNormOpenTySpec env₂ ty
  | .bool, _ | .int _ _, _ | .unit, _ | .never, _ | .char, _ | .ordering, _
  | .enum _, _ | .unsupported, _ => rfl
  | .param _, h => by cases h
  | .tuple fs, _ => evalNormOpenTySpec_tuple_congr env₁ env₂ fs
  | .slice e, h => by
      unfold evalNormOpenTySpec
      rw [evalNormOpenTySpec_noParam_congr env₁ env₂ hAdt hAssoc e h]
  | .array e n, h => by
      unfold evalNormOpenTySpec
      rw [evalNormOpenTySpec_noParam_congr env₁ env₂ hAdt hAssoc e h]
  | .ref m p, h => by
      unfold evalNormOpenTySpec
      rw [evalNormOpenTySpec_noParam_congr env₁ env₂ hAdt hAssoc p h]
  | .rawPtr m p, h => by
      unfold evalNormOpenTySpec
      rw [evalNormOpenTySpec_noParam_congr env₁ env₂ hAdt hAssoc p h]
  | .adt id args, h => by
      unfold evalNormOpenTySpec
      rw [hAdt, evalNormOpenTySpecList_noParam_congr env₁ env₂ hAdt hAssoc args h]
  | .assocProj s tr args idx, h =>
      hAssoc s tr args idx (bool_and_left h) (bool_and_right h)

theorem evalNormOpenTySpecList_noParam_congr (env₁ env₂ : TypeSpecEnv)
      (hAdt : env₁.adtSpecs = env₂.adtSpecs)
      (hAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
        openMirTyListNoParam as = true →
        env₁.assocSpecs s tr as idx = env₂.assocSpecs s tr as idx) :
      ∀ fs : List OpenMirTy, openMirTyListNoParam fs = true →
        evalNormOpenTySpecList env₁ fs = evalNormOpenTySpecList env₂ fs
    | [], _ => rfl
    | x :: xs, h => by
        dsimp only [openMirTyListNoParam] at h
        unfold evalNormOpenTySpecList
        rw [evalNormOpenTySpec_noParam_congr env₁ env₂ hAdt hAssoc x
              (bool_and_left h),
          evalNormOpenTySpecList_noParam_congr env₁ env₂ hAdt hAssoc xs
            (bool_and_right h)]
end

/-- `evalOpenTySpec` commutes cleanly on `openMirTyNoParam` types when
`adtSpecs` and `assocSpecs` (on `noParam` queries) match. -/
theorem evalOpenTySpec_noParam_congr (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env₁ env₂ : OpenExecEnv)
    (hAdt : env₁.typeSpecs.adtSpecs = env₂.typeSpecs.adtSpecs)
    (hAssoc : ∀ s tr as idx, openMirTyNoParam s = true →
      openMirTyListNoParam as = true →
      env₁.typeSpecs.assocSpecs s tr as idx =
        env₂.typeSpecs.assocSpecs s tr as idx)
    (ty : OpenMirTy) (hNoP : openMirTyNoParam ty = true) :
    evalOpenTySpec prog.traitRegistry normFuel env₁.typeSpecs ty =
      evalOpenTySpec prog.traitRegistry normFuel env₂.typeSpecs ty := by
  unfold evalOpenTySpec
  rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf ty]
  exact evalNormOpenTySpec_noParam_congr env₁.typeSpecs env₂.typeSpecs hAdt hAssoc
    (normalizeOpenTyStep prog.traitRegistry ty)
    (normalizeOpenTyStep_noParam prog.traitRegistry hRegWf ty hNoP)

/-- Extract well-formed `TypeLayoutSpec` list from `AllSubstTypesWellFormed`. -/
theorem substSpecs_of_allSubstTypesWellFormed (prog : OpenProgram)
    (env : OpenExecEnv) :
    ∀ σ : List OpenMirTy,
      AllSubstTypesWellFormed prog env σ →
        ∃ paramSpecs : List TypeLayoutSpec,
          paramSpecs.length = σ.length ∧
          AllParamSpecsWf paramSpecs ∧
          evalSubstSpecs prog env σ = some paramSpecs ∧
          (∀ (i : Nat) (ty : OpenMirTy),
            openListGet? σ i = some ty →
            ∃ sp : TypeLayoutSpec,
              openListGet? paramSpecs i = some sp ∧
              evalOpenTySpec prog.traitRegistry normFuel
                { env.typeSpecs with paramSpecs := [], paramInvs := [] } ty =
                some sp ∧
              WellFormedTypeLayoutSpec sp ∧
              OpenMirTy.isClosed ty = true)
  | [], _ => ⟨[], rfl, True.intro, rfl, fun _ _ h => by cases h⟩
  | ty :: rest, hAll => by
      have hTail : AllSubstTypesWellFormed prog env rest :=
        fun t hMem => hAll t (List.Mem.tail ty hMem)
      have hTy := hAll ty (List.Mem.head rest)
      let ⟨hClosed, _, sp, hEvalSp, hWfSp⟩ := hTy
      let ⟨restSpecs, hLenRest, hWfRest, hEvalRest, hGetRest⟩ :=
        substSpecs_of_allSubstTypesWellFormed prog env rest hTail
      have hNorm : normalizeOpenTy prog.traitRegistry normFuel ty = ty :=
        normalizeOpenTy_isClosed prog.traitRegistry normFuel ty hClosed
      have hEvalNorm : evalNormOpenTySpec env.typeSpecs ty = some sp := by
        unfold evalOpenTySpec at hEvalSp
        rw [hNorm] at hEvalSp
        exact hEvalSp
      have hEvalNormClosed :
          evalNormOpenTySpec
              { env.typeSpecs with paramSpecs := [], paramInvs := [] } ty =
            some sp := by
        rw [← evalNormOpenTySpec_isClosed_env_congr env.typeSpecs
          { env.typeSpecs with paramSpecs := [], paramInvs := [] } rfl ty
          hClosed]
        exact hEvalNorm
      have hEvalClosed :
          evalOpenTySpec prog.traitRegistry normFuel
              { env.typeSpecs with paramSpecs := [], paramInvs := [] } ty =
            some sp := by
        unfold evalOpenTySpec
        rw [hNorm]
        exact hEvalNormClosed
      have hListEval : evalSubstSpecs prog env (ty :: rest) =
          some (sp :: restSpecs) := by
        unfold evalSubstSpecs
        dsimp only [List.map, evalNormOpenTySpecList]
        rw [hNorm, hEvalNorm]
        change (match some sp, evalSubstSpecs prog env rest with
          | some sx, some sxs => some (sx :: sxs)
          | _, _ => none) = some (sp :: restSpecs)
        rw [hEvalRest]
      refine ⟨sp :: restSpecs, congrArg Nat.succ hLenRest, ⟨hWfSp, hWfRest⟩,
        hListEval, ?_⟩
      intro i t hGet
      cases i with
      | zero =>
          cases hGet
          exact ⟨sp, rfl, hEvalClosed, hWfSp, hClosed⟩
      | succ j => exact hGetRest j t hGet

/-- Construct trivial inhabited parameter safety invariants
(`fun _ => True`) satisfying `AllParamInvsWf` from `AllParamSpecsWf`. -/
theorem replicate_true_paramInvsWf :
    ∀ paramSpecs : List TypeLayoutSpec,
      AllParamSpecsWf paramSpecs →
      AllParamInvsWf paramSpecs (List.replicate paramSpecs.length (fun _ => True))
  | [], _ => True.intro
  | sp :: rest, hWf => by
      refine ⟨fun hInhab hSized => ?_, replicate_true_paramInvsWf rest hWf.2⟩
      let ⟨bs, hLang⟩ := (hWf.1.2.2.2.2 hInhab).1 hSized
      exact ⟨bs, hLang, True.intro⟩

mutual
/-- Core structural-recursion congruence on `evalNormOpenTySpec` with ZERO
`normFuel` dependence. -/
theorem evalNormOpenTySpec_subst_param_eq (reg : TraitRegistry)
    (hRegWf : TraitRegistryWf reg = true)
    (env' baseClosed : TypeSpecEnv) (σ : List OpenMirTy)
    (hAdt : env'.adtSpecs = baseClosed.adtSpecs)
    (hBaseParam : ∀ i : Nat, openListGet? baseClosed.paramSpecs i = none)
    (hParam : ∀ i : Nat,
      openListGet? env'.paramSpecs i =
        (openListGet? σ i).bind (fun rep =>
          evalNormOpenTySpec baseClosed (normalizeOpenTyStep reg rep)))
    (hClosed : ∀ (i : Nat) (rep : OpenMirTy),
      openListGet? σ i = some rep → OpenMirTy.isClosed rep = true)
    (hAssoc : ∀ (s : OpenMirTy) (tr : TraitDefId) (args : List OpenMirTy)
        (idx : AssocItemIdx),
      resolveAssocType reg (normalizeOpenTyStep reg s) tr
          (normalizeOpenTyStepList reg args) idx = none →
      env'.assocSpecs (normalizeOpenTyStep reg s) tr
          (normalizeOpenTyStepList reg args) idx =
        evalNormOpenTySpec baseClosed
          (normalizeOpenTyStep reg
            (.assocProj (OpenMirTy.subst σ s) tr
              (OpenMirTy.substList σ args) idx))) :
    ∀ (ty : OpenMirTy), openTyNoOpenTuple ty = true →
      evalNormOpenTySpec env' (normalizeOpenTyStep reg ty) =
        evalNormOpenTySpec baseClosed
          (normalizeOpenTyStep reg (OpenMirTy.subst σ ty))
  | .bool, _ | .int _ _, _ | .unit, _ | .never, _ | .char, _
  | .ordering, _ | .enum _, _ | .unsupported, _ => rfl
  | .tuple fs, hNoTup => by
      cases fs with
      | nil => rfl
      | cons a rest =>
          cases rest with
          | nil => cases a <;> cases hNoTup
          | cons b tl =>
              cases tl with
              | cons _ _ =>
                  cases a <;>
                    first
                    | (cases b <;> cases hNoTup)
                    | cases hNoTup
              | nil =>
                  cases a with
                  | int w s =>
                      cases b with
                      | bool => rfl
                      | _ => cases hNoTup
                  | _ => cases hNoTup
  | .param id, _ => by
      dsimp only [normalizeOpenTyStep, OpenMirTy.subst, evalNormOpenTySpec]
      rw [hParam id]
      cases hGet : openListGet? σ id with
      | none =>
          change none = evalNormOpenTySpec baseClosed (.param id)
          dsimp only [evalNormOpenTySpec]
          exact Eq.symm (hBaseParam id)
      | some rep =>
          change evalNormOpenTySpec baseClosed (normalizeOpenTyStep reg rep) =
            evalNormOpenTySpec baseClosed (normalizeOpenTyStep reg rep)
          rfl
  | .slice e, hNoTup => by
      dsimp only [normalizeOpenTyStep, OpenMirTy.subst, evalNormOpenTySpec]
      rw [evalNormOpenTySpec_subst_param_eq reg hRegWf env' baseClosed σ hAdt
        hBaseParam hParam hClosed hAssoc e hNoTup]
  | .array e n, hNoTup => by
      dsimp only [normalizeOpenTyStep, OpenMirTy.subst, evalNormOpenTySpec]
      rw [evalNormOpenTySpec_subst_param_eq reg hRegWf env' baseClosed σ hAdt
        hBaseParam hParam hClosed hAssoc e hNoTup]
  | .ref m p, hNoTup => by
      dsimp only [normalizeOpenTyStep, OpenMirTy.subst, evalNormOpenTySpec]
      rw [evalNormOpenTySpec_subst_param_eq reg hRegWf env' baseClosed σ hAdt
        hBaseParam hParam hClosed hAssoc p hNoTup]
  | .rawPtr m p, hNoTup => by
      dsimp only [normalizeOpenTyStep, OpenMirTy.subst, evalNormOpenTySpec]
      rw [evalNormOpenTySpec_subst_param_eq reg hRegWf env' baseClosed σ hAdt
        hBaseParam hParam hClosed hAssoc p hNoTup]
  | .adt id args, hNoTup => by
      dsimp only [normalizeOpenTyStep, OpenMirTy.subst, evalNormOpenTySpec]
      rw [hAdt, evalNormOpenTySpec_subst_param_eq_list reg hRegWf env' baseClosed
        σ hAdt hBaseParam hParam hClosed hAssoc args hNoTup]
  | .assocProj s tr args idx, _ => by
      dsimp only [normalizeOpenTyStep]
      cases hRes : resolveAssocType reg (normalizeOpenTyStep reg s) tr
          (normalizeOpenTyStepList reg args) idx with
      | some rhs =>
          have hInfo := resolveAssocType_wf_info reg hRegWf
            (normalizeOpenTyStep reg s) tr (normalizeOpenTyStepList reg args)
            idx rhs hRes
          have hS := normalizeOpenTyStep_closed_subst reg hRegWf σ s hInfo.1
          have hA :=
            (normalizeOpenTyStepList_closed_subst
              reg hRegWf σ args hInfo.2.1).2
          dsimp only [OpenMirTy.subst, normalizeOpenTyStep]
          rw [hS.2, hA, hRes]
          exact evalNormOpenTySpec_isClosed_env_congr env' baseClosed hAdt rhs
            hInfo.2.2
      | none =>
          dsimp only [evalNormOpenTySpec]
          exact hAssoc s tr args idx hRes

theorem evalNormOpenTySpec_subst_param_eq_list (reg : TraitRegistry)
      (hRegWf : TraitRegistryWf reg = true)
      (env' baseClosed : TypeSpecEnv) (σ : List OpenMirTy)
      (hAdt : env'.adtSpecs = baseClosed.adtSpecs)
      (hBaseParam : ∀ i : Nat, openListGet? baseClosed.paramSpecs i = none)
      (hParam : ∀ i : Nat,
        openListGet? env'.paramSpecs i =
          (openListGet? σ i).bind (fun rep =>
            evalNormOpenTySpec baseClosed (normalizeOpenTyStep reg rep)))
      (hClosed : ∀ (i : Nat) (rep : OpenMirTy),
        openListGet? σ i = some rep → OpenMirTy.isClosed rep = true)
      (hAssoc : ∀ (s : OpenMirTy) (tr : TraitDefId) (args : List OpenMirTy)
          (idx : AssocItemIdx),
        resolveAssocType reg (normalizeOpenTyStep reg s) tr
            (normalizeOpenTyStepList reg args) idx = none →
        env'.assocSpecs (normalizeOpenTyStep reg s) tr
            (normalizeOpenTyStepList reg args) idx =
          evalNormOpenTySpec baseClosed
            (normalizeOpenTyStep reg
              (.assocProj (OpenMirTy.subst σ s) tr
                (OpenMirTy.substList σ args) idx))) :
      ∀ (xs : List OpenMirTy), openTyListNoOpenTuple xs = true →
        evalNormOpenTySpecList env' (normalizeOpenTyStepList reg xs) =
          evalNormOpenTySpecList baseClosed
            (normalizeOpenTyStepList reg (OpenMirTy.substList σ xs))
    | [], _ => rfl
    | x :: xs, hTup => by
        dsimp only [openTyListNoOpenTuple] at hTup
        dsimp only [normalizeOpenTyStepList, OpenMirTy.substList,
          evalNormOpenTySpecList]
        rw [evalNormOpenTySpec_subst_param_eq reg hRegWf env' baseClosed σ hAdt
            hBaseParam hParam hClosed hAssoc x (bool_and_left hTup),
          evalNormOpenTySpec_subst_param_eq_list reg hRegWf env' baseClosed σ
            hAdt hBaseParam hParam hClosed hAssoc xs (bool_and_right hTup)]
end

/-- Core congruence: for every `ty` with `openTyNoOpenTuple ty = true`,
evaluating `ty` under `env'` equals evaluating `substAndNormalize σ ty` under
`baseClosed` (`{ env.typeSpecs with paramSpecs := [], paramInvs := [] }`). -/
theorem evalOpenTySpec_subst_param_eq (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env : OpenExecEnv) (σ : List OpenMirTy) (paramSpecs : List TypeLayoutSpec)
    (paramInvs : List (List AllocByte → Prop))
    (hLenEq : paramSpecs.length = σ.length)
    (hMap : ∀ (i : Nat) (ty : OpenMirTy), openListGet? σ i = some ty →
      ∃ sp : TypeLayoutSpec, openListGet? paramSpecs i = some sp ∧
        evalOpenTySpec prog.traitRegistry normFuel
          { env.typeSpecs with paramSpecs := [], paramInvs := [] } ty =
          some sp ∧
        OpenMirTy.isClosed ty = true) :
    let baseClosed : TypeSpecEnv :=
      { env.typeSpecs with paramSpecs := [], paramInvs := [] }
    let assocSpecFn := instAssocSpecs prog.traitRegistry env.typeSpecs σ
    let env' : OpenExecEnv :=
      { env with typeSpecs := (substTypeSpecEnv env.typeSpecs paramSpecs
          paramInvs assocSpecFn) }
    ∀ ty : OpenMirTy, openTyNoOpenTuple ty = true →
      evalOpenTySpec prog.traitRegistry normFuel env'.typeSpecs ty =
        evalOpenTySpec prog.traitRegistry normFuel baseClosed
          (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ ty) := by
  intro baseClosed assocSpecFn env' ty hNoTup
  have hParam : ∀ i : Nat,
      openListGet? env'.typeSpecs.paramSpecs i =
        (openListGet? σ i).bind (fun rep =>
          evalNormOpenTySpec baseClosed
            (normalizeOpenTyStep prog.traitRegistry rep)) := by
    intro i
    dsimp only [env', substTypeSpecEnv]
    cases hGet : openListGet? σ i with
    | some rep =>
        cases hMap i rep hGet with
        | intro sp hRest =>
            have hSp := hRest.1
            have hEvalRep := hRest.2.1
            unfold evalOpenTySpec at hEvalRep
            rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf rep]
              at hEvalRep
            rw [hSp]
            exact hEvalRep.symm
    | none =>
        have hAux : ∀ (ps : List TypeLayoutSpec) (ts : List OpenMirTy)
            (k : Nat), ps.length = ts.length → openListGet? ts k = none →
            openListGet? ps k = none := by
          intro ps
          induction ps with
          | nil => intro ts k _ _; cases k <;> rfl
          | cons p ps' ih =>
              intro ts k hL hN
              cases ts with
              | nil => cases hL
              | cons t ts' =>
                  cases k with
                  | zero => cases hN
                  | succ j => exact ih ts' j (Nat.succ.inj hL) hN
        exact hAux paramSpecs σ i hLenEq hGet
  have hClosed : ∀ (i : Nat) (rep : OpenMirTy),
      openListGet? σ i = some rep → OpenMirTy.isClosed rep = true := by
    intro i rep hGet
    cases hMap i rep hGet with
    | intro _ hRest => exact hRest.2.2
  have hAssoc : ∀ (s : OpenMirTy) (tr : TraitDefId) (args : List OpenMirTy)
      (idx : AssocItemIdx),
      resolveAssocType prog.traitRegistry
          (normalizeOpenTyStep prog.traitRegistry s) tr
          (normalizeOpenTyStepList prog.traitRegistry args) idx = none →
      env'.typeSpecs.assocSpecs (normalizeOpenTyStep prog.traitRegistry s) tr
          (normalizeOpenTyStepList prog.traitRegistry args) idx =
        evalNormOpenTySpec baseClosed
          (normalizeOpenTyStep prog.traitRegistry
            (.assocProj (OpenMirTy.subst σ s) tr
              (OpenMirTy.substList σ args) idx)) := by
    intro s tr args idx hRes
    dsimp only [env', substTypeSpecEnv, assocSpecFn, instAssocSpecs]
    cases hNoP :
        openMirTyNoParam (normalizeOpenTyStep prog.traitRegistry s) &&
          openMirTyListNoParam
            (normalizeOpenTyStepList prog.traitRegistry args) with
    | true =>
        have hSNoP := openMirTy_subst_noParam σ _ (bool_and_left hNoP)
        have hANoP := openMirTyList_subst_noParam σ _
          (bool_and_right hNoP)
        have hAList :
            normalizeOpenTyStepList prog.traitRegistry
                (OpenMirTy.substList σ args) =
              normalizeOpenTyStepList prog.traitRegistry args := by
          rw [← normalizeOpenTyStepList_subst_idem
            prog.traitRegistry hRegWf σ args, hANoP,
            normalizeOpenTyStepList_idempotent
              prog.traitRegistry hRegWf args]
        dsimp only [normalizeOpenTyStep]
        rw [← normalizeOpenTyStep_subst_idem prog.traitRegistry hRegWf σ s,
          hSNoP, normalizeOpenTyStep_idempotent prog.traitRegistry hRegWf s,
          hAList, hRes]
        rfl
    | false =>
        have hSIdem :
            normalizeOpenTyStep prog.traitRegistry
                (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ
                  (normalizeOpenTyStep prog.traitRegistry s)) =
              normalizeOpenTyStep prog.traitRegistry (OpenMirTy.subst σ s) := by
          dsimp only [OpenMirTy.substAndNormalize]
          rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf _,
            normalizeOpenTyStep_idempotent prog.traitRegistry hRegWf _,
            normalizeOpenTyStep_subst_idem prog.traitRegistry hRegWf σ s]
        have hAMapGen : ∀ ts : List OpenMirTy,
            normalizeOpenTyStepList prog.traitRegistry
                (List.map
                  (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ)
                  (normalizeOpenTyStepList prog.traitRegistry ts)) =
              normalizeOpenTyStepList prog.traitRegistry
                (OpenMirTy.substList σ ts) := by
          intro ts
          induction ts with
          | nil => rfl
          | cons a as ihAs =>
              change normalizeOpenTyStep prog.traitRegistry
                    (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ
                      (normalizeOpenTyStep prog.traitRegistry a)) ::
                  normalizeOpenTyStepList prog.traitRegistry
                    (List.map
                      (OpenMirTy.substAndNormalize prog.traitRegistry normFuel
                        σ)
                      (normalizeOpenTyStepList prog.traitRegistry as)) =
                normalizeOpenTyStep prog.traitRegistry (OpenMirTy.subst σ a) ::
                  normalizeOpenTyStepList prog.traitRegistry
                    (OpenMirTy.substList σ as)
              have hA1 : normalizeOpenTyStep prog.traitRegistry
                  (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ
                    (normalizeOpenTyStep prog.traitRegistry a)) =
                  normalizeOpenTyStep prog.traitRegistry
                    (OpenMirTy.subst σ a) := by
                dsimp only [OpenMirTy.substAndNormalize]
                rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf _,
                  normalizeOpenTyStep_idempotent prog.traitRegistry hRegWf _,
                  normalizeOpenTyStep_subst_idem prog.traitRegistry hRegWf σ a]
              rw [hA1, ihAs]
        have hAMap := hAMapGen args
        unfold evalOpenTySpec
        rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf _]
        apply congrArg (evalNormOpenTySpec baseClosed)
        dsimp only [normalizeOpenTyStep]
        rw [hSIdem, hAMap]
  unfold evalOpenTySpec OpenMirTy.substAndNormalize
  rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf ty,
    normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf
      (OpenMirTy.subst σ ty),
    normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf
      (normalizeOpenTyStep prog.traitRegistry (OpenMirTy.subst σ ty)),
    normalizeOpenTyStep_idempotent prog.traitRegistry hRegWf
      (OpenMirTy.subst σ ty)]
  exact evalNormOpenTySpec_subst_param_eq prog.traitRegistry hRegWf
    env'.typeSpecs baseClosed σ rfl (fun _ => rfl) hParam hClosed hAssoc ty
    hNoTup

/-- Direct `.assocProj` substitution congruence for already-normalized
`(selfN, argsN)`, without requiring `openTyNoOpenTuple`. -/
theorem evalOpenTySpec_subst_assocProj (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env : OpenExecEnv) (σ : List OpenMirTy) (paramSpecs : List TypeLayoutSpec)
    (paramInvs : List (List AllocByte → Prop))
    (selfN : OpenMirTy) (tr : TraitDefId) (argsN : List OpenMirTy)
    (idx : AssocItemIdx) :
    let baseClosed : TypeSpecEnv :=
      { env.typeSpecs with paramSpecs := [], paramInvs := [] }
    let assocSpecFn := instAssocSpecs prog.traitRegistry env.typeSpecs σ
    let env' : OpenExecEnv :=
      { env with typeSpecs := (substTypeSpecEnv env.typeSpecs paramSpecs
          paramInvs assocSpecFn) }
    evalOpenTySpec prog.traitRegistry normFuel env'.typeSpecs
        (.assocProj selfN tr argsN idx) =
      evalOpenTySpec prog.traitRegistry normFuel baseClosed
        (.assocProj (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ
            selfN) tr
          (argsN.map (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ))
          idx) := by
  intro baseClosed assocSpecFn env'
  unfold evalOpenTySpec
  rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf
      (.assocProj selfN tr argsN idx),
    normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf _]
  dsimp only [normalizeOpenTyStep]
  have hArgsNorm :
      normalizeOpenTyStepList prog.traitRegistry
          (List.map (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ)
            argsN) =
        List.map (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ)
          argsN := by
    induction argsN with
    | nil => rfl
    | cons a as ih =>
        dsimp only [List.map, normalizeOpenTyStepList,
          OpenMirTy.substAndNormalize]
        rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf _,
          normalizeOpenTyStep_idempotent prog.traitRegistry hRegWf _, ih]
  have hSelfNorm :
      normalizeOpenTyStep prog.traitRegistry
          (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ selfN) =
        OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ selfN := by
    dsimp only [OpenMirTy.substAndNormalize]
    rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf _,
      normalizeOpenTyStep_idempotent prog.traitRegistry hRegWf _]
  cases hRes : resolveAssocType prog.traitRegistry
      (normalizeOpenTyStep prog.traitRegistry selfN) tr
      (normalizeOpenTyStepList prog.traitRegistry argsN) idx with
  | some rhs =>
      have hInfo := resolveAssocType_wf_info prog.traitRegistry hRegWf
        (normalizeOpenTyStep prog.traitRegistry selfN) tr
        (normalizeOpenTyStepList prog.traitRegistry argsN) idx rhs hRes
      have hS1 := openMirTy_subst_isClosed σ _ hInfo.1
      have hA1 := openMirTy_substList_isClosed σ _
        hInfo.2.1
      have hSIdem :
          OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ selfN =
            normalizeOpenTyStep prog.traitRegistry
              (OpenMirTy.subst σ
                (normalizeOpenTyStep prog.traitRegistry selfN)) := by
        dsimp only [OpenMirTy.substAndNormalize]
        rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf _,
          normalizeOpenTyStep_subst_idem prog.traitRegistry hRegWf σ selfN]
      have hAMapGen : ∀ ts : List OpenMirTy,
          List.map (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ)
              ts =
            normalizeOpenTyStepList prog.traitRegistry
              (OpenMirTy.substList σ
                (normalizeOpenTyStepList prog.traitRegistry ts)) := by
        intro ts
        induction ts with
        | nil => rfl
        | cons a as ih =>
            change OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ
                  a ::
                List.map
                  (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ)
                  as =
              normalizeOpenTyStep prog.traitRegistry
                  (OpenMirTy.subst σ
                    (normalizeOpenTyStep prog.traitRegistry a)) ::
                normalizeOpenTyStepList prog.traitRegistry
                  (OpenMirTy.substList σ
                    (normalizeOpenTyStepList prog.traitRegistry as))
            have hOne :
                OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ a =
                  normalizeOpenTyStep prog.traitRegistry
                    (OpenMirTy.subst σ
                      (normalizeOpenTyStep prog.traitRegistry a)) := by
              dsimp only [OpenMirTy.substAndNormalize]
              rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf _,
                normalizeOpenTyStep_subst_idem prog.traitRegistry hRegWf σ a]
            rw [hOne, ih]
      have hAMap := hAMapGen argsN
      rw [hSelfNorm, hArgsNorm, hSIdem, hAMap, hS1, hA1,
        normalizeOpenTyStep_idempotent prog.traitRegistry hRegWf selfN,
        normalizeOpenTyStepList_idempotent
          prog.traitRegistry hRegWf argsN,
        hRes]
      exact evalNormOpenTySpec_isClosed_env_congr env'.typeSpecs baseClosed rfl
        rhs hInfo.2.2
  | none =>
      dsimp only [evalNormOpenTySpec, env', assocSpecFn, substTypeSpecEnv,
        instAssocSpecs]
      cases hNoP :
          openMirTyNoParam (normalizeOpenTyStep prog.traitRegistry selfN) &&
            openMirTyListNoParam
              (normalizeOpenTyStepList prog.traitRegistry argsN) with
      | true =>
          have hSNoP := openMirTy_subst_noParam σ _ (bool_and_left hNoP)
          have hANoP0 := bool_and_right hNoP
          have hSIdem :
              OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ selfN =
                normalizeOpenTyStep prog.traitRegistry selfN := by
            dsimp only [OpenMirTy.substAndNormalize]
            rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf _,
              ← normalizeOpenTyStep_subst_idem prog.traitRegistry hRegWf σ selfN,
              hSNoP, normalizeOpenTyStep_idempotent prog.traitRegistry hRegWf]
          have hAMapGen : ∀ ts : List OpenMirTy,
              openMirTyListNoParam
                  (normalizeOpenTyStepList prog.traitRegistry ts) = true →
              List.map
                  (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ)
                  ts =
                normalizeOpenTyStepList prog.traitRegistry ts := by
            intro ts hTs
            induction ts with
            | nil => rfl
            | cons a as ih =>
                dsimp only [normalizeOpenTyStepList, openMirTyListNoParam]
                  at hTs
                change OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ
                      a ::
                    List.map
                      (OpenMirTy.substAndNormalize prog.traitRegistry normFuel
                        σ)
                      as =
                  normalizeOpenTyStep prog.traitRegistry a ::
                    normalizeOpenTyStepList prog.traitRegistry as
                have hA1 :
                    OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ a =
                      normalizeOpenTyStep prog.traitRegistry a := by
                  dsimp only [OpenMirTy.substAndNormalize]
                  rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf
                      _,
                    ← normalizeOpenTyStep_subst_idem prog.traitRegistry hRegWf σ
                      a,
                    openMirTy_subst_noParam σ _ (bool_and_left hTs),
                    normalizeOpenTyStep_idempotent prog.traitRegistry hRegWf a]
                rw [hA1, ih (bool_and_right hTs)]
          have hAMap := hAMapGen argsN hANoP0
          rw [hSelfNorm, hArgsNorm, hSIdem, hAMap, hRes]
          rfl
      | false =>
          rw [hSelfNorm, hArgsNorm]
          have hSStep :
              OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ
                  (normalizeOpenTyStep prog.traitRegistry selfN) =
                OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ
                  selfN := by
            dsimp only [OpenMirTy.substAndNormalize]
            rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf _,
              normalizeOpenTyStep_subst_idem prog.traitRegistry hRegWf σ selfN,
              ← normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf _]
          have hAStepGen : ∀ ts : List OpenMirTy,
              List.map
                  (fun t => OpenMirTy.substAndNormalize prog.traitRegistry
                    normFuel σ t)
                  (normalizeOpenTyStepList prog.traitRegistry ts) =
                List.map
                  (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ)
                  ts := by
            intro ts
            induction ts with
            | nil => rfl
            | cons a as ih =>
                dsimp only [normalizeOpenTyStepList, List.map]
                have hOne :
                    OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ
                        (normalizeOpenTyStep prog.traitRegistry a) =
                      OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ
                        a := by
                  dsimp only [OpenMirTy.substAndNormalize]
                  rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf
                      _,
                    normalizeOpenTyStep_subst_idem prog.traitRegistry hRegWf σ
                      a,
                    ← normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf
                      _]
                rw [hOne, ih]
          have hAStep := hAStepGen argsN
          rw [hSStep, hAStep]
          unfold evalOpenTySpec
          rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf _]
          dsimp only [normalizeOpenTyStep]
          rw [hSelfNorm, hArgsNorm]
          cases resolveAssocType prog.traitRegistry
              (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ selfN)
              tr
              (List.map
                (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ)
                argsN) idx with
          | some _ => rfl
          | none => rfl

/-- If a normalized open type reduces to `.int w s`, substituting any type-arg
list preserves that normalized result. -/
theorem normalizeOpenTyStep_eq_int_subst (reg : TraitRegistry)
    (hRegWf : TraitRegistryWf reg = true) (σ : List OpenMirTy)
    (ty : OpenMirTy) (w : IntWidth) (s : Bool)
    (h : normalizeOpenTyStep reg ty = .int w s) :
    normalizeOpenTyStep reg (OpenMirTy.subst σ ty) = .int w s := by
  cases ty with
  | int _ _ => exact h
  | assocProj selfTy tr args idx =>
      dsimp only [normalizeOpenTyStep] at h
      revert h
      cases hRes : resolveAssocType reg (normalizeOpenTyStep reg selfTy) tr
          (normalizeOpenTyStepList reg args) idx with
      | none => intro h; cases h
      | some rhs =>
          intro h
          have hInfo := resolveAssocType_wf_info reg hRegWf
            (normalizeOpenTyStep reg selfTy) tr
            (normalizeOpenTyStepList reg args) idx rhs hRes
          have hS := normalizeOpenTyStep_closed_subst reg hRegWf σ selfTy hInfo.1
          have hA :=
            (normalizeOpenTyStepList_closed_subst
              reg hRegWf σ args hInfo.2.1).2
          dsimp only [OpenMirTy.subst, normalizeOpenTyStep]
          rw [hS.2, hA, hRes]
          exact h
  | bool | unit | never | char | ordering | enum _ | tuple _ | slice _
  | array _ _ | adt _ _ | ref _ _ | rawPtr _ _ | param _ | unsupported =>
      cases h

/-- If a normalized open type reduces to `.bool`, substituting any type-arg
list preserves that normalized result. -/
theorem normalizeOpenTyStep_eq_bool_subst (reg : TraitRegistry)
    (hRegWf : TraitRegistryWf reg = true) (σ : List OpenMirTy)
    (ty : OpenMirTy) (h : normalizeOpenTyStep reg ty = .bool) :
    normalizeOpenTyStep reg (OpenMirTy.subst σ ty) = .bool := by
  cases ty with
  | bool => exact h
  | assocProj selfTy tr args idx =>
      dsimp only [normalizeOpenTyStep] at h
      revert h
      cases hRes : resolveAssocType reg (normalizeOpenTyStep reg selfTy) tr
          (normalizeOpenTyStepList reg args) idx with
      | none => intro h; cases h
      | some rhs =>
          intro h
          have hInfo := resolveAssocType_wf_info reg hRegWf
            (normalizeOpenTyStep reg selfTy) tr
            (normalizeOpenTyStepList reg args) idx rhs hRes
          have hS := normalizeOpenTyStep_closed_subst reg hRegWf σ selfTy hInfo.1
          have hA :=
            (normalizeOpenTyStepList_closed_subst
              reg hRegWf σ args hInfo.2.1).2
          dsimp only [OpenMirTy.subst, normalizeOpenTyStep]
          rw [hS.2, hA, hRes]
          exact h
  | int _ _ | unit | never | char | ordering | enum _ | tuple _ | slice _
  | array _ _ | adt _ _ | ref _ _ | rawPtr _ _ | param _ | unsupported =>
      cases h

private theorem evalNormOpenTySpec_tuple_one (env : TypeSpecEnv)
    (a : OpenMirTy) :
    evalNormOpenTySpec env (.tuple [a]) = none := by
  cases a <;> rfl

private theorem evalNormOpenTySpec_tuple_three (env : TypeSpecEnv)
    (a b c : OpenMirTy) (tl : List OpenMirTy) :
    evalNormOpenTySpec env (.tuple (a :: b :: c :: tl)) = none := by
  cases a <;>
    first
    | (cases b <;> rfl)
    | rfl

private theorem evalNormOpenTySpec_tuple_two (env : TypeSpecEnv)
    (a b : OpenMirTy) (sp : TypeLayoutSpec)
    (h : evalNormOpenTySpec env (.tuple [a, b]) = some sp) :
    ∃ w s, a = .int w s ∧ b = .bool := by
  cases a with
  | int w s =>
      cases b with
      | bool => exact ⟨w, s, rfl, rfl⟩
      | _ => cases h
  | _ => cases h

mutual
/-- Reverse implication on normalized specs with ZERO `normFuel` dependence. -/
theorem evalNormOpenTySpec_subst_param_some (reg : TraitRegistry)
    (hRegWf : TraitRegistryWf reg = true)
    (env' baseClosed : TypeSpecEnv) (σ : List OpenMirTy)
    (hAdt : env'.adtSpecs = baseClosed.adtSpecs)
    (hParam : ∀ i : Nat,
      openListGet? env'.paramSpecs i =
        (openListGet? σ i).bind (fun rep =>
          evalNormOpenTySpec baseClosed (normalizeOpenTyStep reg rep)))
    (hClosed : ∀ (i : Nat) (rep : OpenMirTy),
      openListGet? σ i = some rep → OpenMirTy.isClosed rep = true)
    (hAssoc : ∀ (s : OpenMirTy) (tr : TraitDefId) (args : List OpenMirTy)
        (idx : AssocItemIdx),
      resolveAssocType reg (normalizeOpenTyStep reg s) tr
          (normalizeOpenTyStepList reg args) idx = none →
      env'.assocSpecs (normalizeOpenTyStep reg s) tr
          (normalizeOpenTyStepList reg args) idx =
        evalNormOpenTySpec baseClosed
          (normalizeOpenTyStep reg
            (.assocProj (OpenMirTy.subst σ s) tr
              (OpenMirTy.substList σ args) idx))) :
    ∀ (ty : OpenMirTy) (sp : TypeLayoutSpec),
      evalNormOpenTySpec env' (normalizeOpenTyStep reg ty) = some sp →
      evalNormOpenTySpec baseClosed
          (normalizeOpenTyStep reg (OpenMirTy.subst σ ty)) =
        some sp
  | .bool, _, hEval | .int _ _, _, hEval | .unit, _, hEval | .never, _, hEval
  | .char, _, hEval | .ordering, _, hEval | .enum _, _, hEval => hEval
  | .unsupported, _, hEval => by cases hEval
  | .tuple fs, sp, hEval => by
      dsimp only [normalizeOpenTyStep] at hEval
      cases fs with
      | nil => exact hEval
      | cons a rest =>
          cases rest with
          | nil =>
              dsimp only [normalizeOpenTyStepList] at hEval
              rw [evalNormOpenTySpec_tuple_one] at hEval
              cases hEval
          | cons b tl =>
              cases tl with
              | cons c cs =>
                  dsimp only [normalizeOpenTyStepList] at hEval
                  rw [evalNormOpenTySpec_tuple_three] at hEval
                  cases hEval
              | nil =>
                  dsimp only [normalizeOpenTyStepList] at hEval
                  let ⟨w, s, hA, hB⟩ := evalNormOpenTySpec_tuple_two env'
                    (normalizeOpenTyStep reg a) (normalizeOpenTyStep reg b) sp
                    hEval
                  rw [hA, hB] at hEval
                  have hA' := normalizeOpenTyStep_eq_int_subst reg hRegWf σ a
                    w s hA
                  have hB' := normalizeOpenTyStep_eq_bool_subst reg hRegWf σ b
                    hB
                  dsimp only [OpenMirTy.subst, OpenMirTy.substList,
                    normalizeOpenTyStep, normalizeOpenTyStepList]
                  rw [hA', hB']
                  exact hEval
  | .param id, sp, hEval => by
      dsimp only [normalizeOpenTyStep, evalNormOpenTySpec] at hEval
      rw [hParam id] at hEval
      revert hEval
      cases hGet : openListGet? σ id with
      | none =>
          intro hEval
          change none = some sp at hEval
          cases hEval
      | some rep =>
          intro hEval
          change evalNormOpenTySpec baseClosed
              (normalizeOpenTyStep reg rep) =
            some sp at hEval
          dsimp only [normalizeOpenTyStep, OpenMirTy.subst]
          rw [hGet]
          exact hEval
  | .slice e, sp, hEval => by
      dsimp only [normalizeOpenTyStep, evalNormOpenTySpec] at hEval
      revert hEval
      cases hE : evalNormOpenTySpec env' (normalizeOpenTyStep reg e) with
      | none => intro hEval; cases hEval
      | some eSp =>
          intro hEval
          dsimp only [normalizeOpenTyStep, OpenMirTy.subst, evalNormOpenTySpec]
          rw [evalNormOpenTySpec_subst_param_some reg hRegWf env' baseClosed σ
            hAdt hParam hClosed hAssoc e eSp hE]
          exact hEval
  | .array e n, sp, hEval => by
      dsimp only [normalizeOpenTyStep, evalNormOpenTySpec] at hEval
      revert hEval
      cases hE : evalNormOpenTySpec env' (normalizeOpenTyStep reg e) with
      | none => intro hEval; cases hEval
      | some eSp =>
          intro hEval
          dsimp only [normalizeOpenTyStep, OpenMirTy.subst, evalNormOpenTySpec]
          rw [evalNormOpenTySpec_subst_param_some reg hRegWf env' baseClosed σ
            hAdt hParam hClosed hAssoc e eSp hE]
          exact hEval
  | .ref m p, sp, hEval => by
      dsimp only [normalizeOpenTyStep, evalNormOpenTySpec] at hEval
      revert hEval
      cases hP : evalNormOpenTySpec env' (normalizeOpenTyStep reg p) with
      | none => intro hEval; cases hEval
      | some pSp =>
          intro hEval
          dsimp only [normalizeOpenTyStep, OpenMirTy.subst, evalNormOpenTySpec]
          rw [evalNormOpenTySpec_subst_param_some reg hRegWf env' baseClosed σ
            hAdt hParam hClosed hAssoc p pSp hP]
          exact hEval
  | .rawPtr m p, sp, hEval => by
      dsimp only [normalizeOpenTyStep, evalNormOpenTySpec] at hEval
      revert hEval
      cases hP : evalNormOpenTySpec env' (normalizeOpenTyStep reg p) with
      | none => intro hEval; cases hEval
      | some pSp =>
          intro hEval
          dsimp only [normalizeOpenTyStep, OpenMirTy.subst, evalNormOpenTySpec]
          rw [evalNormOpenTySpec_subst_param_some reg hRegWf env' baseClosed σ
            hAdt hParam hClosed hAssoc p pSp hP]
          exact hEval
  | .adt id args, sp, hEval => by
      dsimp only [normalizeOpenTyStep, evalNormOpenTySpec] at hEval
      revert hEval
      cases hAs : evalNormOpenTySpecList env'
          (normalizeOpenTyStepList reg args) with
      | none => intro hEval; cases hEval
      | some argSps =>
          intro hEval
          dsimp only [normalizeOpenTyStep, OpenMirTy.subst, evalNormOpenTySpec]
          rw [← hAdt, evalNormOpenTySpec_subst_param_some_list reg hRegWf env'
            baseClosed σ hAdt hParam hClosed hAssoc args argSps hAs]
          exact hEval
  | .assocProj s tr args idx, sp, hEval => by
      dsimp only [normalizeOpenTyStep] at hEval
      revert hEval
      cases hRes : resolveAssocType reg (normalizeOpenTyStep reg s) tr
          (normalizeOpenTyStepList reg args) idx with
      | some rhs =>
          intro hEval
          have hInfo := resolveAssocType_wf_info reg hRegWf
            (normalizeOpenTyStep reg s) tr (normalizeOpenTyStepList reg args)
            idx rhs hRes
          have hS := normalizeOpenTyStep_closed_subst reg hRegWf σ s hInfo.1
          have hA :=
            (normalizeOpenTyStepList_closed_subst
              reg hRegWf σ args hInfo.2.1).2
          dsimp only [OpenMirTy.subst, normalizeOpenTyStep]
          rw [hS.2, hA, hRes]
          rw [← evalNormOpenTySpec_isClosed_env_congr env' baseClosed hAdt rhs
            hInfo.2.2]
          exact hEval
      | none =>
          intro hEval
          dsimp only [evalNormOpenTySpec] at hEval
          dsimp only [OpenMirTy.subst]
          rw [← hAssoc s tr args idx hRes]
          exact hEval

theorem evalNormOpenTySpec_subst_param_some_list (reg : TraitRegistry)
      (hRegWf : TraitRegistryWf reg = true)
      (env' baseClosed : TypeSpecEnv) (σ : List OpenMirTy)
      (hAdt : env'.adtSpecs = baseClosed.adtSpecs)
      (hParam : ∀ i : Nat,
        openListGet? env'.paramSpecs i =
          (openListGet? σ i).bind (fun rep =>
            evalNormOpenTySpec baseClosed (normalizeOpenTyStep reg rep)))
      (hClosed : ∀ (i : Nat) (rep : OpenMirTy),
        openListGet? σ i = some rep → OpenMirTy.isClosed rep = true)
      (hAssoc : ∀ (s : OpenMirTy) (tr : TraitDefId) (args : List OpenMirTy)
          (idx : AssocItemIdx),
        resolveAssocType reg (normalizeOpenTyStep reg s) tr
            (normalizeOpenTyStepList reg args) idx = none →
        env'.assocSpecs (normalizeOpenTyStep reg s) tr
            (normalizeOpenTyStepList reg args) idx =
          evalNormOpenTySpec baseClosed
            (normalizeOpenTyStep reg
              (.assocProj (OpenMirTy.subst σ s) tr
                (OpenMirTy.substList σ args) idx))) :
      ∀ (xs : List OpenMirTy) (sps : List TypeLayoutSpec),
        evalNormOpenTySpecList env' (normalizeOpenTyStepList reg xs) =
          some sps →
        evalNormOpenTySpecList baseClosed
          (normalizeOpenTyStepList reg (OpenMirTy.substList σ xs)) = some sps
    | [], sps, hL => by cases hL; rfl
    | x :: xs, sps, hL => by
        dsimp only [normalizeOpenTyStepList, evalNormOpenTySpecList] at hL
        revert hL
        cases hx : evalNormOpenTySpec env' (normalizeOpenTyStep reg x) with
        | none => intro hL; cases hL
        | some xSp =>
            intro hL
            revert hL
            cases hxs : evalNormOpenTySpecList env'
                (normalizeOpenTyStepList reg xs) with
            | none => intro hL; cases hL
            | some xsSps =>
                intro hL
                cases hL
                dsimp only [OpenMirTy.substList, normalizeOpenTyStepList,
                  evalNormOpenTySpecList]
                rw [evalNormOpenTySpec_subst_param_some reg hRegWf env'
                    baseClosed σ hAdt hParam hClosed hAssoc x xSp hx,
                  evalNormOpenTySpec_subst_param_some_list reg hRegWf env'
                    baseClosed σ hAdt hParam hClosed hAssoc xs xsSps hxs]
end

/-- Reverse implication (unconditional on `ty`): whenever `evalOpenTySpec`
succeeds on `env'.typeSpecs` with `sp`, `evalOpenTySpec` on `baseClosed` at
`substAndNormalize σ ty` also yields `sp`. -/
theorem evalOpenTySpec_subst_param_some (prog : OpenProgram)
    (hRegWf : TraitRegistryWf prog.traitRegistry = true)
    (env : OpenExecEnv) (σ : List OpenMirTy) (paramSpecs : List TypeLayoutSpec)
    (paramInvs : List (List AllocByte → Prop))
    (hLenEq : paramSpecs.length = σ.length)
    (hMap : ∀ (i : Nat) (ty : OpenMirTy), openListGet? σ i = some ty →
      ∃ sp : TypeLayoutSpec, openListGet? paramSpecs i = some sp ∧
        evalOpenTySpec prog.traitRegistry normFuel
          { env.typeSpecs with paramSpecs := [], paramInvs := [] } ty =
          some sp ∧
        OpenMirTy.isClosed ty = true) :
    let baseClosed : TypeSpecEnv :=
      { env.typeSpecs with paramSpecs := [], paramInvs := [] }
    let assocSpecFn := instAssocSpecs prog.traitRegistry env.typeSpecs σ
    let env' : OpenExecEnv :=
      { env with typeSpecs := (substTypeSpecEnv env.typeSpecs paramSpecs
          paramInvs assocSpecFn) }
    ∀ (ty : OpenMirTy) (sp : TypeLayoutSpec),
      evalOpenTySpec prog.traitRegistry normFuel env'.typeSpecs ty = some sp →
      evalOpenTySpec prog.traitRegistry normFuel baseClosed
        (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ ty) =
        some sp := by
  intro baseClosed assocSpecFn env' ty sp hEval
  have hParam : ∀ i : Nat,
      openListGet? env'.typeSpecs.paramSpecs i =
        (openListGet? σ i).bind (fun rep =>
          evalNormOpenTySpec baseClosed
            (normalizeOpenTyStep prog.traitRegistry rep)) := by
    intro i
    dsimp only [env', substTypeSpecEnv]
    cases hGet : openListGet? σ i with
    | some rep =>
        cases hMap i rep hGet with
        | intro sp hRest =>
            have hSp := hRest.1
            have hEvalRep := hRest.2.1
            unfold evalOpenTySpec at hEvalRep
            rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf rep]
              at hEvalRep
            rw [hSp]
            exact hEvalRep.symm
    | none =>
        have hAux : ∀ (ps : List TypeLayoutSpec) (ts : List OpenMirTy)
            (k : Nat), ps.length = ts.length → openListGet? ts k = none →
            openListGet? ps k = none := by
          intro ps
          induction ps with
          | nil => intro ts k _ _; cases k <;> rfl
          | cons p ps' ih =>
              intro ts k hL hN
              cases ts with
              | nil => cases hL
              | cons t ts' =>
                  cases k with
                  | zero => cases hN
                  | succ j => exact ih ts' j (Nat.succ.inj hL) hN
        exact hAux paramSpecs σ i hLenEq hGet
  have hClosed : ∀ (i : Nat) (rep : OpenMirTy),
      openListGet? σ i = some rep → OpenMirTy.isClosed rep = true := by
    intro i rep hGet
    cases hMap i rep hGet with
    | intro _ hRest => exact hRest.2.2
  have hAssoc : ∀ (s : OpenMirTy) (tr : TraitDefId) (args : List OpenMirTy)
      (idx : AssocItemIdx),
      resolveAssocType prog.traitRegistry
          (normalizeOpenTyStep prog.traitRegistry s) tr
          (normalizeOpenTyStepList prog.traitRegistry args) idx = none →
      env'.typeSpecs.assocSpecs (normalizeOpenTyStep prog.traitRegistry s) tr
          (normalizeOpenTyStepList prog.traitRegistry args) idx =
        evalNormOpenTySpec baseClosed
          (normalizeOpenTyStep prog.traitRegistry
            (.assocProj (OpenMirTy.subst σ s) tr
              (OpenMirTy.substList σ args) idx)) := by
    intro s tr args idx hRes
    dsimp only [env', substTypeSpecEnv, assocSpecFn, instAssocSpecs]
    cases hNoP :
        openMirTyNoParam (normalizeOpenTyStep prog.traitRegistry s) &&
          openMirTyListNoParam
            (normalizeOpenTyStepList prog.traitRegistry args) with
    | true =>
        have hSNoP := openMirTy_subst_noParam σ _ (bool_and_left hNoP)
        have hANoP := openMirTyList_subst_noParam σ _
          (bool_and_right hNoP)
        have hAList :
            normalizeOpenTyStepList prog.traitRegistry
                (OpenMirTy.substList σ args) =
              normalizeOpenTyStepList prog.traitRegistry args := by
          rw [← normalizeOpenTyStepList_subst_idem
            prog.traitRegistry hRegWf σ args, hANoP,
            normalizeOpenTyStepList_idempotent
              prog.traitRegistry hRegWf args]
        dsimp only [normalizeOpenTyStep]
        rw [← normalizeOpenTyStep_subst_idem prog.traitRegistry hRegWf σ s,
          hSNoP, normalizeOpenTyStep_idempotent prog.traitRegistry hRegWf s,
          hAList, hRes]
        rfl
    | false =>
        have hSIdem :
            normalizeOpenTyStep prog.traitRegistry
                (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ
                  (normalizeOpenTyStep prog.traitRegistry s)) =
              normalizeOpenTyStep prog.traitRegistry (OpenMirTy.subst σ s) := by
          dsimp only [OpenMirTy.substAndNormalize]
          rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf _,
            normalizeOpenTyStep_idempotent prog.traitRegistry hRegWf _,
            normalizeOpenTyStep_subst_idem prog.traitRegistry hRegWf σ s]
        have hAMapGen : ∀ ts : List OpenMirTy,
            normalizeOpenTyStepList prog.traitRegistry
                (List.map
                  (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ)
                  (normalizeOpenTyStepList prog.traitRegistry ts)) =
              normalizeOpenTyStepList prog.traitRegistry
                (OpenMirTy.substList σ ts) := by
          intro ts
          induction ts with
          | nil => rfl
          | cons a as ihAs =>
              change normalizeOpenTyStep prog.traitRegistry
                    (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ
                      (normalizeOpenTyStep prog.traitRegistry a)) ::
                  normalizeOpenTyStepList prog.traitRegistry
                    (List.map
                      (OpenMirTy.substAndNormalize prog.traitRegistry normFuel
                        σ)
                      (normalizeOpenTyStepList prog.traitRegistry as)) =
                normalizeOpenTyStep prog.traitRegistry (OpenMirTy.subst σ a) ::
                  normalizeOpenTyStepList prog.traitRegistry
                    (OpenMirTy.substList σ as)
              have hA1 : normalizeOpenTyStep prog.traitRegistry
                  (OpenMirTy.substAndNormalize prog.traitRegistry normFuel σ
                    (normalizeOpenTyStep prog.traitRegistry a)) =
                  normalizeOpenTyStep prog.traitRegistry
                    (OpenMirTy.subst σ a) := by
                dsimp only [OpenMirTy.substAndNormalize]
                rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf _,
                  normalizeOpenTyStep_idempotent prog.traitRegistry hRegWf _,
                  normalizeOpenTyStep_subst_idem prog.traitRegistry hRegWf σ a]
              rw [hA1, ihAs]
        have hAMap := hAMapGen args
        unfold evalOpenTySpec
        rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf _]
        apply congrArg (evalNormOpenTySpec baseClosed)
        dsimp only [normalizeOpenTyStep]
        rw [hSIdem, hAMap]
  unfold evalOpenTySpec at hEval
  unfold evalOpenTySpec OpenMirTy.substAndNormalize
  rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf ty] at hEval
  rw [normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf
      (OpenMirTy.subst σ ty),
    normalizeOpenTy_normFuel_eq_step prog.traitRegistry hRegWf
      (normalizeOpenTyStep prog.traitRegistry (OpenMirTy.subst σ ty)),
    normalizeOpenTyStep_idempotent prog.traitRegistry hRegWf
      (OpenMirTy.subst σ ty)]
  exact evalNormOpenTySpec_subst_param_some prog.traitRegistry hRegWf
    env'.typeSpecs baseClosed σ rfl hParam hClosed hAssoc ty sp hEval

end Anneal.Generic

end
