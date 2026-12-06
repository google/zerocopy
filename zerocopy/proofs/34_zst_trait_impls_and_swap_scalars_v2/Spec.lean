-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

def returnsExactly (p : Program) (defId : DefId) (q : Query)
    (out : TerminalOut) : Prop :=
  BehaviorV2 (entryProgForBody p defId) q out ∧
  SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = out)

def unit1BodyPost (p : Program) (defId : DefId) (identity : String) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body =>
    body.identity = identity ∧ body.isUnsafe = false ∧
    body.argumentCount = 1 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      returnsExactly p defId q (.returned ⟨.unit, q.callerMem⟩)

def boolTrue2BodyPost (p : Program) (defId : DefId) (identity : String) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body =>
    body.identity = identity ∧ body.isUnsafe = false ∧
    body.argumentCount = 2 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      returnsExactly p defId q (.returned ⟨.bool true, q.callerMem⟩)

def zst0BodyPost (p : Program) (defId : DefId) (identity : String) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body =>
    body.identity = identity ∧ body.isUnsafe = false ∧
    body.argumentCount = 0 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      returnsExactly p defId q (.returned ⟨.tuple [], q.callerMem⟩)

def swapBodyPost (p : Program) (defId : DefId) (identity : String) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body =>
    body.identity = identity ∧ body.isUnsafe = false ∧
    body.argumentCount = 1 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ a b : Val, q.args = [.tuple [a, b]] ∧
        returnsExactly p defId q (.returned ⟨.tuple [b, a], q.callerMem⟩)

def property (p : Program) : Prop :=
  boolTrue2BodyPost p 0 "rust-path-v1::<error::AllocError as core::cmp::PartialEq>::eq" ∧
  unit1BodyPost p 1 "rust-path-v1::<error::AllocError as core::cmp::Eq>::assert_fields_are_eq" ∧
  zst0BodyPost p 2 "rust-path-v1::<pointer::cast::IdCast as core::default::Default>::default" ∧
  swapBodyPost p 3 "rust-path-v1::swap::<(), usize>" ∧
  swapBodyPost p 4 "rust-path-v1::swap::<bool, char>" ∧
  swapBodyPost p 5 "rust-path-v1::swap::<bool, u8>" ∧
  swapBodyPost p 6 "rust-path-v1::swap::<char, usize>" ∧
  swapBodyPost p 7 "rust-path-v1::swap::<core::cmp::Ordering, bool>" ∧
  swapBodyPost p 8 "rust-path-v1::swap::<i16, i32>" ∧
  swapBodyPost p 9 "rust-path-v1::swap::<i32, i64>" ∧
  swapBodyPost p 10 "rust-path-v1::swap::<i8, i16>" ∧
  swapBodyPost p 11 "rust-path-v1::swap::<u128, i128>" ∧
  swapBodyPost p 12 "rust-path-v1::swap::<u16, u32>" ∧
  swapBodyPost p 13 "rust-path-v1::swap::<u32, u64>" ∧
  swapBodyPost p 14 "rust-path-v1::swap::<u64, u128>" ∧
  swapBodyPost p 15 "rust-path-v1::swap::<u8, u16>" ∧
  swapBodyPost p 16 "rust-path-v1::swap::<u8, u32>" ∧
  swapBodyPost p 17 "rust-path-v1::swap::<u8, u64>" ∧
  swapBodyPost p 18 "rust-path-v1::swap::<usize, isize>"

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩

end Spec
