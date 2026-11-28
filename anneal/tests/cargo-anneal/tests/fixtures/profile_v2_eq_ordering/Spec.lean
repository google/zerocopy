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

def defaultId : String := "rust-path-v1::default_u32_and_bool"
def refEqId : String := "rust-path-v1::ref_u32_eq_ne"
def unitEqId : String := "rust-path-v1::unit_eq_ne"
def cmpU8Id : String := "rust-path-v1::cmp_u8"

def safetyPre (_ : String) (_ : Query) : Prop := True

def defaultPost (p : Program) : Prop :=
  ∃ (defId : DefId) (body : Body),
    Trusted.MirSemantics.getElem? p.bodies defId = some body ∧
    body.identity = defaultId ∧
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      BehaviorV2 (entryProgForBody p defId) q
        (TerminalOut.returned
          ⟨.tuple [.scalar ⟨.i32, false, BitVec.ofNat 128 0⟩, .bool false],
            q.callerMem⟩)

def refEqPost (p : Program) : Prop :=
  ∃ (defId : DefId) (body : Body),
    Trusted.MirSemantics.getElem? p.bodies defId = some body ∧
    body.identity = refEqId ∧
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [.ptr p1, .ptr p2] =>
        match p1.allocId, p2.allocId with
        | some id1, some id2 =>
          match loadIndirectV2 (entryMemoryWithCaller q.callerMem)
              (.int .i32 false) ⟨id1, p1.offsetBytes.toNat⟩,
            loadIndirectV2 (entryMemoryWithCaller q.callerMem)
              (.int .i32 false) ⟨id2, p2.offsetBytes.toNat⟩ with
          | .ok (some (.scalar sv1)), .ok (some (.scalar sv2)) =>
            let eqB := decide (decodeScalar sv1 = decodeScalar sv2)
            BehaviorV2 (entryProgForBody p defId) q
              (TerminalOut.returned ⟨.tuple [.bool eqB, .bool (!eqB)], q.callerMem⟩)
          | _, _ => False
        | _, _ => False
      | _ => False

def unitEqPost (p : Program) : Prop :=
  ∃ (defId : DefId) (body : Body),
    Trusted.MirSemantics.getElem? p.bodies defId = some body ∧
    body.identity = unitEqId ∧
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      BehaviorV2 (entryProgForBody p defId) q
        (TerminalOut.returned ⟨.tuple [.bool true, .bool false], q.callerMem⟩)

def cmpU8Post (p : Program) : Prop :=
  ∃ (defId : DefId) (body : Body),
    Trusted.MirSemantics.getElem? p.bodies defId = some body ∧
    body.identity = cmpU8Id ∧
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [.scalar aSv, .scalar bSv] =>
        let expected : OrderingVal :=
          if decide (decodeScalar aSv < decodeScalar bSv) then .less
          else if decide (decodeScalar bSv < decodeScalar aSv) then .greater
          else .equal
        BehaviorV2 (entryProgForBody p defId) q
          (TerminalOut.returned ⟨.ordering expected, q.callerMem⟩)
      | _ => False

def property (p : Program) : Prop :=
  defaultPost p ∧ refEqPost p ∧ unitEqPost p ∧ cmpU8Post p

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
