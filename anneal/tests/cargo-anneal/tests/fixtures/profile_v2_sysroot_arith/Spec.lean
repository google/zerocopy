-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirAst
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Safety precondition for `ref_unchecked_add(&u64, &u64)`: the two pointed-to
`u64` values do not overflow unsigned 64-bit addition. -/
noncomputable def uncheckedAddSafety (q : Query) : Prop :=
  match q.args with
  | [.ptr p1, .ptr p2] =>
    match p1.allocId, p2.allocId with
    | some id1, some id2 =>
      match loadIndirectV2 (entryMemoryWithCaller q.callerMem)
          (.int .i64 false) ⟨id1, p1.offsetBytes.toNat⟩,
        loadIndirectV2 (entryMemoryWithCaller q.callerMem)
          (.int .i64 false) ⟨id2, p2.offsetBytes.toNat⟩ with
      | .ok (some (.scalar sv1)), .ok (some (.scalar sv2)) =>
        sv1.bits.toNat + sv2.bits.toNat < 2 ^ 64
      | _, _ => False
    | _, _ => False
  | _ => False

def specs : SpecsV2 :=
  {
    safety := fun ident q =>
      if ident == "rust-path-v1::ref_unchecked_add" then
        uncheckedAddSafety q
      else
        True
    property := fun prog =>
      (∃ b, Trusted.MirSemantics.getElem? prog.bodies 0 = some b ∧
          b.identity = "rust-path-v1::ref_wrapping_ops" ∧
          ∀ q, ValidEntryArgsV2 b q →
            match q.args with
            | [.ptr p1, .ptr p2] =>
              match p1.allocId, p2.allocId with
              | some id1, some id2 =>
                match loadIndirectV2 (entryMemoryWithCaller q.callerMem)
                    (.int .i64 false) ⟨id1, p1.offsetBytes.toNat⟩,
                  loadIndirectV2 (entryMemoryWithCaller q.callerMem)
                    (.int .i64 false) ⟨id2, p2.offsetBytes.toNat⟩ with
                | .ok (some (.scalar sv1)), .ok (some (.scalar sv2)) =>
                  let addV : Val := .scalar ⟨.i64, false,
                    truncateBits .i64
                      (bvOfInt 128 (decodeScalar sv1 + decodeScalar sv2))⟩
                  let subV : Val := .scalar ⟨.i64, false,
                    truncateBits .i64
                      (bvOfInt 128 (decodeScalar sv1 - decodeScalar sv2))⟩
                  let mulV : Val := .scalar ⟨.i64, false,
                    truncateBits .i64
                      (bvOfInt 128 (decodeScalar sv1 * decodeScalar sv2))⟩
                  BehaviorV2 (entryProgForBody prog 0) q
                    (TerminalOut.returned
                      ⟨.tuple [addV, subV, mulV], q.callerMem⟩)
                | _, _ => False
              | _, _ => False
            | _ => False) ∧
      (∃ b, Trusted.MirSemantics.getElem? prog.bodies 1 = some b ∧
          b.identity = "rust-path-v1::ref_unchecked_add" ∧
          ∀ q, ValidEntryArgsV2 b q → uncheckedAddSafety q →
            match q.args with
            | [.ptr p1, .ptr p2] =>
              match p1.allocId, p2.allocId with
              | some id1, some id2 =>
                match loadIndirectV2 (entryMemoryWithCaller q.callerMem)
                    (.int .i64 false) ⟨id1, p1.offsetBytes.toNat⟩,
                  loadIndirectV2 (entryMemoryWithCaller q.callerMem)
                    (.int .i64 false) ⟨id2, p2.offsetBytes.toNat⟩ with
                | .ok (some (.scalar sv1)), .ok (some (.scalar sv2)) =>
                  let sumV : Val := .scalar ⟨.i64, false,
                    truncateBits .i64
                      (bvOfInt 128 (decodeScalar sv1 + decodeScalar sv2))⟩
                  BehaviorV2 (entryProgForBody prog 1) q
                    (TerminalOut.returned ⟨sumV, q.callerMem⟩)
                | _, _ => False
              | _, _ => False
            | _ => False)
  }

end Spec
