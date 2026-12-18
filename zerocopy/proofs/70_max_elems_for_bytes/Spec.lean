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

/-!
# `layout::max_elems_for_bytes`

Specifies the safe function `layout::max_elems_for_bytes` (body `0`) of
unmodified `zerocopy/src/layout.rs`:

```text
const fn max_elems_for_bytes(bytes: usize, elem_size: NonZeroUsize) -> (usize, usize) {
    let elems = bytes / elem_size.get();
    let used = match elems.checked_mul(elem_size.get()) {
        Some(used) => used,
        None => const_unreachable!(),
    };
    (elems, used)
}
```

The function returns the largest number of `elem_size`-byte elements that fit
in `bytes` bytes, and the number of bytes those elements occupy. Its Kani
postcondition (`layout.rs`) states, for the returned `(elems, used)`, that
`elems * elem_size` does not overflow and equals `used`, that
`used <= bytes`, that `bytes - used < elem_size`, and that `used + elem_size`
either overflows or exceeds `bytes`.

On every valid entry, body `0` is proved well-formed (so the
`const_unreachable!()` arm, which panics, is never reached) and to return
exactly `(bytes / elem_size, bytes / elem_size * elem_size)`, with caller memory
unchanged, as its unique terminal outcome. `maxElemsPost` states both this
closed form and the Kani postcondition over the natural numbers.
-/

/-- On entry `q`, body `defId` is well-formed, returns `out`, and has no other
terminal outcome. -/
def returnsExactly (p : Program) (defId : DefId) (q : Query)
    (out : TerminalOut) : Prop :=
  BehaviorV2 (entryProgForBody p defId) q out ∧
  SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = out)

/-- `usize::MAX + 1` on the 64-bit target. -/
def usizeModulus : Nat := 18446744073709551616

/-- The `usize` (or `NonZeroUsize`) value `n`. -/
def usizeVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

/-- The `(usize, usize)` tuple `(a, b)`. -/
def pairVal (a b : Nat) : Val :=
  .tuple [usizeVal a, usizeVal b]

def maxElemsForBytesIdentity : String :=
  "rust-path-v1::layout::max_elems_for_bytes"

/-- Entry `q` passes `bytes` and the nonzero `elem_size`. -/
def entryArgs (q : Query) (bytes elemSize : Nat) : Prop :=
  bytes < usizeModulus ∧ 0 < elemSize ∧ elemSize < usizeModulus ∧
  q.args = [usizeVal bytes, usizeVal elemSize]

/-- The Kani postcondition of `max_elems_for_bytes` for the result
`(elems, used)`, over the natural numbers: the product `elems * elem_size`
fits in `usize` and equals `used`, `used <= bytes`,
`bytes - used < elem_size`, and if `used + elem_size` fits in `usize` then it
exceeds `bytes`. -/
def kaniPost (bytes elemSize elems used : Nat) : Prop :=
  elems * elemSize < usizeModulus ∧ elems * elemSize = used ∧ used ≤ bytes ∧
  bytes - used < elemSize ∧
  (used + elemSize < usizeModulus → bytes < used + elemSize)

/-- Every valid entry `q` of body `0` passes `bytes` and a nonzero
`elem_size`, and on it the body returns
`(bytes / elem_size, bytes / elem_size * elem_size)` with caller memory
unchanged. The result satisfies the Kani postcondition. -/
def maxElemsPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 0 with
  | none => False
  | some body =>
    body.identity = maxElemsForBytesIdentity ∧ body.isUnsafe = false ∧
    body.argumentCount = 2 ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ bytes elemSize : Nat, entryArgs q bytes elemSize ∧
        kaniPost bytes elemSize (bytes / elemSize)
          (bytes / elemSize * elemSize) ∧
        returnsExactly p 0 q
          (.returned ⟨pairVal (bytes / elemSize)
            (bytes / elemSize * elemSize), q.callerMem⟩)

/-- `max_elems_for_bytes` is a safe function, so `BodyVerifiedV2` requires it
to be well-formed on every valid entry and never consults its safety
precondition. -/
def safetyPre (_identity : String) (_q : Query) : Prop := True

def property (p : Program) : Prop := maxElemsPost p

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
