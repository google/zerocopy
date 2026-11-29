-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_semantics
module
prelude
public import Init.NotationExtra
public import Init.Data.BitVec.BasicAux
public import Init.Data.Nat.Div.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Ops
public import Trusted.MirSemantics.Enum
public import Trusted.MirSemantics.Layout
public import Trusted.MirSemantics.Memory
public import Trusted.MirSemantics.Bytes
public import Trusted.MirSemantics.CoreContracts

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

/-!
# Heap Allocation Contracts (`Trusted.MirSemantics.AllocContracts`)

Operational contract layer for `alloc::vec::Vec<T>` and
`alloc::boxed::Box<P>` (with the `Global` allocator) in Profile v2. The
contracts model the standard library of the pinned nightly toolchain,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`; every `library/`
citation below is at that commit.

Contracts track real `AllocId` provenance (`allocId ≠ 0` when backed by a
non-empty heap buffer), capacity/length bounds (`len ≤ cap`,
`cap * size ≤ isize::MAX`), buffer alignment and initialization, and fresh
disjoint allocation ids on `with_capacity`, buffer growth, `Box::clone`, and
`Box::new`. Zero-sized element/pointee types use dangling aligned pointers
without allocating heap bytes. The upstream `RawVec` documents these
obligations (`library/alloc/src/raw_vec/mod.rs:55-61`):

> "/// * Produces `Unique::dangling()` on zero-sized types.
> /// * Produces `Unique::dangling()` on zero-length allocations.
> /// * Avoids freeing `Unique::dangling()`.
> /// * Catches all overflows in capacity computations (promotes them to
> \"capacity overflow\" panics).
> ...
> /// * Calls `handle_alloc_error` for fallible allocations."

(The fourth quoted line is wrapped here; upstream it is one line.)

A capacity overflow, like an out-of-bounds `Vec` index, is a safe
unconditional panic. The `*Outcome` evaluators report it as
`CoreCallOutcome.panicked`, which `evalTerminatorV2` terminates as `.aborted`
under an eligible `--panic abort` and otherwise faults with `.unsupported`.
Undefined behavior faults with `.undefined`.

**Assumption: allocation never fails.** `allocHeapBuffer` always succeeds:
the model assumes an unbounded heap and does not model the out-of-memory path,
where the allocator returns an error and the standard library calls
`handle_alloc_error` (`library/alloc/src/alloc.rs:513-532`):

> "/// This function is guaranteed to diverge (not return normally with a
> value), but depending on
> /// global configuration, it may either panic (resulting in unwinding or
> aborting as per
> /// configuration for all panics), or abort the process (with no
> unwinding)."

(Wrapped here.) A program that the model shows to return normally may
therefore instead diverge on a real machine that runs out of memory. Receipts
for Profile v2 record this assumption.
-/

/-! ## Logical Models and Well-Formedness Predicates -/

/-- Logical view of an `alloc::vec::Vec<T>` handle. -/
structure VecModel where
  elem : MirTy
  ptr : PtrVal
  cap : UInt64
  len : UInt64

/-- Logical view of an `alloc::boxed::Box<P>` handle (`len = some n` for
`Box<[T]>`, `len = none` for sized `Box<T>`). -/
structure BoxModel where
  pointee : MirTy
  ptr : PtrVal
  len : Option UInt64

/-- Encode a `VecModel` as a `Val.vec`. -/
noncomputable def VecModel.toVal (v : VecModel) : Val :=
  .vec v.ptr v.cap v.len

/-- Decidable check that `v : VecModel` satisfies `Vec` invariants in `m`,
including `RawVecInner.cap : UsizeNoHighBit` (`cap < 2^63`) even for ZSTs. -/
noncomputable def vecValidInMem (m : MemoryState) (isMut : Bool)
    (v : VecModel) : Except FaultKind Unit :=
  if !isOwnedDataTyV2 v.elem then
    .error .unsupported
  else if !Nat.blt v.cap.toNat isizeMaxBytes then
    .error .undefined
  else
    ownedHeapBufValidInMem m isMut v.elem v.ptr v.cap v.len

/-- Decidable check that `b : BoxModel` satisfies `Box` invariants in `m`. -/
noncomputable def boxValidInMem (m : MemoryState) (isMut : Bool)
    (b : BoxModel) : Except FaultKind Unit :=
  match b.pointee with
  | .slice elem =>
    if !isOwnedDataTyV2 elem then
      .error .unsupported
    else
      boxPointeeValidInMem m isMut b.pointee b.ptr b.len
  | pt =>
    if !isOwnedDataTyV2 pt then
      .error .unsupported
    else
      boxPointeeValidInMem m isMut pt b.ptr b.len

/-- Dangling non-null aligned pointer for empty/ZST buffers, with address
equal to the alignment and no provenance
(`library/core/src/ptr/non_null.rs:126-129`):

> "pub const fn dangling() -> Self {
>     let align = crate::mem::Alignment::of::<T>();
>     NonNull::without_provenance(align.as_nonzero_usize())
> }" -/
noncomputable def danglingAligned (alignLog2 : Nat) : PtrVal :=
  ⟨none, UInt64.ofNat (Nat.pow 2 alignLog2), .isize⟩

/-- Allocate a fresh, mutable, uninitialized heap allocation of `byteSize`
bytes and alignment `alignLog2`, returning its base pointer and updated
memory. This always succeeds: allocation failure (`handle_alloc_error`) is not
modeled (see the module documentation). -/
noncomputable def allocHeapBuffer (m : MemoryState)
    (byteSize alignLog2 : Nat) : MemoryState × PtrVal :=
  let (m1, aid) := m.reserveAllocId
  let alloc : Allocation := {
    allocId := aid
    alignLog2 := alignLog2
    mutability := .mut
    bytes := List.replicate byteSize .uninit
    live := true
  }
  ({ m1 with allocations := m1.allocations ++ [alloc] },
    ⟨some aid, 0, .isize⟩)

/-- Mark an existing backing heap allocation dead (`live := false`) when
reallocated. Requires offset `0`, liveness, and mutability. -/
noncomputable def retireHeapBuffer (m : MemoryState) (p : PtrVal) :
    Except FaultKind MemoryState :=
  match p.allocId with
  | none => .ok m
  | some aid => deallocateStack m ⟨aid, p.offsetBytes.toNat⟩

/-- Capacity after growing a buffer of `curCap` elements of size `elemSize` to
hold at least `minCap` elements, matching `RawVecInner::grow_amortized`
(`library/alloc/src/raw_vec/mod.rs:502-532`):

> "if elem_layout.size() == 0 {
> ...
>     return Err(CapacityOverflow.into());
> }
> ...
> let required_cap = len.checked_add(additional).ok_or(CapacityOverflow)?;
> ...
> let cap = cmp::max(self.cap.as_inner() * 2, required_cap);
> let cap = cmp::max(min_non_zero_cap(elem_layout.size()), cap);"

followed by `finish_grow`, whose first line is
`let new_layout = layout_array(cap, elem_layout)?;` (`:548`), which fails with
`CapacityOverflow` when `cap * size` exceeds `isize::MAX`. A
`CapacityOverflow` is a panic (`handle_error`, `:882-892`), so `none` here
means the operation panics. `min_non_zero_cap` is 8 for 1-byte elements, 4
for elements of at most 1024 bytes, and 1 otherwise (`:153-166`).

Zero-sized elements never grow upstream: the `capacity()` of a ZST buffer is
`usize::MAX` (`:617-620`), so `ensureVecCapacityOutcome` handles `elemSize == 0`
directly up to `usize::MAX` without calling `vecGrowCap` or mutating
`self.cap`. If `vecGrowCap` is called directly with `elemSize == 0`, it caps
the result below `2^63` (`isize::MAX`) to respect `UsizeNoHighBit`'s valid
`Cap` range. -/
noncomputable def vecGrowCap (elemSize curCap minCap : Nat) : Option Nat :=
  let u64Bound := Nat.pow 2 64
  if !Nat.blt minCap u64Bound then
    none
  else if Nat.beq elemSize 0 then
    if Nat.blt minCap isizeMaxBytes then some (isizeMaxBytes - 1) else none
  else if !Nat.blt (minCap * elemSize) isizeMaxBytes then
    none
  else
    let minNonZero :=
      if Nat.beq elemSize 1 then 8
      else if Nat.ble elemSize 1024 then 4
      else 1
    let doubled := Nat.max (curCap * 2) (Nat.max minCap minNonZero)
    if Nat.blt (doubled * elemSize) isizeMaxBytes &&
        Nat.blt doubled u64Bound then
      some doubled
    else
      none

/-- Repeat byte block `bs` `n` times. -/
noncomputable def repeatBytes (n : Nat) (bs : List AllocByte) :
    List AllocByte :=
  match n with
  | 0 => []
  | k + 1 => bs ++ repeatBytes k bs

/-- Ensure `v` has capacity at least `minCap`, growing to a fresh heap
allocation and retiring any old non-empty allocation when needed. Returns
`none`, a capacity-overflow panic, when `vecGrowCap` fails.
Following Miri, a reallocation is a fresh allocation plus a copy, so pointers
into the old buffer lose their provenance. -/
noncomputable def ensureVecCapacityOutcome (m : MemoryState)
    (lay : LayoutData) (v : VecModel) (minCap : Nat) :
    Option (Except FaultKind (MemoryState × VecModel)) :=
  if !Nat.ble v.len.toNat minCap then
    some (.error .undefined)
  else if Nat.beq lay.size 0 then
    -- Upstream `RawVecInner::capacity(0)` is `usize::MAX`: ZST buffers never
    -- allocate or mutate `self.cap`, overflowing only at `2^64`.
    if !Nat.blt minCap (Nat.pow 2 64) then
      none
    else
      some (.ok (m, v))
  else if Nat.ble minCap v.cap.toNat then
    some (.ok (m, v))
  else
    match vecGrowCap lay.size v.cap.toNat minCap with
    | none => none
    | some newCap => some (
      let copyByteCount := v.len.toNat * lay.size
      let copiedRes : Except FaultKind (List AllocByte) :=
        if Nat.beq copyByteCount 0 then
          .ok []
        else
          match v.ptr.allocId with
          | none => .error .undefined
          | some oldAid =>
            readBytes m ⟨oldAid, v.ptr.offsetBytes.toNat⟩
              copyByteCount lay.alignLog2
      match copiedRes with
      | .error k => .error k
      | .ok oldBytes =>
        let retiredRes : Except FaultKind MemoryState :=
          if Nat.beq v.cap.toNat 0 then
            .ok m
          else
            retireHeapBuffer m v.ptr
        match retiredRes with
        | .error k => .error k
        | .ok m1 =>
          let (m2, newPtr) := allocHeapBuffer m1 (newCap * lay.size)
            lay.alignLog2
          let writeRes : Except FaultKind MemoryState :=
            if Nat.beq copyByteCount 0 then
              .ok m2
            else
              match newPtr.allocId with
              | none => .error .undefined
              | some newAid =>
                writeBytes m2 ⟨newAid, 0⟩ lay.alignLog2 oldBytes
          match writeRes with
          | .error k => .error k
          | .ok m3 =>
            .ok (m3, { v with
              ptr := newPtr
              cap := UInt64.ofNat newCap }))

/-- Advance pointer `p` by `elemCount` elements of size `elemSize`, checking
that the resulting byte offset fits within the live allocation (when
`p.allocId = some _`). -/
noncomputable def ptrAdvanceElem (m : MemoryState) (elemSize : Nat)
    (p : PtrVal) (elemCount : Nat) : Except FaultKind PtrVal :=
  if Nat.beq elemSize 0 then
    .ok p
  else
    ptrAddInMem m elemSize p elemCount

/-- Convert `Nat` to canonical `usize` `ScalarVal`. -/
noncomputable def usizeScalarVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 n)⟩

/-- Lift the memory result of a unit-returning `Vec` mutator into
`CoreCallOutcome`. -/
noncomputable def unitOutcomeOfExcept :
    Except FaultKind MemoryState → CoreCallOutcome
  | .ok m => .ok .unit m
  | .error k => .fault k

/-! ## Reference Read/Write Helpers for `Vec` and `Box` -/

/-- Validate and decode a `Vec<elem>` accessed through `selfPtr : &Vec<elem>`
or `&mut Vec<elem>`. -/
noncomputable def readVecFromRef (m : MemoryState) (reqMut : Bool)
    (elem : MirTy) (selfPtr : PtrVal) : Except FaultKind VecModel :=
  if !isOwnedDataTyV2 elem then
    .error .unsupported
  else
    let refMut := if reqMut then Mutability.mut else Mutability.shared
    match refValidInMem m refMut (.vec elem) (.ptr selfPtr) with
    | .error k => .error k
    | .ok () =>
      match selfPtr.allocId with
      | none => .error .undefined
      | some aid =>
        match loadIndirectV2 m (.vec elem) ⟨aid, selfPtr.offsetBytes.toNat⟩ with
        | .ok (some (.vec bufPtr cap len)) =>
          let model : VecModel := ⟨elem, bufPtr, cap, len⟩
          match vecValidInMem m reqMut model with
          | .error k => .error k
          | .ok () => .ok model
        | .ok _ => .error .undefined
        | .error k => .error k

/-- Write updated `VecModel` back through `selfPtr : &mut Vec<elem>`. -/
noncomputable def writeVecToRef (m : MemoryState) (selfPtr : PtrVal)
    (v : VecModel) : Except FaultKind MemoryState :=
  match selfPtr.allocId with
  | none => .error .undefined
  | some aid =>
    storeIndirectV2 m (.vec v.elem) ⟨aid, selfPtr.offsetBytes.toNat⟩ v.toVal

/-- Validate and decode a `Box<pointee>` accessed through `selfPtr`. -/
noncomputable def readBoxFromRef (m : MemoryState) (reqMut : Bool)
    (pointee : MirTy) (selfPtr : PtrVal) : Except FaultKind BoxModel :=
  let refMut := if reqMut then Mutability.mut else Mutability.shared
  match refValidInMem m refMut (.box pointee) (.ptr selfPtr) with
  | .error k => .error k
  | .ok () =>
    match selfPtr.allocId with
    | none => .error .undefined
    | some aid =>
      match loadIndirectV2 m (.box pointee)
          ⟨aid, selfPtr.offsetBytes.toNat⟩ with
      | .ok (some (.boxPtr boxP optLen)) =>
        let model : BoxModel := ⟨pointee, boxP, optLen⟩
        match boxValidInMem m reqMut model with
        | .error k => .error k
        | .ok () => .ok model
      | .ok _ => .error .undefined
      | .error k => .error k

/-! ## `Vec<T>` Contract Operations -/

/-- `alloc::vec::Vec::<T>::new()` (`library/alloc/src/vec/mod.rs:463-465`
and `library/alloc/src/raw_vec/mod.rs:571-575`):

> "pub const fn new() -> Self {
>     Vec { buf: RawVec::new(), len: 0 }
> }"

> "// `cap: 0` means \"unallocated\". zero-sized types are ignored."

`RawVec::new_in` sets the pointer to `NonNull::without_provenance` of the
alignment, which is `danglingAligned`. -/
noncomputable def evalVecNew (elem : MirTy) : Except FaultKind Val :=
  if !isOwnedDataTyV2 elem then
    .error .unsupported
  else
    match layoutOfTyV2 elem with
    | none => .error .unsupported
    | some lay => .ok (.vec (danglingAligned lay.alignLog2) 0 0)

/-- `alloc::vec::Vec::<T>::with_capacity(capacity: usize)`, which reaches
`RawVecInner::try_allocate_in` (`library/alloc/src/raw_vec/mod.rs:446-481`):

> "let layout = match layout_array(capacity, elem_layout) {
>     Ok(layout) => layout,
>     Err(_) => return Err(CapacityOverflow.into()),
> };
>
> // Don't allocate here because `Drop` will not deallocate when `capacity`
> is 0.
> if layout.size() == 0 {
>     return Ok(Self::new_in(alloc, elem_layout.alignment()));
> }"

(The comment line is wrapped here.) The model allocates exactly `capacity`
elements, as `try_allocate_in` does (it sets `cap` to `capacity`), and panics
(capacity overflow) when `capacity * size > isize::MAX`. When no bytes are
allocated (a zero capacity or zero-sized elements), `new_in` leaves the
capacity field `0`, so the model stores `0` too; a ZST capacity is never
observable (`vecGrowCap`). -/
noncomputable def evalVecWithCapacityOutcome (m : MemoryState) (elem : MirTy)
    (cap : UInt64) : CoreCallOutcome :=
  if !isOwnedDataTyV2 elem then
    .fault .unsupported
  else
    match layoutOfTyV2 elem with
    | none => .fault .unsupported
    | some lay =>
      let totalBytes := cap.toNat * lay.size
      if !Nat.blt totalBytes isizeMaxBytes then
        .panicked
      else if Nat.beq totalBytes 0 then
        .ok (.vec (danglingAligned lay.alignLog2) 0 0) m
      else
        let (m1, p) := allocHeapBuffer m totalBytes lay.alignLog2
        .ok (.vec p cap 0) m1

/-- `alloc::vec::Vec::<T>::len(&self) -> usize`, a read of the `len` field
(`library/alloc/src/vec/mod.rs:3060-3068`). -/
noncomputable def evalVecLen (m : MemoryState) (elem : MirTy)
    (selfPtr : PtrVal) : Except FaultKind Val :=
  match readVecFromRef m false elem selfPtr with
  | .error k => .error k
  | .ok v => .ok (usizeScalarVal v.len.toNat)

/-- `alloc::vec::Vec::<T>::push(&mut self, value: T)`, which calls `push_mut`
(`library/alloc/src/vec/mod.rs:1035-1049`):

> "let len = self.len;
> ...
> if len == self.buf.capacity() {
>     self.buf.grow_one();
> }
> unsafe {
>     let end = self.as_mut_ptr().add(len);
>     ptr::write(end, value);
>     self.len = len + 1;"

`grow_one` is `grow_amortized(cap, 1)` (`raw_vec/mod.rs:490-494`), modeled by
`ensureVecCapacityOutcome` with `minCap = len + 1`. -/
noncomputable def evalVecPushOutcome (m : MemoryState) (elem : MirTy)
    (selfPtr : PtrVal) (value : Val) : CoreCallOutcome :=
  if !checkValV2 value elem then
    .fault .unsupported
  else
    match readVecFromRef m true elem selfPtr, layoutOfTyV2 elem,
        encodeValV2 profileV2TargetEndian elem value with
    | .error k, _, _ => .fault k
    | _, none, _ => .fault .unsupported
    | _, _, .error k => .fault k
    | .ok v, some lay, .ok valBytes =>
      let newLen := v.len.toNat + 1
      match ensureVecCapacityOutcome m lay v newLen with
      | none => .panicked
      | some (.error k) => .fault k
      | some (.ok (m1, v1)) =>
        let writeRes : Except FaultKind MemoryState :=
          if Nat.beq lay.size 0 then
            .ok m1
          else
            match v1.ptr.allocId with
            | none => .error .undefined
            | some aid =>
              let off := v1.ptr.offsetBytes.toNat + v1.len.toNat * lay.size
              writeBytes m1 ⟨aid, off⟩ lay.alignLog2 valBytes
        match writeRes with
        | .error k => .fault k
        | .ok m2 =>
          unitOutcomeOfExcept
            (writeVecToRef m2 selfPtr { v1 with len := UInt64.ofNat newLen })

/-- `alloc::vec::Vec::<T>::reserve(&mut self, additional: usize)`
(`library/alloc/src/vec/mod.rs:1470-1472` and
`library/alloc/src/raw_vec/mod.rs:766-768`):

> "pub fn reserve(&mut self, additional: usize) {
>     self.buf.reserve(self.len, additional);
> }"

> "additional > self.capacity(elem_layout.size()).wrapping_sub(len)"

The model grows exactly when `len + additional > cap`; an overflowing
`len + additional` is a capacity-overflow panic. -/
noncomputable def evalVecReserveOutcome (m : MemoryState) (elem : MirTy)
    (selfPtr : PtrVal) (additional : UInt64) : CoreCallOutcome :=
  match readVecFromRef m true elem selfPtr, layoutOfTyV2 elem with
  | .error k, _ => .fault k
  | _, none => .fault .unsupported
  | .ok v, some lay =>
    let minCap := v.len.toNat + additional.toNat
    if !Nat.blt minCap (Nat.pow 2 64) then
      .panicked
    else
      match ensureVecCapacityOutcome m lay v minCap with
      | none => .panicked
      | some (.error k) => .fault k
      | some (.ok (m1, v1)) => unitOutcomeOfExcept (writeVecToRef m1 selfPtr v1)

/-- `alloc::vec::Vec::<T>::resize(&mut self, new_len: usize, value: T)`
(`library/alloc/src/vec/mod.rs:3529-3537`):

> "if new_len > len {
>     self.extend_with(new_len - len, value)
> } else {
>     self.truncate(new_len);
> }"

`extend_with` calls `self.reserve(n)` and then writes `n` copies of `value`;
`truncate` sets `len` and runs `ptr::drop_in_place` on the tail, which is a
no-op for the admitted data element types, so the tail bytes keep their
values, and it never deallocates. Only data elements (`isSupportedV2DataTy`)
are admitted: copying an owned handle's bytes would duplicate ownership of its
buffer, and truncating one would skip its drop. Capture admits the call only
for `TrivialClone` elements, whose `clone` is a copy. -/
noncomputable def evalVecResizeOutcome (m : MemoryState) (elem : MirTy)
    (selfPtr : PtrVal) (newLen : UInt64) (value : Val) : CoreCallOutcome :=
  if !isSupportedV2DataTy elem || !checkValV2 value elem then
    .fault .unsupported
  else
    match readVecFromRef m true elem selfPtr, layoutOfTyV2 elem,
        encodeValV2 profileV2TargetEndian elem value with
    | .error k, _, _ => .fault k
    | _, none, _ => .fault .unsupported
    | _, _, .error k => .fault k
    | .ok v, some lay, .ok valBytes =>
      if Nat.ble newLen.toNat v.len.toNat then
        unitOutcomeOfExcept (writeVecToRef m selfPtr { v with len := newLen })
      else
        match ensureVecCapacityOutcome m lay v newLen.toNat with
        | none => .panicked
        | some (.error k) => .fault k
        | some (.ok (m1, v1)) =>
          let addCount := newLen.toNat - v1.len.toNat
          let fillRes : Except FaultKind MemoryState :=
            if Nat.beq lay.size 0 then
              .ok m1
            else
              match v1.ptr.allocId with
              | none => .error .undefined
              | some aid =>
                let off := v1.ptr.offsetBytes.toNat + v1.len.toNat * lay.size
                writeBytes m1 ⟨aid, off⟩ lay.alignLog2
                  (repeatBytes addCount valBytes)
          match fillRes with
          | .error k => .fault k
          | .ok m2 =>
            unitOutcomeOfExcept
              (writeVecToRef m2 selfPtr { v1 with len := newLen })

/-- `alloc::vec::Vec::<T>::extend_from_slice(&mut self, other: &[T])`, which
for the modeled scalar element types reaches `append_elements`
(`library/alloc/src/vec/mod.rs:2937-2946`):

> "let count = other.len();
> self.reserve(count);
> let len = self.len();
> if count > 0 {
>     ...
> }
> self.len += count;"

where the elided lines copy `count` elements from `other` to index `len`.
As upstream does, the model reserves before it reads the source: when growth
retires a buffer that `other` points into, reading the source from the
post-reserve memory faults with `.undefined` rather than copying stale
bytes. The elided copy is `ptr::copy_nonoverlapping`, so a source that
overlaps the destination range also faults with `.undefined`. Only data
elements (`isSupportedV2DataTy`) are admitted, as for `evalVecResizeOutcome`. -/
noncomputable def evalVecExtendFromSliceOutcome (m : MemoryState)
    (elem : MirTy) (selfPtr srcPtr : PtrVal) (srcLen : UInt64) :
    CoreCallOutcome :=
  if !isSupportedV2DataTy elem then
    .fault .unsupported
  else
    match readVecFromRef m true elem selfPtr,
        heapBufValidInMem m false elem srcPtr srcLen srcLen,
        layoutOfTyV2 elem with
    | .error k, _, _ => .fault k
    | _, .error k, _ => .fault k
    | _, _, none => .fault .unsupported
    | .ok v, .ok (), some lay =>
      let newLen := v.len.toNat + srcLen.toNat
      if !Nat.blt newLen (Nat.pow 2 64) then
        .panicked
      else
        match ensureVecCapacityOutcome m lay v newLen with
        | none => .panicked
        | some (.error k) => .fault k
        | some (.ok (m1, v1)) =>
          let srcByteCount := srcLen.toNat * lay.size
          let srcBytesRes : Except FaultKind (List AllocByte) :=
            if Nat.beq srcByteCount 0 then
              .ok []
            else
              match srcPtr.allocId with
              | none => .error .undefined
              | some srcAid =>
                readBytes m1 ⟨srcAid, srcPtr.offsetBytes.toNat⟩ srcByteCount
                  lay.alignLog2
          match srcBytesRes with
          | .error k => .fault k
          | .ok srcBytes =>
            let writeRes : Except FaultKind MemoryState :=
              if Nat.beq srcByteCount 0 then
                .ok m1
              else
                match v1.ptr.allocId with
                | none => .error .undefined
                | some dstAid =>
                  let off := v1.ptr.offsetBytes.toNat + v1.len.toNat * lay.size
                  let srcOff := srcPtr.offsetBytes.toNat
                  let sameAlloc : Bool :=
                    match srcPtr.allocId with
                    | none => false
                    | some srcAid => Nat.beq srcAid dstAid
                  -- `ptr::copy_nonoverlapping` is UB on overlapping ranges.
                  if sameAlloc && Nat.blt srcOff (off + srcByteCount) &&
                      Nat.blt off (srcOff + srcByteCount) then
                    .error .undefined
                  else
                    writeBytes m1 ⟨dstAid, off⟩ lay.alignLog2 srcBytes
            match writeRes with
            | .error k => .fault k
            | .ok m2 =>
              unitOutcomeOfExcept (writeVecToRef m2 selfPtr
                { v1 with len := UInt64.ofNat newLen })

/-- `<alloc::vec::Vec<T> as Index<usize>>::index` and `IndexMut::index_mut`
(`library/alloc/src/vec/mod.rs:3866-3881`):

> "fn index(&self, index: I) -> &Self::Output {
>     Index::index(&**self, index)
> }"

which indexes the `len`-element slice; for `I = usize` that is the built-in
place `&(*slice)[self]` (`library/core/src/slice/index.rs:269-279`), guarded
by a bounds-check `Assert`. An index `idx >= len` therefore panics. -/
noncomputable def evalVecIndexOutcome (m : MemoryState) (reqMut : Mutability)
    (elem : MirTy) (selfPtr : PtrVal) (idx : UInt64) : CoreCallOutcome :=
  let isMut := Mutability.beq reqMut .mut
  match readVecFromRef m isMut elem selfPtr, layoutOfTyV2 elem with
  | .error k, _ => .fault k
  | _, none => .fault .unsupported
  | .ok v, some lay =>
    if !Nat.blt idx.toNat v.len.toNat then
      .panicked
    else
      match ptrAdvanceElem m lay.size v.ptr idx.toNat with
      | .error k => .fault k
      | .ok elemPtr =>
        match refValidInMem m reqMut elem (.ptr elemPtr) with
        | .error k => .fault k
        | .ok () => .ok (.ptr elemPtr) m

/-- `<alloc::vec::Vec<T> as Deref>::deref` and `DerefMut::deref_mut`
(`library/alloc/src/vec/mod.rs:3789-3805`), which return
`self.as_slice()` / `self.as_mut_slice()`: the slice of the first `len`
elements of the buffer. -/
noncomputable def evalVecDeref (m : MemoryState) (reqMut : Mutability)
    (elem : MirTy) (selfPtr : PtrVal) : Except FaultKind Val :=
  let isMut := Mutability.beq reqMut .mut
  match readVecFromRef m isMut elem selfPtr with
  | .error k => .error k
  | .ok v =>
    match refValidInMem m reqMut (.slice elem) (.slicePtr v.ptr v.len) with
    | .error k => .error k
    | .ok () => .ok (.slicePtr v.ptr v.len)

/-! ## `Box<[T]>` and `Box<T>` Contract Operations -/

/-- `<alloc::boxed::Box<[T]> as From<alloc::vec::Vec<T>>>::from(v)`
(`library/alloc/src/vec/mod.rs:4463-4486`), which is
`v.into_boxed_slice()` (`:1733-1740`):

> "self.shrink_to_fit();
> let me = ManuallyDrop::new(self);
> let buf = ptr::read(&me.buf);
> let len = me.len();
> buf.into_box(len).assume_init()"

`Vec::shrink_to_fit` (`:1604-1611`) calls `self.buf.shrink_to_fit(self.len)`
only `if self.capacity() > self.len`, and `RawVecInner::shrink_unchecked`
(`library/alloc/src/raw_vec/mod.rs:835-860`) returns early for an unallocated
or zero-sized buffer, deallocates when shrinking to `0`, and otherwise calls
`Allocator::shrink`:

> "// If shrinking to 0, deallocate the buffer. We don't reach this point
> // for the T::IS_ZST case since current_memory() will have returned
> // None.
> if cap == 0 {
>     unsafe { self.alloc.deallocate(ptr, layout) };"

Following Miri, a reallocation is a fresh allocation plus a copy of the `len`
initialized elements, so the old `AllocId` is retired and any pointer into the
old buffer (including its excess capacity) loses its provenance. When
`cap = len`, or for zero-sized elements, the buffer is kept unchanged. -/
noncomputable def evalBoxFromVec (m : MemoryState) (elem : MirTy)
    (ptr : PtrVal) (cap len : UInt64) : Except FaultKind (Val × MemoryState) :=
  let v : VecModel := ⟨elem, ptr, cap, len⟩
  match vecValidInMem m true v, layoutOfTyV2 elem with
  | .error k, _ => .error k
  | _, none => .error .unsupported
  | .ok (), some lay =>
    if Nat.beq lay.size 0 || Nat.beq cap.toNat len.toNat then
      .ok (.boxPtr ptr (some len), m)
    else
      let byteCount := len.toNat * lay.size
      match ptr.allocId with
      | none => .error .undefined
      | some oldAid =>
        let copiedRes : Except FaultKind (List AllocByte) :=
          if Nat.beq byteCount 0 then
            .ok []
          else
            readBytes m ⟨oldAid, ptr.offsetBytes.toNat⟩ byteCount lay.alignLog2
        match copiedRes with
        | .error k => .error k
        | .ok bytes =>
          match retireHeapBuffer m ptr with
          | .error k => .error k
          | .ok m1 =>
            if Nat.beq byteCount 0 then
              .ok (.boxPtr (danglingAligned lay.alignLog2) (some len), m1)
            else
              let (m2, newPtr) := allocHeapBuffer m1 byteCount lay.alignLog2
              match newPtr.allocId with
              | none => .error .undefined
              | some newAid =>
                match writeBytes m2 ⟨newAid, 0⟩ lay.alignLog2 bytes with
                | .error k => .error k
                | .ok m3 => .ok (.boxPtr newPtr (some len), m3)

/-- `<alloc::boxed::Box<P> as Deref>::deref` and `DerefMut::deref_mut`
(`library/alloc/src/boxed.rs:2251-2264`), which are
`&**self` / `&mut **self`: a reference to the boxed value (or slice). -/
noncomputable def evalBoxDeref (m : MemoryState) (reqMut : Mutability)
    (pointee : MirTy) (selfPtr : PtrVal) : Except FaultKind Val :=
  let isMut := Mutability.beq reqMut .mut
  match readBoxFromRef m isMut pointee selfPtr with
  | .error k => .error k
  | .ok b =>
    match b.pointee, b.len with
    | .slice _, some len =>
      let res := Val.slicePtr b.ptr len
      match refValidInMem m reqMut b.pointee res with
      | .error k => .error k
      | .ok () => .ok res
    | pt, none =>
      if isUnsizedTy pt then
        .error .unsupported
      else
        let res := Val.ptr b.ptr
        match refValidInMem m reqMut pt res with
        | .error k => .error k
        | .ok () => .ok res
    | _, _ => .error .unsupported

/-- `<alloc::boxed::Box<P> as Clone>::clone(&self)`
(`library/alloc/src/boxed.rs:2043-2049` for sized `P`, `:2077-2081` for
`P = [T]`):

> "let mut boxed = Self::new_uninit_in(self.1.clone());"

> "self.to_vec_in(alloc).into_boxed_slice()"

Both allocate a fresh buffer of exactly the boxed size (the `into_boxed_slice`
shrink is a no-op because `to_vec_in` allocates `len` elements) and copy the
boxed bytes, so the clone never shares the original's allocation. Only data
pointees and elements (`isSupportedV2DataTy`) are admitted, as for
`evalVecResizeOutcome`. -/
noncomputable def evalBoxClone (m : MemoryState) (pointee : MirTy)
    (selfPtr : PtrVal) : Except FaultKind (Val × MemoryState) :=
  match readBoxFromRef m false pointee selfPtr with
  | .error k => .error k
  | .ok b =>
    let elemAndCount : Except FaultKind (LayoutData × Nat) :=
      match b.pointee, b.len with
      | .slice elem, some len =>
        if !isSupportedV2DataTy elem then
          .error .unsupported
        else
          match layoutOfTyV2 elem with
          | none => .error .unsupported
          | some lay => .ok (lay, len.toNat)
      | pt, none =>
        if isUnsizedTy pt || !isSupportedV2DataTy pt then
          .error .unsupported
        else
          match layoutOfTyV2 pt with
          | none => .error .unsupported
          | some lay => .ok (lay, 1)
      | _, _ => .error .unsupported
    match elemAndCount with
    | .error k => .error k
    | .ok (lay, count) =>
      let totalBytes := count * lay.size
      if Nat.beq totalBytes 0 then
        .ok (.boxPtr (danglingAligned lay.alignLog2) b.len, m)
      else
        match b.ptr.allocId with
        | none => .error .undefined
        | some srcAid =>
          match readBytes m ⟨srcAid, b.ptr.offsetBytes.toNat⟩ totalBytes
              lay.alignLog2 with
          | .error k => .error k
          | .ok copiedBytes =>
            let (m1, newPtr) := allocHeapBuffer m totalBytes lay.alignLog2
            match newPtr.allocId with
            | none => .error .undefined
            | some newAid =>
              match writeBytes m1 ⟨newAid, 0⟩ lay.alignLog2 copiedBytes with
              | .error k => .error k
              | .ok m2 => .ok (.boxPtr newPtr b.len, m2)

/-- `alloc::boxed::Box::<T>::new(x: T)` (`library/alloc/src/boxed.rs:284-291`):

> "let ptr = box_new_uninit(<T as SizedTypeProperties>::LAYOUT) as *mut T;
> ...
> unsafe { core::intrinsics::write_via_move(ptr, x) };"

`box_new_uninit` (`:247-252`) calls `Global.allocate(layout)`, which for a
zero-sized `T` returns a dangling pointer without allocating, and calls
`handle_alloc_error` on failure, which is not modeled. -/
noncomputable def evalBoxNew (m : MemoryState) (pointee : MirTy)
    (value : Val) : Except FaultKind (Val × MemoryState) :=
  if isUnsizedTy pointee || !isOwnedDataTyV2 pointee ||
      !checkValV2 value pointee then
    .error .unsupported
  else
    match layoutOfTyV2 pointee,
        encodeValV2 profileV2TargetEndian pointee value with
    | none, _ => .error .unsupported
    | _, .error k => .error k
    | some lay, .ok valBytes =>
      if Nat.beq lay.size 0 then
        .ok (.boxPtr (danglingAligned lay.alignLog2) none, m)
      else
        let (m1, newPtr) := allocHeapBuffer m lay.size lay.alignLog2
        match newPtr.allocId with
        | none => .error .undefined
        | some newAid =>
          match writeBytes m1 ⟨newAid, 0⟩ lay.alignLog2 valBytes with
          | .error k => .error k
          | .ok m2 => .ok (.boxPtr newPtr none, m2)

/-! ## Drop Glue

After drop elaboration, a `Drop` terminator on a type with drop glue runs that
glue (`compiler/rustc_middle/src/mir/syntax.rs:744-746`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "After drop elaboration: `Drop` terminators are a complete nop for types
> that have no drop glue. For other types, `Drop` terminators behave exactly
> like a call to `core::mem::drop_glue` with a reference to the given place."

The Reference (`src/destructors.md:8-15`, `rust-lang/reference`
`ad35aca481751a06afeb23820a672b0f3b11a476`) gives the structure of that glue:

> "The destructor of a type `T` consists of:
>
> 1. If `T: Drop`, calling
> [`<T as core::ops::Drop>::drop`](core::ops::Drop::drop)
> 2. Recursively running the destructor of all of its fields.
>     * The fields of a [struct] are dropped in declaration order.
>     * The fields of the active [enum variant] are dropped in declaration
> order.
>     * The fields of a [tuple] are dropped in order.
>     * The elements of an [array] or owned [slice] are dropped from the first
> element to the last."

(Three lines are wrapped here. The list continues with closures, trait
objects, and other types.) The only `Drop` impls the model admits are those of
`Vec` and `Box`, which `dropVecV2` and `dropBoxV2` model. Capture refuses every
other type with a `Drop` impl anywhere in it. -/

mutual
  /-- Whether a value of type `ty` has drop glue in the model. This mirrors
  `needs_drop_components` (`compiler/rustc_middle/src/ty/util.rs:1498-1558`,
  `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`) for the types
  the model represents:

  > "ty::Pat(ty, _) | ty::Slice(ty) => needs_drop_components_with_async(tcx,
  > ty, asyncness),
  > ty::Array(elem_ty, size) => {
  > ...
  >             // Arrays of size zero don't need drop, even if their element
  >             // type does.
  >             Some(0) => Ok(SmallVec::new()),
  > ...
  > // If any field needs drop, then the whole tuple does."

  (Dedented by eight spaces; the first line is wrapped here.) Scalars, `char`,
  `!`, `str`, references, and raw pointers have none. `Vec` and `Box` have
  `Drop` impls and always have drop glue. Structs and `Option` have it exactly
  when a field or the payload does, because capture refuses ADTs with any other
  `Drop` impl. Fieldless enums have none for the same reason. A recursive
  struct (`.recAdt`) and its `.recSelf` occurrences conservatively have drop
  glue, which `dropGlueV2` does not run (it faults with `.unsupported`), so a
  recursive value is never dropped as though it owned nothing. `rustc-capture`
  checks this predicate against `rustc`'s `Ty::needs_drop` for every admitted
  `Drop` terminator and refuses on disagreement. `.unsupported` conservatively
  has drop glue. -/
  noncomputable def tyNeedsDropV2 : MirTy → Bool
    | .vec _ | .box _ | .unsupported => true
    | .recAdt _ _ | .recSelf _ => true
    | .tuple fs => tyNeedsDropV2List fs
    | .struct_ _ fs => tyNeedsDropV2List fs
    | .array elem n => !Nat.beq n 0 && tyNeedsDropV2 elem
    | .slice elem | .option elem | .rangeTo elem | .rangeFrom elem
    | .range elem => tyNeedsDropV2 elem
    | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _
    | .str | .ref _ _ | .rawPtr _ _ => false

  noncomputable def tyNeedsDropV2List : List MirTy → Bool
    | [] => false
    | t :: ts => tyNeedsDropV2 t || tyNeedsDropV2List ts
end

/-- Run `glue` on `count` consecutive values of type `elem` stored in
allocation `aid` from byte offset `off` with stride `size`, first to last, as
`drop_in_place` on an owned slice does (`dropGlueV2`). A missing or
uninitialized element faults. -/
noncomputable def dropStoredElemsV2
    (glue : MemoryState → Val → Except FaultKind MemoryState) (elem : MirTy)
    (aid : AllocId) (size : Nat) (m : MemoryState) :
    Nat → Nat → Except FaultKind MemoryState
  | 0, _ => .ok m
  | n + 1, off =>
    match loadIndirectV2 m elem ⟨aid, off⟩ with
    | .error k => .error k
    | .ok none => .error .undefined
    | .ok (some v) =>
      match glue m v with
      | .error k => .error k
      | .ok m1 => dropStoredElemsV2 glue elem aid size m1 n (off + size)

/-- Run `glue` on each value of `vs` in order (`dropGlueV2` on array
elements). -/
noncomputable def dropValsV2
    (glue : MemoryState → Val → Except FaultKind MemoryState)
    (m : MemoryState) : List Val → Except FaultKind MemoryState
  | [] => .ok m
  | v :: vs =>
    match glue m v with
    | .error k => .error k
    | .ok m1 => dropValsV2 glue m1 vs

/-- Drop the `count` elements of type `elem` of an owned heap buffer at `ptr`
with element layout `lay`, using `glue` for each element, unless `elem` has no
drop glue or `count` is `0`. Zero-sized elements with drop glue fault with
`.unsupported` (a zero-sized type has drop glue only through a `Drop` impl,
which capture refuses). -/
noncomputable def dropOwnedElemsV2
    (glue : MemoryState → Val → Except FaultKind MemoryState) (m : MemoryState)
    (elem : MirTy) (lay : LayoutData) (ptr : PtrVal) (count : Nat) :
    Except FaultKind MemoryState :=
  if !tyNeedsDropV2 elem || Nat.beq count 0 then
    .ok m
  else if Nat.beq lay.size 0 then
    .error .unsupported
  else
    match ptr.allocId with
    | none => .error .undefined
    | some aid =>
      dropStoredElemsV2 glue elem aid lay.size m count ptr.offsetBytes.toNat

/-- Drop glue of an owned `Vec<elem>` handle `(ptr, cap, len)`: drop the `len`
elements with `glue`, then free the buffer
(`library/alloc/src/vec/mod.rs:4286-4296`):

> "unsafe impl<#[may_dangle] T, A: Allocator> Drop for Vec<T, A> {
>     fn drop(&mut self) {
>         unsafe {
> ...
>             ptr::drop_in_place(ptr::slice_from_raw_parts_mut(
> self.as_mut_ptr(), self.len))
>         }
>         // RawVec handles deallocation
>     }
> }"

(Three comment lines are elided and the call is wrapped here.) The buffer
field's `RawVec` then deallocates through `RawVecInner::deallocate`, which frees
only what `current_memory` returns
(`library/alloc/src/raw_vec/mod.rs:420-426,633-647,872-879`):

> "const unsafe fn current_memory(&self, elem_layout: Layout) ->
> Option<(NonNull<u8>, Layout)> {
>     if elem_layout.size() == 0 || self.cap.as_inner() == 0 {
>         None"

(Dedented by four spaces; the signature is wrapped here.) So the model frees
the buffer exactly when the element size and the capacity are both nonzero,
after which every pointer into it dangles. -/
noncomputable def dropVecV2
    (glue : MemoryState → Val → Except FaultKind MemoryState) (m : MemoryState)
    (elem : MirTy) (ptr : PtrVal) (cap len : UInt64) :
    Except FaultKind MemoryState :=
  match vecValidInMem m true ⟨elem, ptr, cap, len⟩, layoutOfTyV2 elem with
  | .error k, _ => .error k
  | _, none => .error .unsupported
  | .ok (), some lay =>
    match dropOwnedElemsV2 glue m elem lay ptr len.toNat with
    | .error k => .error k
    | .ok m1 =>
      if Nat.beq lay.size 0 || Nat.beq cap.toNat 0 then
        .ok m1
      else
        match ptr.allocId with
        | none => .error .undefined
        | some _ => retireHeapBuffer m1 ptr

/-- Drop glue of an owned `Box<pointee>` handle `(ptr, optLen)`: drop the
pointee (each element, for `Box<[T]>`) with `glue`, then free its allocation
unless it is zero-sized (`library/alloc/src/boxed.rs:1950-1961`):

> "fn drop(&mut self) {
>     // the T in the Box is dropped by the compiler before the destructor is
> run
>
>     let ptr = self.0;
>
>     unsafe {
>         let layout = Layout::for_value_raw(ptr.as_ptr());
>         if layout.size() != 0 {
>             self.1.deallocate(From::from(ptr.cast()), layout);
>         }
>     }
> }"

(Dedented by four spaces; one comment line is wrapped here.) For `Box<[T]>`
the size is `len` times the element size. -/
noncomputable def dropBoxV2
    (glue : MemoryState → Val → Except FaultKind MemoryState) (m : MemoryState)
    (pointee : MirTy) (ptr : PtrVal) (optLen : Option UInt64) :
    Except FaultKind MemoryState :=
  let elemTy : MirTy :=
    match pointee with
    | .slice elem => elem
    | pt => pt
  let count : Nat :=
    match optLen with
    | some n => n.toNat
    | none => 1
  match boxValidInMem m true ⟨pointee, ptr, optLen⟩, layoutOfTyV2 elemTy with
  | .error k, _ => .error k
  | _, none => .error .unsupported
  | .ok (), some lay =>
    match dropOwnedElemsV2 glue m elemTy lay ptr count with
    | .error k => .error k
    | .ok m1 =>
      if Nat.beq (count * lay.size) 0 then
        .ok m1
      else
        match ptr.allocId with
        | none => .error .undefined
        | some _ => retireHeapBuffer m1 ptr

mutual
  /-- Run the drop glue of value `v : ty` against `m`:
  - `Vec` and `Box` handles drop their elements or pointee and then free their
    heap allocation (`dropVecV2`, `dropBoxV2`);
  - tuples and structs (whose values are `.tuple` field lists) drop their
    fields in order, and arrays their elements from first to last;
  - an `Option` drops its payload when it is `Some` and is a no-op when it
    is `None`, as the compiler-generated glue of an enum without a `Drop`
    impl drops the fields of the active variant (`Option` values carry their
    variant, so no discriminant needs to be read);
  - a type without drop glue is a no-op.

  A value whose shape does not match a type with drop glue, and
  `.unsupported`, fault with `.unsupported`.

  The recursion is structural on `ty`: element and pointee glue recurse on the
  `elem`/`pointee` subterm through the `glue` argument of the helpers above.
  Which of these types can reach a `Drop` terminator is decided by the local
  type fragment (`isSupportedV2LocalTy`), not here. -/
  noncomputable def dropGlueV2 (m : MemoryState) :
      MirTy → Val → Except FaultKind MemoryState
    | .vec elem, .vec ptr cap len =>
      dropVecV2 (fun m' v' => dropGlueV2 m' elem v') m elem ptr cap len
    | .box (.slice elem), .boxPtr ptr optLen =>
      dropBoxV2 (fun m' v' => dropGlueV2 m' elem v') m (.slice elem) ptr optLen
    | .box pointee, .boxPtr ptr optLen =>
      dropBoxV2 (fun m' v' => dropGlueV2 m' pointee v') m pointee ptr optLen
    | .tuple ts, .tuple vs => dropGlueFieldsV2 m ts vs
    | .struct_ _ ts, .tuple vs => dropGlueFieldsV2 m ts vs
    | .option _, .optionVal none => .ok m
    | .option inner, .optionVal (some v) => dropGlueV2 m inner v
    | .array elem n, .array vs =>
      if !tyNeedsDropV2 (.array elem n) then
        .ok m
      else if !Nat.beq vs.length n then
        .error .unsupported
      else
        dropValsV2 (fun m' v' => dropGlueV2 m' elem v') m vs
    | ty, _ => if tyNeedsDropV2 ty then .error .unsupported else .ok m

  /-- Drop the fields `vs : ts` in order (`dropGlueV2`). A length mismatch
  faults with `.unsupported`. -/
  noncomputable def dropGlueFieldsV2 (m : MemoryState) :
      List MirTy → List Val → Except FaultKind MemoryState
    | [], [] => .ok m
    | t :: ts, v :: vs =>
      match dropGlueV2 m t v with
      | .error k => .error k
      | .ok m1 => dropGlueFieldsV2 m1 ts vs
    | _, _ => .error .unsupported
end

/-! ## `CoreCallOp` Dispatch Entrypoint -/

/-- Execute an allocation `CoreCallOp` without a modeled panic path in `m`,
returning `none` when `op` is not such an operation. -/
noncomputable def execAllocCoreCallInfallible (m : MemoryState)
    (op : CoreCallOp) (args : List (MirTy × Val)) (dstTy : MirTy) :
    Option (Except FaultKind (Val × MemoryState)) :=
  match op, args with
  | .vecNew elem, [] =>
    if !MirTy.beq dstTy (.vec elem) then
      some (.error .unsupported)
    else
      some (match evalVecNew elem with
        | .error k => .error k
        | .ok v => .ok (v, m))
  | .vecNew _, _ => some (.error .unsupported)
  | .vecLen, [(.ref _ (.vec elem), .ptr selfPtr)] =>
    if !MirTy.beq dstTy (.int .isize false) then
      some (.error .unsupported)
    else
      some (match evalVecLen m elem selfPtr with
        | .error k => .error k
        | .ok v => .ok (v, m))
  | .vecLen, _ => some (.error .unsupported)
  | .vecDeref, [(.ref _ (.vec elem), .ptr selfPtr)] =>
    if !MirTy.beq dstTy (.ref .shared (.slice elem)) then
      some (.error .unsupported)
    else
      some (match evalVecDeref m .shared elem selfPtr with
        | .error k => .error k
        | .ok v => .ok (v, m))
  | .vecDeref, _ => some (.error .unsupported)
  | .vecDerefMut, [(.ref .mut (.vec elem), .ptr selfPtr)] =>
    if !MirTy.beq dstTy (.ref .mut (.slice elem)) then
      some (.error .unsupported)
    else
      some (match evalVecDeref m .mut elem selfPtr with
        | .error k => .error k
        | .ok v => .ok (v, m))
  | .vecDerefMut, _ => some (.error .unsupported)
  | .boxFromVec, [(.vec elem, .vec ptr cap len)] =>
    if !MirTy.beq dstTy (.box (.slice elem)) then
      some (.error .unsupported)
    else
      some (evalBoxFromVec m elem ptr cap len)
  | .boxFromVec, _ => some (.error .unsupported)
  | .boxDeref, [(.ref _ (.box pointee), .ptr selfPtr)] =>
    if !MirTy.beq dstTy (.ref .shared pointee) then
      some (.error .unsupported)
    else
      some (match evalBoxDeref m .shared pointee selfPtr with
        | .error k => .error k
        | .ok v => .ok (v, m))
  | .boxDeref, _ => some (.error .unsupported)
  | .boxDerefMut, [(.ref .mut (.box pointee), .ptr selfPtr)] =>
    if !MirTy.beq dstTy (.ref .mut pointee) then
      some (.error .unsupported)
    else
      some (match evalBoxDeref m .mut pointee selfPtr with
        | .error k => .error k
        | .ok v => .ok (v, m))
  | .boxDerefMut, _ => some (.error .unsupported)
  | .boxClone, [(.ref _ (.box pointee), .ptr selfPtr)] =>
    if !MirTy.beq dstTy (.box pointee) then
      some (.error .unsupported)
    else
      some (evalBoxClone m pointee selfPtr)
  | .boxClone, _ => some (.error .unsupported)
  | .boxNew pointee, [(valTy, val)] =>
    if !MirTy.beq valTy pointee || !MirTy.beq dstTy (.box pointee) then
      some (.error .unsupported)
    else
      some (evalBoxNew m pointee val)
  | .boxNew _, _ => some (.error .unsupported)
  | _, _ => none

/-- Execute an allocation `CoreCallOp` in `m`, returning `none` when `op` is
not an allocation contract operation (so `Step.lean` falls back to
`execCoreCallWithMemOutcome`). Safe unconditional panics (`Vec` index out of
bounds and capacity overflow) return `some .panicked`. -/
noncomputable def execAllocCoreCallOutcome (m : MemoryState) (op : CoreCallOp)
    (args : List (MirTy × Val)) (dstTy : MirTy) : Option CoreCallOutcome :=
  match op, args with
  | .vecWithCapacity elem, [(.int .isize false, .scalar capSv)] =>
    if !MirTy.beq dstTy (.vec elem) then
      some (.fault .unsupported)
    else
      some (evalVecWithCapacityOutcome m elem (UInt64.ofNat capSv.bits.toNat))
  | .vecWithCapacity _, _ => some (.fault .unsupported)
  | .vecPush, [(.ref .mut (.vec elem), .ptr selfPtr), (valTy, val)] =>
    if !MirTy.beq dstTy .unit || !MirTy.beq valTy elem then
      some (.fault .unsupported)
    else
      some (evalVecPushOutcome m elem selfPtr val)
  | .vecPush, _ => some (.fault .unsupported)
  | .vecResize,
      [(.ref .mut (.vec elem), .ptr selfPtr),
       (.int .isize false, .scalar lenSv),
       (valTy, val)] =>
    if !MirTy.beq dstTy .unit || !MirTy.beq valTy elem then
      some (.fault .unsupported)
    else
      some (evalVecResizeOutcome m elem selfPtr
        (UInt64.ofNat lenSv.bits.toNat) val)
  | .vecResize, _ => some (.fault .unsupported)
  | .vecExtendFromSlice,
      [(.ref .mut (.vec elem), .ptr selfPtr),
       (.ref _ (.slice sliceElem), .slicePtr srcPtr srcLen)] =>
    if !MirTy.beq dstTy .unit || !MirTy.beq sliceElem elem then
      some (.fault .unsupported)
    else
      some (evalVecExtendFromSliceOutcome m elem selfPtr srcPtr srcLen)
  | .vecExtendFromSlice, _ => some (.fault .unsupported)
  | .vecIndex,
      [(.ref inMut (.vec elem), .ptr selfPtr),
       (.int .isize false, .scalar idxSv)] =>
    if !MirTy.beq dstTy (.ref .shared elem) then
      some (.fault .unsupported)
    else
      let _ := inMut
      some (evalVecIndexOutcome m .shared elem selfPtr
        (UInt64.ofNat idxSv.bits.toNat))
  | .vecIndex, _ => some (.fault .unsupported)
  | .vecIndexMut,
      [(.ref .mut (.vec elem), .ptr selfPtr),
       (.int .isize false, .scalar idxSv)] =>
    if !MirTy.beq dstTy (.ref .mut elem) then
      some (.fault .unsupported)
    else
      some (evalVecIndexOutcome m .mut elem selfPtr
        (UInt64.ofNat idxSv.bits.toNat))
  | .vecIndexMut, _ => some (.fault .unsupported)
  | .vecReserve,
      [(.ref .mut (.vec elem), .ptr selfPtr),
       (.int .isize false, .scalar addSv)] =>
    if !MirTy.beq dstTy .unit then
      some (.fault .unsupported)
    else
      some (evalVecReserveOutcome m elem selfPtr
        (UInt64.ofNat addSv.bits.toNat))
  | .vecReserve, _ => some (.fault .unsupported)
  | _, _ =>
    match execAllocCoreCallInfallible m op args dstTy with
    | some res => some (CoreCallOutcome.ofExcept res)
    | none => none

end Trusted.MirSemantics

end
