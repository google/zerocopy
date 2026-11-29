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
public import Init.Data.List.Basic
public import Trusted.Framework
public import Trusted.CppAst
public import Trusted.CppSemantics
public import Anneal.CppEquiv

public section

namespace Anneal.CppEquivCanaries

open Trusted.Framework Trusted.CppAst Trusted.CppSemantics Anneal.CppEquiv

/-!
# Rung-0 C11 Execution Canaries (`Anneal.CppEquivCanaries`)

Decoupled Pass-1 execution canaries checking bounded runs of small programs
through `initCppState` and `evalStep`. Kept in a `*Canaries*` module so
concrete test programs stay excluded from `theory/bundle-manifest.json` while
remaining audited by `scan_lean_tree`.
-/

/-- Canary policy: LP64, little-endian, no strict aliasing, ISO overflow. -/
@[expose] def cnPolicy : CppLangPolicy :=
  { pointerWidthBits := 64, charIsSigned := true, strictAliasing := false,
    signedOverflow := .isoUB, exceptionsOff := true,
    littleEndian := true }

/-- `int32_t`. -/
@[expose] def cnI32 : CppTy := .int .w32 .signed false

/-- `int32_t *`. -/
@[expose] def cnPI32 : CppTy := .ptr cnI32 false false false

/-- `uint64_t`, used for array indices. -/
@[expose] def cnU64 : CppTy := .int .w64 .unsigned false

/-- The whole-local place `_i`. -/
@[expose] def cnL (i : Nat) : CppPlace := { base := i, projs := [] }

/-- Read whole local `_i` at type `ty`. -/
@[expose] def cnR (i : Nat) (ty : CppTy) : CppExpr := .readPlace (cnL i) ty

/-- An `int32_t` constant. -/
@[expose] def cnC (v : Int) : CppExpr := .constInt .w32 .signed false v

/-- A one-block, zero-parameter-or-more C function returning `ret`. -/
@[expose] def cnBody (params : List CppTy) (ret : CppTy)
    (locals : List CppLocalDecl) (stmts : List CppStmt) : CppBody :=
  { identity := "f", isExternal := false,
    sig := { abi := .c, params := params, ret := ret },
    locals := locals, blocks := [{ stmts := stmts, term := .ret }],
    entryBlock := 0 }

/-- A single-function program. -/
@[expose] def cnProg (policy : CppLangPolicy) (records : List CppRecordDef)
    (b : CppBody) : CppProgram :=
  { policy := policy, isPartial := false, records := records, bodies := [b],
    entryDefId := 0 }

/-- `int32_t f(int32_t x) { return x + 1; }` -/
@[expose] def cnIncBody : CppBody :=
  cnBody [cnI32] cnI32 [{ ty := cnI32, isParam := false, isConst := false },
    { ty := cnI32, isParam := true, isConst := false }]
    [.assign (cnL 0) cnI32 (.binary .add cnI32 (cnR 1 cnI32) (cnC 1))]

/-- `INT32_MAX + 1` is undefined under ISO overflow rules. -/
theorem canary_isoUB_overflow :
    cppRun (cnProg cnPolicy [] cnIncBody)
      { args := [.int .w32 .signed 2147483647] } 4 = .fault .undefined := rfl

/-- `INT32_MAX + 1` wraps to `INT32_MIN` under `-fwrapv`. -/
theorem canary_wrapv_wraps :
    ∃ m, cppRun (cnProg { cnPolicy with signedOverflow := .wrapv } []
        cnIncBody)
      { args := [.int .w32 .signed 2147483647] } 4 =
      .done (.returned { ret := .int .w32 .signed 2147483648, mem := m }) :=
  ⟨_, rfl⟩

/-- `int32_t *p; { int32_t x = 1; p = &x; } return *p;` reads through a
dangling pointer. -/
theorem canary_dangling_read :
    cppRun (cnProg cnPolicy []
        (cnBody [] cnI32
          [{ ty := cnI32, isParam := false,
             isConst := false }, { ty := cnI32, isParam := false,
                                   isConst := false },
           { ty := cnPI32, isParam := false, isConst := false }]
          [.storageLive 1, .assign (cnL 1) cnI32 (cnC 1),
           .assign (cnL 2) cnPI32 (.addrOf (cnL 1) cnPI32), .storageDead 1,
           .assign (cnL 0) cnI32 (.readPlace { base := 2, projs := [.deref] }
             cnI32)]))
      { args := [] } 8 = .fault .undefined := rfl

/-- Control for `canary_dangling_read`: while `x` is live, `*p` reads it. -/
theorem canary_live_read :
    ∃ m, cppRun (cnProg cnPolicy []
        (cnBody [] cnI32
          [{ ty := cnI32, isParam := false,
             isConst := false }, { ty := cnI32, isParam := false,
                                   isConst := false },
           { ty := cnPI32, isParam := false, isConst := false }]
          [.storageLive 1, .assign (cnL 1) cnI32 (cnC 1),
           .assign (cnL 2) cnPI32 (.addrOf (cnL 1) cnPI32),
           .assign (cnL 0) cnI32 (.readPlace { base := 2, projs := [.deref] }
             cnI32)]))
      { args := [] } 8 =
      .done (.returned { ret := .int .w32 .signed 1, mem := m }) := ⟨_, rfl⟩

/-- `struct __attribute__((packed)) P { uint8_t a; int32_t b; }`. -/
@[expose] def cnPacked : CppRecordDef :=
  { recordId := "P", isUnion := false, sizeBytes := 5, alignBytes := 1,
    fields := [{ name := "a", offsetBits := 0, bitWidth := none,
                 ty := .int .w8 .unsigned false, isConst := false },
               { name := "b", offsetBits := 8, bitWidth := none,
                 ty := cnI32, isConst := false }] }

/-- `struct P s; s.b = 7; return s.b;` reads a member of a packed record at
the record's alignment. -/
theorem canary_packed_member :
    ∃ m, cppRun (cnProg cnPolicy [cnPacked]
        (cnBody [] cnI32
          [{ ty := cnI32, isParam := false, isConst := false },
           { ty := .record "P", isParam := false, isConst := false }]
          [.assign { base := 1, projs := [.field "P" 1 cnI32] } cnI32 (cnC 7),
           .assign (cnL 0) cnI32
             (.readPlace { base := 1, projs := [.field "P" 1 cnI32] } cnI32)]))
      { args := [] } 4 =
      .done (.returned { ret := .int .w32 .signed 7, mem := m }) := ⟨_, rfl⟩

/-- Control for `canary_packed_member`: without packing, the member at byte
offset 1 is misaligned. -/
theorem canary_unpacked_misaligned :
    cppRun (cnProg cnPolicy [{ cnPacked with sizeBytes := 8, alignBytes := 4 }]
        (cnBody [] cnI32
          [{ ty := cnI32, isParam := false, isConst := false },
           { ty := .record "P", isParam := false, isConst := false }]
          [.assign { base := 1, projs := [.field "P" 1 cnI32] } cnI32 (cnC 7)]))
      { args := [] } 4 = .fault .undefined := rfl

/-- `struct Pd { uint8_t a; int32_t b; }`, with three padding bytes. -/
@[expose] def cnPadded : CppRecordDef :=
  { recordId := "Pd", isUnion := false, sizeBytes := 8, alignBytes := 4,
    fields := [{ name := "a", offsetBits := 0, bitWidth := none,
                 ty := .int .w8 .unsigned false, isConst := false },
               { name := "b", offsetBits := 32, bitWidth := none,
                 ty := cnI32, isConst := false }] }

/-- `struct Pd s = {}; s.b = 42; return s.b;` zero-initializes a padded
record and accesses a member. -/
theorem canary_zeroInit_padded :
    ∃ m, cppRun (cnProg cnPolicy [cnPadded]
        (cnBody [] cnI32
          [{ ty := cnI32, isParam := false, isConst := false },
           { ty := .record "Pd", isParam := false, isConst := false }]
          [.zeroInit (cnL 1) (.record "Pd"),
           .assign { base := 1, projs := [.field "Pd" 1 cnI32] } cnI32 (cnC 42),
           .assign (cnL 0) cnI32
             (.readPlace { base := 1, projs := [.field "Pd" 1 cnI32] } cnI32)]))
      { args := [] } 6 =
      .done (.returned { ret := .int .w32 .signed 42, mem := m }) := ⟨_, rfl⟩

/-- `struct Pd s = {}, t; t = s;` copies a padded record by value. -/
theorem canary_padded_copy_unsupported :
    cppRun (cnProg cnPolicy [cnPadded]
        (cnBody [] .void
          [{ ty := .void, isParam := false, isConst := false },
           { ty := .record "Pd", isParam := false, isConst := false },
           { ty := .record "Pd", isParam := false, isConst := false }]
          [.zeroInit (cnL 1) (.record "Pd"),
           .assign (cnL 2) (.record "Pd") (cnR 1 (.record "Pd"))]))
      { args := [] } 6 = .fault .unsupported := rfl

/-- `std::bit_cast<uint8_t>(true)`: `bool` has padding bits. -/
theorem canary_bitCast_bool_unsupported :
    cppRun (cnProg cnPolicy []
        (cnBody [] (.int .w8 .unsigned false)
          [{ ty := .int .w8 .unsigned false, isParam := false,
             isConst := false }]
          [.assign (cnL 0) (.int .w8 .unsigned false)
            (.bitCast .bool (.int .w8 .unsigned false) (.constBool true))]))
      { args := [] } 4 = .fault .unsupported := rfl

/-- `struct BB { bool b : 8; }`: a `bool` bit-field has padding bits. -/
theorem canary_bool_bitfield_padded :
    tyHasNoPadding cnPolicy
      [{ recordId := "BB", isUnion := false, sizeBytes := 1, alignBytes := 1,
         fields := [{ name := "b", offsetBits := 0, bitWidth := some 8,
                      ty := .bool, isConst := false }] }]
      false 16 (.record "BB") = false := rfl

/-- `const int32_t x = 1; *(int32_t *)&x = 2;` modifies a `const` object. -/
theorem canary_const_write :
    cppRun (cnProg cnPolicy []
        (cnBody [] .void
          [{ ty := .void, isParam := false, isConst := false },
           { ty := cnI32, isParam := false, isConst := true },
           { ty := cnPI32, isParam := false, isConst := false }]
          [.assign (cnL 1) cnI32 (cnC 1),
           .assign (cnL 2) cnPI32 (.addrOf (cnL 1) cnPI32),
           .assign { base := 2, projs := [.deref] } cnI32 (cnC 2)]))
      { args := [] } 6 = .fault .undefined := rfl

/-- Control for `canary_const_write`: the same store to a non-`const` local
succeeds. -/
theorem canary_nonconst_write :
    ∃ m, cppRun (cnProg cnPolicy []
        (cnBody [] .void
          [{ ty := .void, isParam := false, isConst := false },
           { ty := cnI32, isParam := false, isConst := false },
           { ty := cnPI32, isParam := false, isConst := false }]
          [.assign (cnL 1) cnI32 (cnC 1),
           .assign (cnL 2) cnPI32 (.addrOf (cnL 1) cnPI32),
           .assign { base := 2, projs := [.deref] } cnI32 (cnC 2)]))
      { args := [] } 6 = .done (.returned { ret := .void, mem := m }) :=
  ⟨_, rfl⟩

/-- `struct W { int32_t a, b; }`, padding-free. -/
@[expose] def cnW : CppRecordDef :=
  { recordId := "W", isUnion := false, sizeBytes := 8, alignBytes := 4,
    fields := [{ name := "a", offsetBits := 0, bitWidth := none, ty := cnI32,
                 isConst := false },
               { name := "b", offsetBits := 32, bitWidth := none,
                 ty := cnI32, isConst := false }] }

/-- `struct W *`. -/
@[expose] def cnPW : CppTy := .ptr (.record "W") false false false

/-- `int32_t buf[3] = {};`, then `struct W *p = (struct W *)&buf[0];`,
`struct W *q = (struct W *)&buf[1];`, and `*p = *q;` assigns between
partially overlapping objects. -/
theorem canary_overlap_copy :
    cppRun (cnProg cnPolicy [cnW]
        (cnBody [] .void
          [{ ty := .void, isParam := false, isConst := false },
           { ty := .array cnI32 3, isParam := false, isConst := false },
           { ty := cnPW, isParam := false,
             isConst := false }, { ty := cnPW, isParam := false,
                                   isConst := false },
           { ty := cnU64, isParam := false,
             isConst := false }, { ty := cnU64, isParam := false,
                                   isConst := false }]
          [.zeroInit (cnL 1) (.array cnI32 3),
           .assign (cnL 4) cnU64 (.constInt .w64 .unsigned false 0),
           .assign (cnL 5) cnU64 (.constInt .w64 .unsigned false 1),
           .assign (cnL 2) cnPW (.ptrCast cnPW
             (.addrOf { base := 1, projs := [.index cnI32 4] } cnPI32)),
           .assign (cnL 3) cnPW (.ptrCast cnPW
             (.addrOf { base := 1, projs := [.index cnI32 5] } cnPI32)),
           .assign { base := 2, projs := [.deref] } (.record "W")
             (.readPlace { base := 3, projs := [.deref] } (.record "W"))]))
      { args := [] } 10 = .fault .undefined := rfl

/-- Control for `canary_overlap_copy`: copying between disjoint halves of a
four-element buffer succeeds. -/
theorem canary_disjoint_copy :
    ∃ m, cppRun (cnProg cnPolicy [cnW]
        (cnBody [] .void
          [{ ty := .void, isParam := false, isConst := false },
           { ty := .array cnI32 4, isParam := false, isConst := false },
           { ty := cnPW, isParam := false,
             isConst := false }, { ty := cnPW, isParam := false,
                                   isConst := false },
           { ty := cnU64, isParam := false,
             isConst := false }, { ty := cnU64, isParam := false,
                                   isConst := false }]
          [.zeroInit (cnL 1) (.array cnI32 4),
           .assign (cnL 4) cnU64 (.constInt .w64 .unsigned false 0),
           .assign (cnL 5) cnU64 (.constInt .w64 .unsigned false 2),
           .assign (cnL 2) cnPW (.ptrCast cnPW
             (.addrOf { base := 1, projs := [.index cnI32 4] } cnPI32)),
           .assign (cnL 3) cnPW (.ptrCast cnPW
             (.addrOf { base := 1, projs := [.index cnI32 5] } cnPI32)),
           .assign { base := 2, projs := [.deref] } (.record "W")
             (.readPlace { base := 3, projs := [.deref] } (.record "W"))]))
      { args := [] } 10 = .done (.returned { ret := .void, mem := m }) :=
  ⟨_, rfl⟩

/-- `struct TA { int32_t a[2]; int32_t b[2]; }`. -/
@[expose] def cnTA : CppRecordDef :=
  { recordId := "TA", isUnion := false, sizeBytes := 16, alignBytes := 4,
    fields := [{ name := "a", offsetBits := 0, bitWidth := none,
                 ty := .array cnI32 2, isConst := false },
               { name := "b", offsetBits := 64, bitWidth := none,
                 ty := .array cnI32 2, isConst := false }] }

/-- `struct TA s = {}; int32_t *p = &s.a[0]; return p[3];` indexes past the
end of the member array `a`, though still inside `s`. -/
theorem canary_subobject_oob :
    cppRun (cnProg cnPolicy [cnTA]
        (cnBody [] cnI32
          [{ ty := cnI32, isParam := false, isConst := false },
           { ty := .record "TA", isParam := false, isConst := false },
           { ty := cnPI32, isParam := false, isConst := false },
           { ty := cnU64, isParam := false,
             isConst := false }, { ty := cnU64, isParam := false,
                                   isConst := false }]
          [.zeroInit (cnL 1) (.record "TA"),
           .assign (cnL 3) cnU64 (.constInt .w64 .unsigned false 0),
           .assign (cnL 4) cnU64 (.constInt .w64 .unsigned false 3),
           .assign (cnL 2) cnPI32
             (.addrOf { base := 1,
                        projs := [.field "TA" 0 (.array cnI32 2),
                                  .index cnI32 3] } cnPI32),
           .assign (cnL 0) cnI32
             (.readPlace { base := 2, projs := [.index cnI32 4] } cnI32)]))
      { args := [] } 10 = .fault .undefined := rfl

/-- Control for `canary_subobject_oob`: `p[1]` stays inside `s.a`. -/
theorem canary_subobject_inbounds :
    ∃ m, cppRun (cnProg cnPolicy [cnTA]
        (cnBody [] cnI32
          [{ ty := cnI32, isParam := false, isConst := false },
           { ty := .record "TA", isParam := false, isConst := false },
           { ty := cnPI32, isParam := false, isConst := false },
           { ty := cnU64, isParam := false,
             isConst := false }, { ty := cnU64, isParam := false,
                                   isConst := false }]
          [.zeroInit (cnL 1) (.record "TA"),
           .assign (cnL 3) cnU64 (.constInt .w64 .unsigned false 0),
           .assign (cnL 4) cnU64 (.constInt .w64 .unsigned false 1),
           .assign (cnL 2) cnPI32
             (.addrOf { base := 1,
                        projs := [.field "TA" 0 (.array cnI32 2),
                                  .index cnI32 3] } cnPI32),
           .assign (cnL 0) cnI32
             (.readPlace { base := 2, projs := [.index cnI32 4] } cnI32)]))
      { args := [] } 10 =
      .done (.returned { ret := .int .w32 .signed 0, mem := m }) := ⟨_, rfl⟩

/-- `zeroInit` on an uninitialized `const` aggregate local fails closed with
`.unsupported` (no post-initializer freeze boundary in `CppStmt`), whereas
modifying a copy-initialized `const` aggregate faults `.undefined`. -/
theorem canary_const_zeroInit_write :
    cppRun (cnProg cnPolicy [cnPadded]
        (cnBody [] .void
          [{ ty := .void, isParam := false, isConst := false },
           { ty := .record "Pd", isParam := false, isConst := true },
           { ty := cnPI32, isParam := false, isConst := false }]
          [.zeroInit (cnL 1) (.record "Pd"),
           .assign (cnL 2) cnPI32
             (.addrOf { base := 1, projs := [.field "Pd" 1 cnI32] } cnPI32),
           .assign { base := 2, projs := [.deref] } cnI32 (cnC 99)]))
      { args := [] } 6 = .fault .unsupported ∧
    cppRun (cnProg cnPolicy [cnW]
        (cnBody [] .void
          [{ ty := .void, isParam := false, isConst := false },
           { ty := .record "W", isParam := false, isConst := false },
           { ty := .record "W", isParam := false, isConst := true },
           { ty := cnPI32, isParam := false, isConst := false }]
          [.zeroInit (cnL 1) (.record "W"),
           .assign (cnL 2) (.record "W") (cnR 1 (.record "W")),
           .assign (cnL 3) cnPI32
             (.addrOf { base := 2, projs := [.field "W" 1 cnI32] } cnPI32),
           .assign { base := 3, projs := [.deref] } cnI32 (cnC 99)]))
      { args := [] } 8 = .fault .undefined :=
  ⟨rfl, rfl⟩

/-- `struct TA s = {}; return &s.a[0] < &m[j];`, where `m` is member
`field2` of `s` (`a` or `b`). -/
@[expose] def cnRelBody (field2 : Nat) (j : Nat) : CppBody :=
  cnBody [] .bool
    [{ ty := .bool, isParam := false, isConst := false },
     { ty := .record "TA", isParam := false, isConst := false },
     { ty := cnPI32, isParam := false,
       isConst := false }, { ty := cnPI32, isParam := false, isConst := false },
     { ty := cnU64, isParam := false,
       isConst := false }, { ty := cnU64, isParam := false, isConst := false }]
    [.zeroInit (cnL 1) (.record "TA"),
     .assign (cnL 4) cnU64 (.constInt .w64 .unsigned false 0),
     .assign (cnL 5) cnU64 (.constInt .w64 .unsigned false j),
     .assign (cnL 2) cnPI32
       (.addrOf { base := 1,
                  projs := [.field "TA" 0 (.array cnI32 2), .index cnI32 4] }
         cnPI32),
     .assign (cnL 3) cnPI32
       (.addrOf { base := 1,
                  projs := [.field "TA" field2 (.array cnI32 2),
                            .index cnI32 5] } cnPI32),
     .assign (cnL 0) .bool (.binary .lt .bool (cnR 2 cnPI32) (cnR 3 cnPI32))]

/-- `&s.a[0] < &s.b[0]` compares pointers into distinct subobjects. -/
theorem canary_subobject_rel_unsupported :
    cppRun (cnProg cnPolicy [cnTA] (cnRelBody 1 0)) { args := [] } 10 =
      .fault .unsupported := rfl

/-- Control: `&s.a[0] < &s.a[1]` compares within one array. -/
theorem canary_subobject_rel_same_array :
    ∃ m, cppRun (cnProg cnPolicy [cnTA] (cnRelBody 0 1)) { args := [] } 10 =
      .done (.returned { ret := .bool true, mem := m }) := ⟨_, rfl⟩

/-- Provenance-carrying pointers require `addr < 2^64` and `lo + sz < 2^64`,
while `NULL` (`allocId = none`) requires `addr = 0`. -/
theorem canary_ptr_addr_bound :
    checkCppVal cnPolicy [] (.ptr (some 1) (Nat.pow 2 64) none) cnPI32 =
      false ∧
    checkCppVal cnPolicy []
      (.ptr (some 1) (Nat.pow 2 64 - 4) (some (Nat.pow 2 64 - 4, 4))) cnPI32 =
      false ∧
    checkCppVal cnPolicy [] (.ptr (some 1) (Nat.pow 2 64 - 1) none) cnPI32 =
      true ∧
    checkCppVal cnPolicy [] (.ptr none 1 none) cnPI32 = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `uint8_t` (non-character). -/
@[expose] def cnU8 : CppTy := .int .w8 .unsigned false

/-- `unsigned char` (`isCharLike = true`). -/
@[expose] def cnUChar : CppTy := .int .w8 .unsigned true

/-- `unsigned char *`. -/
@[expose] def cnPUChar : CppTy := .ptr cnUChar false false false

/-- Dereferencing an `int32_t *` into an `alignBytes = 1` allocation faults
`.undefined` even when its concrete `baseAddr` (`4096`) is a multiple of 16. -/
theorem canary_underaligned_alloc_deref :
    cppRun (cnProg cnPolicy []
        (cnBody [cnPI32] cnI32
          [{ ty := cnI32, isParam := false, isConst := false },
           { ty := cnPI32, isParam := true, isConst := false }]
          [.assign (cnL 0) cnI32
            (.readPlace { base := 1, projs := [.deref] } cnI32)]))
      { args := [.ptr (some 1) 4096 none],
        mem := { allocs := [{ allocId := 1, sizeBytes := 8, alignBytes := 1,
                              live := true, isConst := false,
                              bytes := cppReplicate 8 (.data (UInt8.ofNat 0)),
                              baseAddr := 4096 }],
                 nextAllocId := 2, nextAddr := 4112 } } 4 =
      .fault .undefined := rfl

/-- Casting `&buf[0]` of an `alignBytes = 1` stack buffer to `int32_t *` steps
to `.fault .unsupported` even after a preceding stack allocation forces
`nextAddr` to a multiple of 16. -/
theorem canary_underaligned_stack_ptrcast :
    cppRun (cnProg cnPolicy []
        (cnBody [] cnPI32
          [{ ty := cnPI32, isParam := false, isConst := false },
           { ty := cnI32, isParam := false, isConst := false },
           { ty := .array cnUChar 8, isParam := false, isConst := false },
           { ty := cnU64, isParam := false, isConst := false }]
          [.assign (cnL 3) cnU64 (.constInt .w64 .unsigned false 0),
           .assign (cnL 1) cnI32 (cnC 0),
           .zeroInit (cnL 2) (.array cnUChar 8),
           .assign (cnL 0) cnPI32
             (.ptrCast cnPI32
               (.addrOf { base := 2, projs := [.index cnUChar 3] }
                 cnPUChar))]))
      { args := [] } 8 = .fault .unsupported := rfl

/-- `struct BF { uint8_t a : 3; uint8_t b : 5; }`. -/
@[expose] def cnBF : CppRecordDef :=
  { recordId := "BF", isUnion := false, sizeBytes := 1, alignBytes := 1,
    fields := [{ name := "a", offsetBits := 0, bitWidth := some 3, ty := cnU8,
                 isConst := false },
               { name := "b", offsetBits := 3, bitWidth := some 5,
                 ty := cnU8, isConst := false }] }

/-- Zero-initializing `struct BF`, writing `a = 5` and `b = 17`, and reading
`a + b` yields `22`. -/
theorem canary_bitfield_rmw :
    ∃ m, cppRun (cnProg cnPolicy [cnBF]
        (cnBody [] cnU8
          [{ ty := cnU8, isParam := false, isConst := false },
           { ty := .record "BF", isParam := false, isConst := false }]
          [.zeroInit (cnL 1) (.record "BF"),
           .assign { base := 1, projs := [.bitfield "BF" 0 0 3 false] } cnU8
             (.constInt .w8 .unsigned false 5),
           .assign { base := 1, projs := [.bitfield "BF" 1 3 5 false] } cnU8
             (.constInt .w8 .unsigned false 17),
           .assign (cnL 0) cnU8
             (.binary .add cnU8
               (.readPlace { base := 1, projs := [.bitfield "BF" 0 0 3 false] }
                 cnU8)
               (.readPlace { base := 1, projs := [.bitfield "BF" 1 3 5 false] }
                 cnU8))]))
      { args := [] } 8 =
      .done (.returned { ret := .int .w8 .unsigned 22, mem := m }) := ⟨_, rfl⟩

/-- `struct BF8 { uint8_t a : 8; uint8_t b : 8; }`. -/
@[expose] def cnBF8 : CppRecordDef :=
  { recordId := "BF8", isUnion := false, sizeBytes := 2, alignBytes := 1,
    fields := [{ name := "a", offsetBits := 0, bitWidth := some 8, ty := cnU8,
                 isConst := false },
               { name := "b", offsetBits := 8, bitWidth := some 8,
                 ty := cnU8, isConst := false }] }

/-- Writing an 8-bit whole-byte bit-field into an uninitialized struct
succeeds even when sibling bytes remain `.uninit`. -/
theorem canary_bitfield_whole_byte_uninit :
    ∃ m, cppRun (cnProg cnPolicy [cnBF8]
        (cnBody [] cnU8
          [{ ty := cnU8, isParam := false, isConst := false },
           { ty := .record "BF8", isParam := false, isConst := false }]
          [.assign { base := 1, projs := [.bitfield "BF8" 0 0 8 false] } cnU8
             (.constInt .w8 .unsigned false 9),
           .assign (cnL 0) cnU8
             (.readPlace { base := 1, projs := [.bitfield "BF8" 0 0 8 false] }
               cnU8)]))
      { args := [] } 6 =
      .done (.returned { ret := .int .w8 .unsigned 9, mem := m }) := ⟨_, rfl⟩

/-- Partially overwriting an uninitialized byte via a 3-bit bit-field store
fails closed with `.fault .unsupported`. -/
theorem canary_bitfield_partial_uninit_unsupported :
    cppRun (cnProg cnPolicy [cnBF]
        (cnBody [] .void
          [{ ty := .void, isParam := false, isConst := false },
           { ty := .record "BF", isParam := false, isConst := false }]
          [.assign { base := 1, projs := [.bitfield "BF" 0 0 3 false] } cnU8
             (.constInt .w8 .unsigned false 5)]))
      { args := [] } 4 = .fault .unsupported := rfl

/-- Reading a projected `*p` (`p : int32_t *`) at a mismatched statement type
(`.record "TA"`) fails closed with `.fault .unsupported`. -/
theorem canary_proj_type_mismatch_unsupported :
    cppRun (cnProg cnPolicy [cnTA]
        (cnBody [] (.record "TA")
          [{ ty := .record "TA", isParam := false, isConst := false },
           { ty := .record "TA", isParam := false, isConst := false },
           { ty := cnPI32, isParam := false, isConst := false },
           { ty := cnU64, isParam := false, isConst := false }]
          [.zeroInit (cnL 1) (.record "TA"),
           .assign (cnL 3) cnU64 (.constInt .w64 .unsigned false 0),
           .assign (cnL 2) cnPI32
             (.addrOf { base := 1,
                        projs := [.field "TA" 0 (.array cnI32 2),
                                  .index cnI32 3] } cnPI32),
           .assign (cnL 0) (.record "TA")
             (.readPlace { base := 2, projs := [.deref] } (.record "TA"))]))
      { args := [] } 8 = .fault .unsupported := rfl

/-- `CppProfileRung0.modelGaps` requires
`.callerMemoryThreadIsolation "cpp_rung0_c11"`. -/
theorem canary_profile_thread_isolation_gap :
    DisclosedGap.callerMemoryThreadIsolation "cpp_rung0_c11" ∈
      (CppProfileRung0 cnPolicy []).modelGaps :=
  List.Mem.head _

/-- Packed `struct Q { uint64_t x; uint32_t tail; }` and
`struct R { uint32_t head; uint64_t y; }`. -/
@[expose] def cnPackedQR : List CppRecordDef :=
  [{ recordId := "Q", isUnion := false, sizeBytes := 12, alignBytes := 1,
     fields := [{ name := "x", offsetBits := 0, bitWidth := none, ty := cnU64,
                  isConst := false },
                { name := "tail", offsetBits := 64, bitWidth := none,
                  ty := .int .w32 .unsigned false, isConst := false }] },
   { recordId := "R", isUnion := false, sizeBytes := 12, alignBytes := 1,
     fields := [{ name := "head", offsetBits := 0, bitWidth := none,
                  ty := .int .w32 .unsigned false, isConst := false },
                { name := "y", offsetBits := 32, bitWidth := none,
                  ty := cnU64, isConst := false }] }]

/-- Partially overlapping scalar assignment between `((struct Q *)&buf[0])->x`
and `((struct R *)&buf[0])->y` faults `.undefined` (C11 §6.5.16.1p3). -/
theorem canary_scalar_overlap_assign :
    let pQ : CppTy := .ptr (.record "Q") false false false
    let pR : CppTy := .ptr (.record "R") false false false
    cppRun (cnProg cnPolicy cnPackedQR
        (cnBody [] .void
          [{ ty := .void, isParam := false, isConst := false },
           { ty := .array cnUChar 12, isParam := false, isConst := false },
           { ty := pQ, isParam := false,
             isConst := false }, { ty := pR, isParam := false,
                                   isConst := false },
           { ty := cnU64, isParam := false, isConst := false }]
          [.zeroInit (cnL 1) (.array cnUChar 12),
           .assign (cnL 4) cnU64 (.constInt .w64 .unsigned false 0),
           .assign (cnL 2) pQ
             (.ptrCast pQ
               (.addrOf { base := 1, projs := [.index cnUChar 4] } cnPUChar)),
           .assign (cnL 3) pR
             (.ptrCast pR
               (.addrOf { base := 1, projs := [.index cnUChar 4] } cnPUChar)),
           .assign { base := 2, projs := [.deref, .field "Q" 0 cnU64] } cnU64
             (.readPlace { base := 3, projs := [.deref, .field "R" 1 cnU64] }
               cnU64)]))
      { args := [] } 10 = .fault .undefined := rfl

/-- Zero-length arrays and zero-sized records are rejected by `cppTySize?`,
`cppBodyAdmitted`, and `cppProgramAdmitted`. -/
theorem canary_zst_rejected :
    cppTySize? cnPolicy [] (.array cnI32 0) = none ∧
      cppBodyAdmitted (cnProg cnPolicy [] cnIncBody)
        (cnBody [.array cnI32 0] cnI32
          [{ ty := cnI32, isParam := false, isConst := false },
           { ty := .array cnI32 0, isParam := true,
             isConst := false }] []) = false ∧
      (let zRec : CppRecordDef :=
         { recordId := "Z", isUnion := false, sizeBytes := 0, alignBytes := 1,
           fields := [] }
       cppProgramAdmitted cnPolicy [zRec]
         (cnProg cnPolicy [zRec] cnIncBody)) = false :=
  ⟨rfl, rfl, rfl⟩

/-- Reading an uninitialized `unsigned char` in memory steps to `.unsupported`
(defined in C11 §6.2.6.1p5, indeterminate in C++20 [basic.indet]p2). -/
theorem canary_char_read_uninit_unsupported :
    cppRun (cnProg cnPolicy []
        (cnBody [] cnUChar
          [{ ty := cnUChar, isParam := false, isConst := false },
           { ty := cnUChar, isParam := false, isConst := false },
           { ty := cnPUChar, isParam := false, isConst := false }]
          [.assign (cnL 2) cnPUChar (.addrOf (cnL 1) cnPUChar),
           .assign (cnL 0) cnUChar
             (.readPlace { base := 2, projs := [.deref] } cnUChar)]))
      { args := [] } 6 = .fault .unsupported := rfl

/-- Reading a pointer fragment byte through `unsigned char *` steps to
`.unsupported` rather than `.undefined` (C11 §6.2.6.1p4). -/
theorem canary_char_read_ptr_unsupported :
    let pPI32 : CppTy := .ptr cnPI32 false false false
    cppRun (cnProg cnPolicy []
        (cnBody [] cnUChar
          [{ ty := cnUChar, isParam := false, isConst := false },
           { ty := cnI32, isParam := false, isConst := false },
           { ty := cnPI32, isParam := false, isConst := false },
           { ty := cnPUChar, isParam := false, isConst := false }]
          [.assign (cnL 1) cnI32 (cnC 1),
           .assign (cnL 2) cnPI32 (.addrOf (cnL 1) cnPI32),
           .assign (cnL 3) cnPUChar
             (.ptrCast cnPUChar (.addrOf (cnL 2) pPI32)),
           .assign (cnL 0) cnUChar
             (.readPlace { base := 3, projs := [.deref] } cnUChar)]))
      { args := [] } 8 = .fault .unsupported := rfl

/-- Copying a struct with an uninitialized member steps to `.unsupported` (C11
§6.2.6.1p6 vs. C++20 [class.copy.ctor]p14), whereas reading an uninitialized
non-character `int32_t` faults `.undefined`. -/
theorem canary_agg_copy_uninit_unsupported :
    cppRun (cnProg cnPolicy [cnW]
        (cnBody [] .void
          [{ ty := .void, isParam := false, isConst := false },
           { ty := .record "W", isParam := false, isConst := false },
           { ty := .record "W", isParam := false, isConst := false }]
          [.assign { base := 1, projs := [.field "W" 0 cnI32] } cnI32 (cnC 1),
           .assign (cnL 2) (.record "W") (cnR 1 (.record "W"))]))
      { args := [] } 6 = .fault .unsupported ∧
    cppRun (cnProg cnPolicy [cnW]
        (cnBody [] cnI32
          [{ ty := cnI32, isParam := false, isConst := false },
           { ty := .record "W", isParam := false, isConst := false }]
          [.assign (cnL 0) cnI32
            (.readPlace { base := 1, projs := [.field "W" 0 cnI32] } cnI32)]))
      { args := [] } 4 = .fault .undefined :=
  ⟨rfl, rfl⟩

/-- Re-executing `storageLive` on a local already placed in stack memory
without an intervening `storageDead` steps to `.fault .unsupported`. -/
theorem canary_double_storageLive_stack_unsupported :
    cppRun (cnProg cnPolicy []
        (cnBody [] .void
          [{ ty := .void, isParam := false, isConst := false },
           { ty := cnI32, isParam := false, isConst := false },
           { ty := cnPI32, isParam := false, isConst := false }]
          [.storageLive 1,
           .assign (cnL 2) cnPI32 (.addrOf (cnL 1) cnPI32),
           .storageLive 1]))
      { args := [] } 6 = .fault .unsupported := rfl

/-- Relational `<` between a live pointer and `NULL` steps to `.unsupported`
(C11 §6.5.8p5 UB vs. C++20 [expr.rel]p4 unspecified), whereas a dangling
pointer `< NULL` faults `.undefined`. -/
theorem canary_ptr_lt_null_classification :
    cppRun (cnProg cnPolicy []
        (cnBody [] .bool
          [{ ty := .bool, isParam := false, isConst := false },
           { ty := cnI32, isParam := false, isConst := false },
           { ty := cnPI32, isParam := false, isConst := false }]
          [.storageLive 1,
           .assign (cnL 2) cnPI32 (.addrOf (cnL 1) cnPI32),
           .assign (cnL 0) .bool
             (.binary .lt .bool (cnR 2 cnPI32) (.nullPtr cnPI32))]))
      { args := [] } 6 = .fault .unsupported ∧
    cppRun (cnProg cnPolicy []
        (cnBody [] .bool
          [{ ty := .bool, isParam := false, isConst := false },
           { ty := cnI32, isParam := false, isConst := false },
           { ty := cnPI32, isParam := false, isConst := false }]
          [.storageLive 1,
           .assign (cnL 2) cnPI32 (.addrOf (cnL 1) cnPI32),
           .storageDead 1,
           .assign (cnL 0) .bool
             (.binary .lt .bool (cnR 2 cnPI32) (.nullPtr cnPI32))]))
      { args := [] } 8 = .fault .undefined :=
  ⟨rfl, rfl⟩

/-- Function call and return, plus `paramNonNull` C++ reference binding check
(accepting a live `&x` and faulting `.undefined` when called with `NULL`). -/
theorem canary_call_and_ref_param :
    let refCallee : CppBody :=
      { identity := "read_ref", isExternal := false,
        sig := { abi := .cxxItanium, params := [cnPI32], ret := cnI32,
                 paramNonNull := [true] },
        locals := [{ ty := cnI32, isParam := false, isConst := false },
                   { ty := cnPI32, isParam := true, isConst := false }],
        blocks := [{ stmts := [.assign (cnL 0) cnI32
                                 (.readPlace { base := 1, projs := [.deref] }
                                   cnI32)],
                     term := .ret }],
        entryBlock := 0 }
    let okCaller : CppBody :=
      { identity := "caller", isExternal := false,
        sig := { abi := .c, params := [], ret := cnI32 },
        locals := [{ ty := cnI32, isParam := false, isConst := false },
                   { ty := cnI32, isParam := false, isConst := false }],
        blocks := [{ stmts := [.assign (cnL 1) cnI32 (cnC 42)],
                     term := .call "read_ref" [.addrOf (cnL 1) cnPI32]
                               (some (cnL 0, cnI32)) 1 },
                   { stmts := [], term := .ret }],
        entryBlock := 0 }
    let badCaller : CppBody :=
      { okCaller with
        blocks := [{ stmts := [],
                     term := .call "read_ref" [.nullPtr cnPI32]
                               (some (cnL 0, cnI32)) 1 },
                   { stmts := [], term := .ret }] }
    (∃ m, cppRun { policy := cnPolicy, isPartial := false, records := [],
                   bodies := [okCaller, refCallee], entryDefId := 0 }
            { args := [] } 8 =
            .done (.returned { ret := .int .w32 .signed 42, mem := m })) ∧
    cppRun { policy := cnPolicy, isPartial := false, records := [],
             bodies := [badCaller, refCallee], entryDefId := 0 }
      { args := [] } 4 = .fault .undefined :=
  ⟨⟨_, rfl⟩, rfl⟩

/-- Static admission rejects unions, `restrict` pointers, `strictAliasing`,
big-endian policies, and record-table mismatches. -/
theorem canary_admission_rejections :
    let uRec : CppRecordDef := { cnW with isUnion := true }
    let rPtr : CppTy := .ptr cnI32 false true false
    cppProgramAdmitted cnPolicy [uRec] (cnProg cnPolicy [uRec] cnIncBody) =
      false ∧
    cppBodyAdmitted (cnProg cnPolicy [] cnIncBody)
      (cnBody [rPtr] cnI32 [{ ty := cnI32, isParam := false, isConst := false },
        { ty := rPtr, isParam := true, isConst := false }] []) = false ∧
    (let saPol := { cnPolicy with strictAliasing := true }
     cppProgramAdmitted saPol [] (cnProg saPol [] cnIncBody)) = false ∧
    (let bePol := { cnPolicy with littleEndian := false }
     cppProgramAdmitted bePol [] (cnProg bePol [] cnIncBody)) = false ∧
    cppProgramAdmitted cnPolicy [] (cnProg cnPolicy [cnW] cnIncBody) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `cppBodyAdmitted` rejects parameters whose `CppEntryDom` would be
uninhabited (padded by-value structs and `paramNonNull` references to missing
records). -/
theorem canary_body_admit_uninhabited_params_rejected :
    cppBodyAdmitted (cnProg cnPolicy [cnPadded] cnIncBody)
      (cnBody [.record "Pd"] cnI32
        [{ ty := cnI32, isParam := false, isConst := false },
         { ty := .record "Pd", isParam := true,
           isConst := false }] []) = false ∧
    cppBodyAdmitted (cnProg cnPolicy [] cnIncBody)
      { identity := "missing_ref", isExternal := false,
        sig := { abi := .cxxItanium,
                 params := [.ptr (.record "Missing") true false false],
                 ret := cnI32, paramNonNull := [true] },
        locals := [{ ty := cnI32, isParam := false, isConst := false },
                   { ty := .ptr (.record "Missing") true false false,
                     isParam := true, isConst := false }],
        blocks := [{ stmts := [.assign (cnL 0) cnI32 (cnC 0)],
                     term := .ret }],
        entryBlock := 0 } = false :=
  ⟨rfl, rfl⟩

/-- `__builtin_bit_cast(int32_t *, 1ULL)` steps to `.fault .unsupported` rather
than forging a non-null provenance-free pointer. -/
theorem canary_bitCast_nonnull_ptr_unsupported :
    cppRun (cnProg cnPolicy []
        (cnBody [] cnPI32
          [{ ty := cnPI32, isParam := false, isConst := false }]
          [.assign (cnL 0) cnPI32
             (.bitCast cnU64 cnPI32 (.constInt .w64 .unsigned false 1))]))
      { args := [] } 4 = .fault .unsupported := rfl

/-- Forming a misaligned address/reference (`&packed.b`) or adding an offset to
an under-aligned pointer (`p + 1` on `alignBytes = 1`) steps to
`.fault .unsupported`. -/
theorem canary_addrOf_and_ptrAdd_misaligned_unsupported :
    cppRun (cnProg cnPolicy [cnPacked]
        (cnBody [] cnPI32
          [{ ty := cnPI32, isParam := false, isConst := false },
           { ty := .record "P", isParam := false, isConst := false }]
          [.assign (cnL 0) cnPI32
             (.addrOf { base := 1, projs := [.field "P" 1 cnI32] } cnPI32)]))
      { args := [] } 4 = .fault .unsupported ∧
    cppRun (cnProg cnPolicy []
        (cnBody [cnPI32] cnPI32
          [{ ty := cnPI32, isParam := false, isConst := false },
           { ty := cnPI32, isParam := true, isConst := false }]
          [.assign (cnL 0) cnPI32
             (.ptrAdd cnI32 cnPI32 (cnR 1 cnPI32) (cnC 1))]))
      { args := [.ptr (some 1) 4096 none],
        mem := { allocs := [{ allocId := 1, sizeBytes := 8, alignBytes := 1,
                              live := true, isConst := false,
                              bytes := cppReplicate 8 (.data (UInt8.ofNat 0)),
                              baseAddr := 4096 }],
                 nextAllocId := 2, nextAddr := 4112 } } 4 =
      .fault .unsupported :=
  ⟨rfl, rfl⟩

/-- Casting `(int32_t *)&s` (`s : struct TA`) narrows `subRange` to a single
`int32_t`, so `p[3]` faults `.undefined` instead of crossing into `s.b`, while
`ArrayToPointerDecay` `(int32_t *)&arr` preserves the `int32_t[2]` extent. -/
theorem canary_ptrcast_narrows_struct_subrange :
    let pTA : CppTy := .ptr (.record "TA") false false false
    let ppTA : CppTy := .ptr pTA false false false
    let ppI32 : CppTy := .ptr cnPI32 false false false
    let pArr2 : CppTy := .ptr (.array cnI32 2) false false false
    let cnPCI32 : CppTy := .ptr cnI32 true false false
    let cnChar : CppTy := .int .w8 .signed true
    let pChar : CppTy := .ptr cnChar false false false
    let rowChar4 : CppTy := .array cnChar 4
    let matChar2x4 : CppTy := .array rowChar4 2
    let pRowChar4 : CppTy := .ptr rowChar4 false false false
    let pMatChar2x4 : CppTy := .ptr matChar2x4 false false false
    cppRun (cnProg cnPolicy [cnTA]
        (cnBody [] cnI32
          [{ ty := cnI32, isParam := false, isConst := false },
           { ty := .record "TA", isParam := false, isConst := false },
           { ty := cnPI32, isParam := false, isConst := false },
           { ty := cnU64, isParam := false, isConst := false }]
          [.zeroInit (cnL 1) (.record "TA"),
           .assign (cnL 3) cnU64 (.constInt .w64 .unsigned false 3),
           .assign (cnL 2) cnPI32 (.ptrCast cnPI32 (.addrOf (cnL 1) pTA)),
           .assign (cnL 0) cnI32
             (.readPlace { base := 2, projs := [.index cnI32 3] } cnI32)]))
      { args := [] } 8 = .fault .undefined ∧
    cppRun (cnProg cnPolicy [cnTA]
        (cnBody [] cnI32
          [{ ty := cnI32, isParam := false, isConst := false },
           { ty := .record "TA", isParam := false, isConst := false },
           { ty := cnPI32, isParam := false, isConst := false }]
          [.zeroInit (cnL 1) (.record "TA"),
           .assign (cnL 2) cnPI32 (.addrOf (cnL 1) pTA)]))
      { args := [] } 8 = .fault .unsupported ∧
    cppRun (cnProg cnPolicy [cnTA]
        (cnBody [] cnI32
          [{ ty := cnI32, isParam := false, isConst := false },
           { ty := .array pTA 1, isParam := false, isConst := false },
           { ty := .array cnPI32 1, isParam := false, isConst := false }]
          [.zeroInit (cnL 1) (.array pTA 1),
           .assign (cnL 2) (.array cnPI32 1) (cnR 1 (.array pTA 1))]))
      { args := [] } 8 = .fault .unsupported ∧
    cppRun (cnProg cnPolicy [cnTA]
        (cnBody [] cnI32
          [{ ty := cnI32, isParam := false, isConst := false },
           { ty := .record "TA", isParam := false, isConst := false },
           { ty := pTA, isParam := false, isConst := false },
           { ty := ppI32, isParam := false, isConst := false },
           { ty := cnPI32, isParam := false, isConst := false }]
          [.zeroInit (cnL 1) (.record "TA"),
           .assign (cnL 2) pTA (.addrOf (cnL 1) pTA),
           .assign (cnL 3) ppI32 (.ptrCast ppI32 (.addrOf (cnL 2) ppTA)),
           .assign (cnL 4) cnPI32
             (.readPlace { base := 3, projs := [.deref] } cnPI32)]))
      { args := [] } 8 = .fault .unsupported ∧
    cppRun (cnProg cnPolicy []
        (cnBody [] cnChar
          [{ ty := cnChar, isParam := false, isConst := false },
           { ty := matChar2x4, isParam := false, isConst := false },
           { ty := pChar, isParam := false, isConst := false },
           { ty := cnU64, isParam := false, isConst := false },
           { ty := cnU64, isParam := false, isConst := false }]
          [.zeroInit (cnL 1) matChar2x4,
           .assign (cnL 3) cnU64 (.constInt .w64 .unsigned false 0),
           .assign (cnL 4) cnU64 (.constInt .w64 .unsigned false 5),
           .assign (cnL 2) pChar
             (.ptrCast pChar
               (.addrOf { base := 1, projs := [.index rowChar4 3] }
                 pRowChar4)),
           .assign (cnL 0) cnChar
             (.readPlace { base := 2, projs := [.index cnChar 4] } cnChar)]))
      { args := [] } 8 = .fault .undefined ∧
    (∃ m, cppRun (cnProg cnPolicy []
            (cnBody [] cnChar
              [{ ty := cnChar, isParam := false, isConst := false },
               { ty := matChar2x4, isParam := false, isConst := false },
               { ty := pChar, isParam := false, isConst := false },
               { ty := cnU64, isParam := false, isConst := false }]
              [.zeroInit (cnL 1) matChar2x4,
               .assign (cnL 3) cnU64 (.constInt .w64 .unsigned false 5),
               .assign (cnL 2) pChar
                 (.ptrCast pChar (.addrOf (cnL 1) pMatChar2x4)),
               .assign (cnL 0) cnChar
                 (.readPlace { base := 2, projs := [.index cnChar 3] }
                   cnChar)]))
            { args := [] } 8 =
            .done (.returned { ret := .int .w8 .signed 0, mem := m })) ∧
    (∃ m, cppRun (cnProg cnPolicy []
            (cnBody [] cnI32
              [{ ty := cnI32, isParam := false, isConst := false },
               { ty := .array cnI32 2, isParam := false, isConst := false },
               { ty := cnPCI32, isParam := false, isConst := false },
               { ty := cnU64, isParam := false, isConst := false }]
              [.zeroInit (cnL 1) (.array cnI32 2),
               .assign (cnL 3) cnU64 (.constInt .w64 .unsigned false 1),
               .assign (cnL 2) cnPCI32
                 (.ptrCast cnPCI32 (.ptrCast cnPI32 (.addrOf (cnL 1) pArr2))),
               .assign (cnL 0) cnI32
                 (.readPlace { base := 2, projs := [.index cnI32 3] }
                   cnI32)]))
            { args := [] } 8 =
            .done (.returned { ret := .int .w32 .signed 0, mem := m })) :=
  ⟨rfl, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- An infinite empty loop (`bb0: goto 0`) diverges (`CppDiverges`) and
therefore falsifies `CppWellFormed` (C++20 [intro.progress]p1, C11 §6.8.5p6). -/
@[expose] def cnSpinProg : CppProgram :=
  cnProg cnPolicy []
    { identity := "spin", isExternal := false,
      sig := { abi := .c, params := [], ret := .void },
      locals := [{ ty := .void, isParam := false, isConst := false }],
      blocks := [{ stmts := [], term := .goto 0 }],
      entryBlock := 0 }

theorem canary_infinite_loop_not_wellFormed :
    ¬ CppWellFormed cnSpinProg { args := [] } := by
  intro ⟨_, _, hNoDiv⟩
  apply hNoDiv
  let s0 : CppState :=
    { frames := [{ defId := 0, blockId := 0, stmtIdx := 0,
                   locals := [.val .void], retDst := none,
                   retBlock := 0, stackAllocs := [] }],
      mem := { allocs := [], nextAllocId := 1, nextAddr := 4096 } }
  exact ⟨s0, rfl, (fun _ => s0), rfl, fun _ => rfl⟩

/-- `BiTotalEquiv` rejects a mismatched `policy` (`.isoUB` claim on a `.wrapv`
program) and `initCppState` rejects `strictAliasing = true`. -/
theorem canary_biTotalEquiv_binds_policy_and_strictAliasing :
    (¬ BiTotalEquiv cnPolicy
         (cnProg { cnPolicy with signedOverflow := .wrapv } [] cnIncBody) 0
         cnIncBody (fun x : Nat => x) (fun _ _ => True)
         (fun _ _ _ _ => True)) ∧
    cppRun (cnProg { cnPolicy with strictAliasing := true } [] cnIncBody)
      { args := [.int .w32 .signed 0] } 1 = .fault .unsupported ∧
    cppRun (cnProg cnPolicy []
        (cnBody [] cnPI32 [{ ty := cnI32, isParam := false, isConst := false }]
          [.assign (cnL 0) cnI32 (cnC 0)]))
      { args := [] } 4 = .fault .unsupported := by
  refine ⟨?_, rfl, rfl⟩
  intro hEq
  cases hEq.1

/-- Canaries covering `.ptrAdd` base pointee compatibility, `.storageLive` on an
initialized immediate `const` local, `const` and out-of-bounds/overlapping
record fields, immediate uninitialized `unsigned char` reads, `.bitCast`
aggregate/pointer checks, and multi-step `const` aggregate initializers. -/
theorem canary_r3_soundness_closures :
    let pTA : CppTy := .ptr (.record "TA") false false false
    let cnUChar : CppTy := .int .w8 .unsigned true
    let cnU8 : CppTy := .int .w8 .unsigned false
    let recConst : CppRecordDef :=
      { recordId := "CS", isUnion := false, sizeBytes := 4, alignBytes := 4,
        fields := [{ name := "a", offsetBits := 0, bitWidth := none,
                     ty := cnI32, isConst := true }] }
    let recOob : CppRecordDef :=
      { recordId := "OOB", isUnion := false, sizeBytes := 4, alignBytes := 4,
        fields := [{ name := "x", offsetBits := 32, bitWidth := none,
                     ty := cnI32, isConst := false }] }
    let recOv : CppRecordDef :=
      { recordId := "OV", isUnion := false, sizeBytes := 8, alignBytes := 4,
        fields := [{ name := "a", offsetBits := 0, bitWidth := none,
                     ty := cnI32, isConst := false },
                   { name := "b", offsetBits := 16, bitWidth := none,
                     ty := cnI32, isConst := false }] }
    let recBool1 : CppRecordDef :=
      { recordId := "B1", isUnion := false, sizeBytes := 1, alignBytes := 1,
        fields := [{ name := "f", offsetBits := 0, bitWidth := none,
                     ty := .bool, isConst := false }] }
    let recRaw1 : CppRecordDef :=
      { recordId := "A1", isUnion := false, sizeBytes := 1, alignBytes := 1,
        fields := [{ name := "r", offsetBits := 0, bitWidth := none,
                     ty := cnU8, isConst := false }] }
    let recPtr : CppRecordDef :=
      { recordId := "PW", isUnion := false, sizeBytes := 8, alignBytes := 8,
        fields := [{ name := "p", offsetBits := 0, bitWidth := none,
                     ty := cnPI32, isConst := false }] }
    -- 1. `.ptrAdd` rejects mismatched base pointer type (`pTA` vs `cnPI32`).
    cppRun (cnProg cnPolicy [cnTA]
        (cnBody [] cnI32
          [{ ty := cnI32, isParam := false, isConst := false },
           { ty := .record "TA", isParam := false, isConst := false },
           { ty := cnPI32, isParam := false, isConst := false }]
          [.zeroInit (cnL 1) (.record "TA"),
           .assign (cnL 2) cnPI32
             (.ptrAdd cnI32 cnPI32 (.addrOf (cnL 1) pTA)
               (.constInt .w64 .signed false 0))]))
      { args := [] } 6 = .fault .unsupported ∧
    -- 2. Re-entering `.storageLive` on an initialized `const` scalar fails.
    cppRun (cnProg cnPolicy []
        (cnBody [] cnI32
          [{ ty := cnI32, isParam := false, isConst := false },
           { ty := cnI32, isParam := false, isConst := true }]
          [.storageLive 1, .assign (cnL 1) cnI32 (cnC 1),
           .storageLive 1, .assign (cnL 1) cnI32 (cnC 2),
           .assign (cnL 0) cnI32 (cnR 1 cnI32)]))
      { args := [] } 8 = .fault .unsupported ∧
    -- 3. Records with `const`, out-of-bounds, or overlapping fields fail.
    cppProgramAdmitted cnPolicy [recConst]
      (cnProg cnPolicy [recConst] cnIncBody) = false ∧
    cppProgramAdmitted cnPolicy [recOob]
      (cnProg cnPolicy [recOob] cnIncBody) = false ∧
    cppProgramAdmitted cnPolicy [recOv]
      (cnProg cnPolicy [recOv] cnIncBody) = false ∧
    cppRun (cnProg cnPolicy [recOob] cnIncBody)
      { args := [.int .w32 .signed 0] } 4 = .fault .unsupported ∧
    -- 4. Reading an uninitialized immediate `unsigned char` is `.unsupported`.
    cppRun (cnProg cnPolicy []
        (cnBody [] cnUChar
          [{ ty := cnUChar, isParam := false, isConst := false },
           { ty := cnUChar, isParam := false, isConst := false }]
          [.assign (cnL 0) cnUChar (cnR 1 cnUChar)]))
      { args := [] } 4 = .fault .unsupported ∧
    -- 5. `.bitCast` rejects mismatched source aggregate & forged pointer field.
    cppRun (cnProg cnPolicy [recBool1, recRaw1]
        (cnBody [] cnU8
          [{ ty := cnU8, isParam := false, isConst := false },
           { ty := .record "B1", isParam := false, isConst := false }]
          [.zeroInit (cnL 1) (.record "B1"),
           .assign (cnL 0) cnU8
             (.bitCast (.record "A1") cnU8 (cnR 1 (.record "B1")))]))
      { args := [] } 6 = .fault .unsupported ∧
    cppRun (cnProg cnPolicy [recPtr]
        (cnBody [] cnU64
          [{ ty := cnU64, isParam := false, isConst := false }]
          [.assign (cnL 0) cnU64
             (.bitCast (.record "PW") cnU64
               (.bitCast cnU64 (.record "PW")
                 (.constInt .w64 .unsigned false 1)))]))
      { args := [] } 6 = .fault .unsupported ∧
    -- 6. Memberwise init on an uninitialized `const` aggregate is
    --    `.unsupported` (never falsely `.undefined`).
    cppRun (cnProg cnPolicy [cnW]
        (cnBody [] .void
          [{ ty := .void, isParam := false, isConst := false },
           { ty := .record "W", isParam := false, isConst := true }]
          [.assign { base := 1, projs := [.field "W" 0 cnI32] } cnI32 (cnC 1),
           .assign { base := 1, projs := [.field "W" 1 cnI32] } cnI32 (cnC 2)]))
      { args := [] } 6 = .fault .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Canaries verifying nested-array subobject clamping across `unsigned char*`,
`void*` intermediates, indirect `T (*)[N]` locals, and wider struct pointer
casts, plus `.ptrAdd` static metadata precedence over out-of-bounds offsets. -/
theorem canary_r4_nested_array_ptrcast_closures :
    let cnChar : CppTy := .int .w8 .signed true
    let cnUChar : CppTy := .int .w8 .unsigned true
    let pChar : CppTy := .ptr cnChar false false false
    let pUChar : CppTy := .ptr cnUChar false false false
    let pVoid : CppTy := .ptr .void false false false
    let rowChar4 : CppTy := .array cnChar 4
    let matChar2x4 : CppTy := .array rowChar4 2
    let pRowChar4 : CppTy := .ptr rowChar4 false false false
    let rowI32_4 : CppTy := .array cnI32 4
    let matI32_2x4 : CppTy := .array rowI32_4 2
    let pRowI32_4 : CppTy := .ptr rowI32_4 false false false
    let rowI32_1 : CppTy := .array cnI32 1
    let matI32_2x1 : CppTy := .array rowI32_1 2
    let pRowI32_1 : CppTy := .ptr rowI32_1 false false false
    let pW : CppTy := .ptr (.record "W") false false false
    let pTA : CppTy := .ptr (.record "TA") false false false
    -- 1. `(unsigned char *)mat[0]` on `char[2][4]` faults at `p[5]`.
    cppRun (cnProg cnPolicy []
        (cnBody [] cnUChar
          [{ ty := cnUChar, isParam := false, isConst := false },
           { ty := matChar2x4, isParam := false, isConst := false },
           { ty := pUChar, isParam := false, isConst := false },
           { ty := cnU64, isParam := false, isConst := false },
           { ty := cnU64, isParam := false, isConst := false }]
          [.zeroInit (cnL 1) matChar2x4,
           .assign (cnL 3) cnU64 (.constInt .w64 .unsigned false 0),
           .assign (cnL 4) cnU64 (.constInt .w64 .unsigned false 5),
           .assign (cnL 2) pUChar
             (.ptrCast pUChar
               (.addrOf { base := 1, projs := [.index rowChar4 3] }
                 pRowChar4)),
           .assign (cnL 0) cnUChar
             (.readPlace { base := 2, projs := [.index cnUChar 4] } cnUChar)]))
      { args := [] } 8 = .fault .undefined ∧
    -- 2. `(unsigned char *)&mat[0]` on `int32_t[2][4]` faults at `p[20]`,
    --    while reading `p[12]` (`row 0`) succeeds.
    cppRun (cnProg cnPolicy []
        (cnBody [] cnUChar
          [{ ty := cnUChar, isParam := false, isConst := false },
           { ty := matI32_2x4, isParam := false, isConst := false },
           { ty := pUChar, isParam := false, isConst := false },
           { ty := cnU64, isParam := false, isConst := false },
           { ty := cnU64, isParam := false, isConst := false }]
          [.zeroInit (cnL 1) matI32_2x4,
           .assign (cnL 3) cnU64 (.constInt .w64 .unsigned false 0),
           .assign (cnL 4) cnU64 (.constInt .w64 .unsigned false 20),
           .assign (cnL 2) pUChar
             (.ptrCast pUChar
               (.addrOf { base := 1, projs := [.index rowI32_4 3] }
                 pRowI32_4)),
           .assign (cnL 0) cnUChar
             (.readPlace { base := 2, projs := [.index cnUChar 4] } cnUChar)]))
      { args := [] } 8 = .fault .undefined ∧
    (∃ m, cppRun (cnProg cnPolicy []
            (cnBody [] cnUChar
              [{ ty := cnUChar, isParam := false, isConst := false },
               { ty := matI32_2x4, isParam := false, isConst := false },
               { ty := pUChar, isParam := false, isConst := false },
               { ty := cnU64, isParam := false, isConst := false },
               { ty := cnU64, isParam := false, isConst := false }]
              [.zeroInit (cnL 1) matI32_2x4,
               .assign (cnL 3) cnU64 (.constInt .w64 .unsigned false 0),
               .assign (cnL 4) cnU64 (.constInt .w64 .unsigned false 12),
               .assign (cnL 2) pUChar
                 (.ptrCast pUChar
                   (.addrOf { base := 1, projs := [.index rowI32_4 3] }
                     pRowI32_4)),
               .assign (cnL 0) cnUChar
                 (.readPlace { base := 2, projs := [.index cnUChar 4] }
                   cnUChar)]))
            { args := [] } 8 =
            .done (.returned { ret := .int .w8 .unsigned 0, mem := m })) ∧
    -- 3. `(char *)(void *)&mat[0]` on `char[2][4]` faults at `p[5]`.
    cppRun (cnProg cnPolicy []
        (cnBody [] cnChar
          [{ ty := cnChar, isParam := false, isConst := false },
           { ty := matChar2x4, isParam := false, isConst := false },
           { ty := pChar, isParam := false, isConst := false },
           { ty := cnU64, isParam := false, isConst := false },
           { ty := cnU64, isParam := false, isConst := false }]
          [.zeroInit (cnL 1) matChar2x4,
           .assign (cnL 3) cnU64 (.constInt .w64 .unsigned false 0),
           .assign (cnL 4) cnU64 (.constInt .w64 .unsigned false 5),
           .assign (cnL 2) pChar
             (.ptrCast pChar
               (.ptrCast pVoid
                 (.addrOf { base := 1, projs := [.index rowChar4 3] }
                   pRowChar4))),
           .assign (cnL 0) cnChar
             (.readPlace { base := 2, projs := [.index cnChar 4] } cnChar)]))
      { args := [] } 8 = .fault .undefined ∧
    -- 4. `(struct W *)&mat[0]` (`8B > 4B`) on `int32_t[2][1]` fails.
    cppRun (cnProg cnPolicy [cnW]
        (cnBody [] cnI32
          [{ ty := cnI32, isParam := false, isConst := false },
           { ty := matI32_2x1, isParam := false, isConst := false },
           { ty := pW, isParam := false, isConst := false },
           { ty := cnU64, isParam := false, isConst := false }]
          [.zeroInit (cnL 1) matI32_2x1,
           .assign (cnL 3) cnU64 (.constInt .w64 .unsigned false 0),
           .assign (cnL 2) pW
             (.ptrCast pW
               (.addrOf { base := 1, projs := [.index rowI32_1 3] }
                 pRowI32_1))]))
      { args := [] } 8 = .fault .unsupported ∧
    -- 5. Indirect local `int32_t (*q)[4] = &mat[0]; (unsigned char *)q` faults
    --    at `p[20]`.
    cppRun (cnProg cnPolicy []
        (cnBody [] cnUChar
          [{ ty := cnUChar, isParam := false, isConst := false },
           { ty := matI32_2x4, isParam := false, isConst := false },
           { ty := pRowI32_4, isParam := false, isConst := false },
           { ty := pUChar, isParam := false, isConst := false },
           { ty := cnU64, isParam := false, isConst := false },
           { ty := cnU64, isParam := false, isConst := false }]
          [.zeroInit (cnL 1) matI32_2x4,
           .assign (cnL 4) cnU64 (.constInt .w64 .unsigned false 0),
           .assign (cnL 5) cnU64 (.constInt .w64 .unsigned false 20),
           .assign (cnL 2) pRowI32_4
             (.addrOf { base := 1, projs := [.index rowI32_4 4] } pRowI32_4),
           .assign (cnL 3) pUChar (.ptrCast pUChar (cnR 2 pRowI32_4)),
           .assign (cnL 0) cnUChar
             (.readPlace { base := 3, projs := [.index cnUChar 5] } cnUChar)]))
      { args := [] } 9 = .fault .undefined ∧
    -- 6. Ill-typed `.ptrAdd` with OOB offset faults `.unsupported` (not UB).
    cppRun (cnProg cnPolicy [cnTA]
        (cnBody [] cnI32
          [{ ty := cnI32, isParam := false, isConst := false },
           { ty := .record "TA", isParam := false, isConst := false },
           { ty := cnPI32, isParam := false, isConst := false }]
          [.zeroInit (cnL 1) (.record "TA"),
           .assign (cnL 2) cnPI32
             (.ptrAdd cnI32 cnPI32 (.addrOf (cnL 1) pTA)
               (.constInt .w64 .signed false 10))]))
      { args := [] } 6 = .fault .unsupported :=
  ⟨rfl, rfl, ⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- Canaries verifying C11 §6.2.6.1p6 / §6.7.9p10/p21 record padding
invalidation across `zeroInit`, member stores on zeroed byte buffers, nested
records, and partial-byte bit-field padding bits. -/
theorem canary_r5_record_padding_clobber :
    let cnU8 : CppTy := .int .w8 .unsigned false
    let cnU32 : CppTy := .int .w32 .unsigned false
    let pU32 : CppTy := .ptr cnU32 false false false
    let pPd : CppTy := .ptr (.record "Pd") false false false
    let recOuter : CppRecordDef :=
      { recordId := "Outer", isUnion := false, sizeBytes := 16, alignBytes := 4,
        fields := [{ name := "in1", offsetBits := 0, bitWidth := none,
                     ty := .record "Pd", isConst := false },
                   { name := "in2", offsetBits := 64, bitWidth := none,
                     ty := .record "Pd", isConst := false }] }
    let pOuter : CppTy := .ptr (.record "Outer") false false false
    let recBFPad : CppRecordDef :=
      { recordId := "BFP", isUnion := false, sizeBytes := 8, alignBytes := 4,
        fields := [{ name := "a", offsetBits := 0, bitWidth := some 3,
                     ty := cnU8, isConst := false },
                   { name := "b", offsetBits := 32, bitWidth := none,
                     ty := cnI32, isConst := false }] }
    let recBF8Pad : CppRecordDef :=
      { recordId := "BF8P", isUnion := false, sizeBytes := 8, alignBytes := 4,
        fields := [{ name := "bf", offsetBits := 0, bitWidth := some 8,
                     ty := cnU8, isConst := false },
                   { name := "b", offsetBits := 32, bitWidth := none,
                     ty := cnI32, isConst := false }] }
    let pBF8P : CppTy := .ptr (.record "BF8P") false false false
    -- 1. Zero-initializing `*p` (`Pd *p = (Pd *)&buf[0]` over initialized
    --    `buf`) zeroes `p->a` while scrubbing `Pd` padding bytes `1..3` to
    --    `.uninit`, so `((unsigned char *)&buf[0])[1]` fails `.unsupported`.
    cppRun (cnProg cnPolicy [cnPadded]
        (cnBody [] cnUChar
          [{ ty := cnUChar, isParam := false, isConst := false },
           { ty := .array cnU32 2, isParam := false, isConst := false },
           { ty := pPd, isParam := false, isConst := false },
           { ty := cnPUChar, isParam := false, isConst := false },
           { ty := cnU64, isParam := false, isConst := false },
           { ty := cnU64, isParam := false, isConst := false }]
          [.assign (cnL 4) cnU64 (.constInt .w64 .unsigned false 0),
           .assign (cnL 5) cnU64 (.constInt .w64 .unsigned false 1),
           .assign { base := 1, projs := [.index cnU32 4] } cnU32
             (.constInt .w32 .unsigned false 0xFFFFFFFF),
           .assign { base := 1, projs := [.index cnU32 5] } cnU32
             (.constInt .w32 .unsigned false 0xFFFFFFFF),
           .assign (cnL 2) pPd
             (.ptrCast pPd
               (.addrOf { base := 1, projs := [.index cnU32 4] } pU32)),
           .zeroInit { base := 2, projs := [.deref] } (.record "Pd"),
           .assign (cnL 3) cnPUChar
             (.ptrCast cnPUChar
               (.addrOf { base := 1, projs := [.index cnU32 4] } pU32)),
           .assign (cnL 0) cnUChar
             (.readPlace { base := 3, projs := [.index cnUChar 5] } cnUChar)]))
      { args := [] } 12 = .fault .unsupported ∧
    -- 2. Same setup: reading `buf[0]` (`uint32_t`) after `*p = {}` faults UB
    --    (`.undefined`) on scrubbed padding bytes `1..3`, while
    --    `struct Pd s = {}; s.a = 1; return s.b;` succeeds (`0`).
    cppRun (cnProg cnPolicy [cnPadded]
        (cnBody [] cnU32
          [{ ty := cnU32, isParam := false, isConst := false },
           { ty := .array cnU32 2, isParam := false, isConst := false },
           { ty := pPd, isParam := false, isConst := false },
           { ty := cnU64, isParam := false, isConst := false },
           { ty := cnU64, isParam := false, isConst := false }]
          [.assign (cnL 3) cnU64 (.constInt .w64 .unsigned false 0),
           .assign (cnL 4) cnU64 (.constInt .w64 .unsigned false 1),
           .assign { base := 1, projs := [.index cnU32 3] } cnU32
             (.constInt .w32 .unsigned false 0xFFFFFFFF),
           .assign { base := 1, projs := [.index cnU32 4] } cnU32
             (.constInt .w32 .unsigned false 0xFFFFFFFF),
           .assign (cnL 2) pPd
             (.ptrCast pPd
               (.addrOf { base := 1, projs := [.index cnU32 3] } pU32)),
           .zeroInit { base := 2, projs := [.deref] } (.record "Pd"),
           .assign (cnL 0) cnU32
             (.readPlace { base := 1, projs := [.index cnU32 3] } cnU32)]))
      { args := [] } 11 = .fault .undefined ∧
    (∃ m, cppRun (cnProg cnPolicy [cnPadded]
            (cnBody [] cnI32
              [{ ty := cnI32, isParam := false, isConst := false },
               { ty := .record "Pd", isParam := false, isConst := false }]
              [.zeroInit (cnL 1) (.record "Pd"),
               .assign { base := 1, projs := [.field "Pd" 0 cnU8] } cnU8
                 (.constInt .w8 .unsigned false 1),
               .assign (cnL 0) cnI32
                 (.readPlace { base := 1, projs := [.field "Pd" 1 cnI32] }
                   cnI32)]))
            { args := [] } 7 =
            .done (.returned { ret := .int .w32 .signed 0, mem := m })) ∧
    -- 3a. Control: aligned `uint32_t buf[2] = {}; Pd *p = (Pd *)&buf[0];`
    --     casts cleanly (`alignBytes = 4`) and `buf[0]` reads `0` before store.
    (∃ m, cppRun (cnProg cnPolicy [cnPadded]
            (cnBody [] cnU32
              [{ ty := cnU32, isParam := false, isConst := false },
               { ty := .array cnU32 2, isParam := false, isConst := false },
               { ty := pPd, isParam := false, isConst := false },
               { ty := cnU64, isParam := false, isConst := false }]
              [.zeroInit (cnL 1) (.array cnU32 2),
               .assign (cnL 3) cnU64 (.constInt .w64 .unsigned false 0),
               .assign (cnL 2) pPd
                 (.ptrCast pPd
                   (.addrOf { base := 1, projs := [.index cnU32 3] } pU32)),
               .assign (cnL 0) cnU32
                 (.readPlace { base := 1, projs := [.index cnU32 3] } cnU32)]))
            { args := [] } 8 =
            .done (.returned { ret := .int .w32 .unsigned 0, mem := m })) ∧
    -- 3b. `p->a = 1` on `Pd *p = (Pd *)&buf[0]` clobbers bytes `1..3` so
    --     reading `buf[0]` (`uint32_t`) faults UB (`.undefined`).
    cppRun (cnProg cnPolicy [cnPadded]
        (cnBody [] cnU32
          [{ ty := cnU32, isParam := false, isConst := false },
           { ty := .array cnU32 2, isParam := false, isConst := false },
           { ty := pPd, isParam := false, isConst := false },
           { ty := cnU64, isParam := false, isConst := false }]
          [.zeroInit (cnL 1) (.array cnU32 2),
           .assign (cnL 3) cnU64 (.constInt .w64 .unsigned false 0),
           .assign (cnL 2) pPd
             (.ptrCast pPd
               (.addrOf { base := 1, projs := [.index cnU32 3] } pU32)),
           .assign { base := 2, projs := [.deref, .field "Pd" 0 cnU8] } cnU8
             (.constInt .w8 .unsigned false 1),
           .assign (cnL 0) cnU32
             (.readPlace { base := 1, projs := [.index cnU32 3] } cnU32)]))
      { args := [] } 9 = .fault .undefined ∧
    -- 4a. Nested store `o->in2.a = 1` on `Outer *o = (Outer *)&buf[0]`
    --     clobbers padding inside `o->in1` (`buf[0]` bytes `1..3`) too.
    cppRun (cnProg cnPolicy [cnPadded, recOuter]
        (cnBody [] cnU32
          [{ ty := cnU32, isParam := false, isConst := false },
           { ty := .array cnU32 4, isParam := false, isConst := false },
           { ty := pOuter, isParam := false, isConst := false },
           { ty := cnU64, isParam := false, isConst := false }]
          [.zeroInit (cnL 1) (.array cnU32 4),
           .assign (cnL 3) cnU64 (.constInt .w64 .unsigned false 0),
           .assign (cnL 2) pOuter
             (.ptrCast pOuter
               (.addrOf { base := 1, projs := [.index cnU32 3] } pU32)),
           .assign { base := 2,
                     projs := [.deref, .field "Outer" 1 (.record "Pd"),
                               .field "Pd" 0 cnU8] } cnU8
             (.constInt .w8 .unsigned false 1),
           .assign (cnL 0) cnU32
             (.readPlace { base := 1, projs := [.index cnU32 3] } cnU32)]))
      { args := [] } 9 = .fault .undefined ∧
    -- 4b. Bit-field store `p->bf = 7` on `BF8P *p = (BF8P *)&buf[0]` also
    --     clobbers enclosing record padding (`buf[0]` bytes `1..3`).
    cppRun (cnProg cnPolicy [recBF8Pad]
        (cnBody [] cnU32
          [{ ty := cnU32, isParam := false, isConst := false },
           { ty := .array cnU32 2, isParam := false, isConst := false },
           { ty := pBF8P, isParam := false, isConst := false },
           { ty := cnU64, isParam := false, isConst := false }]
          [.zeroInit (cnL 1) (.array cnU32 2),
           .assign (cnL 3) cnU64 (.constInt .w64 .unsigned false 0),
           .assign (cnL 2) pBF8P
             (.ptrCast pBF8P
               (.addrOf { base := 1, projs := [.index cnU32 3] } pU32)),
           .assign { base := 2,
                     projs := [.deref, .bitfield "BF8P" 0 0 8 false] }
             cnU8 (.constInt .w8 .unsigned false 7),
           .assign (cnL 0) cnU32
             (.readPlace { base := 1, projs := [.index cnU32 3] } cnU32)]))
      { args := [] } 9 = .fault .undefined ∧
    -- 5. Uninitialized `BFP s; s.b = 42;` succeeds, while `BFP s = {};` (which
    --    has a mixed bit-field/padding byte) fails closed with `.unsupported`
    --    on both read and write rather than falsely faulting `.undefined`.
    (∃ m, cppRun (cnProg cnPolicy [recBFPad]
            (cnBody [] cnI32
              [{ ty := cnI32, isParam := false, isConst := false },
               { ty := .record "BFP", isParam := false, isConst := false }]
              [.assign { base := 1, projs := [.field "BFP" 1 cnI32] } cnI32
                 (cnC 42),
               .assign (cnL 0) cnI32
                 (.readPlace { base := 1, projs := [.field "BFP" 1 cnI32] }
                   cnI32)]))
            { args := [] } 6 =
            .done (.returned { ret := .int .w32 .signed 42, mem := m })) ∧
    cppRun (cnProg cnPolicy [recBFPad]
        (cnBody [] cnU8
          [{ ty := cnU8, isParam := false, isConst := false },
           { ty := .record "BFP", isParam := false, isConst := false }]
          [.zeroInit (cnL 1) (.record "BFP"),
           .assign (cnL 0) cnU8
             (.readPlace { base := 1, projs := [.bitfield "BFP" 0 0 3 false] }
               cnU8)]))
      { args := [] } 6 = .fault .unsupported ∧
    cppRun (cnProg cnPolicy [recBFPad]
        (cnBody [] .void
          [{ ty := .void, isParam := false, isConst := false },
           { ty := .record "BFP", isParam := false, isConst := false }]
          [.zeroInit (cnL 1) (.record "BFP"),
           .assign { base := 1, projs := [.bitfield "BFP" 0 0 3 false] } cnU8
             (.constInt .w8 .unsigned false 5)]))
      { args := [] } 6 = .fault .unsupported :=
  ⟨rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl, rfl, ⟨_, rfl⟩, rfl, rfl⟩

/-- Canaries verifying fail-closed `.addrOf` and `.ptrCast` on padded records
(`&s.b` and `(int32_t *)&s` on `Pd`, `&o.in2` on `Outer`, `&s.b` on `BFP` vs.
padding-free `&w.b` and `(int32_t *)&w`), `sizeBytes % alignBytes == 0` record
admission, and `.zeroInit` type-check precedence on initialized `const` locals.
-/
theorem canary_r6_padded_addrof_and_hygiene :
    let u8Ty : CppTy := .int .w8 .unsigned false
    let pPd : CppTy := .ptr (.record "Pd") false false false
    let pW : CppTy := .ptr (.record "W") false false false
    let recOuter : CppRecordDef :=
      { recordId := "Outer", isUnion := false, sizeBytes := 16, alignBytes := 4,
        fields := [{ name := "in1", offsetBits := 0, bitWidth := none,
                     ty := .record "Pd", isConst := false },
                   { name := "in2", offsetBits := 64, bitWidth := none,
                     ty := .record "Pd", isConst := false }] }
    let recBFPad : CppRecordDef :=
      { recordId := "BFP", isUnion := false, sizeBytes := 8, alignBytes := 4,
        fields := [{ name := "a", offsetBits := 0, bitWidth := some 3,
                     ty := u8Ty, isConst := false },
                   { name := "b", offsetBits := 32, bitWidth := none,
                     ty := cnI32, isConst := false }] }
    let recBadSz : CppRecordDef :=
      { recordId := "BadSz", isUnion := false, sizeBytes := 6, alignBytes := 4,
        fields := [{ name := "a", offsetBits := 0, bitWidth := none,
                     ty := cnI32, isConst := false }] }
    -- 1. `&s.b` and `(int32_t *)&s` on `struct Pd s = {}` fail `.unsupported`.
    cppRun (cnProg cnPolicy [cnPadded]
        (cnBody [] cnPI32
          [{ ty := cnPI32, isParam := false, isConst := false },
           { ty := .record "Pd", isParam := false, isConst := false }]
          [.zeroInit (cnL 1) (.record "Pd"),
           .assign (cnL 0) cnPI32
             (.addrOf { base := 1, projs := [.field "Pd" 1 cnI32] } cnPI32)]))
      { args := [] } 6 = .fault .unsupported ∧
    cppRun (cnProg cnPolicy [cnPadded]
        (cnBody [] cnPI32
          [{ ty := cnPI32, isParam := false, isConst := false },
           { ty := .record "Pd", isParam := false, isConst := false }]
          [.zeroInit (cnL 1) (.record "Pd"),
           .assign (cnL 0) cnPI32
             (.ptrCast cnPI32 (.addrOf (cnL 1) pPd))]))
      { args := [] } 6 = .fault .unsupported ∧
    -- 2. `&o.in2` on `struct Outer o = {}` fails closed with `.unsupported`.
    cppRun (cnProg cnPolicy [cnPadded, recOuter]
        (cnBody [] pPd
          [{ ty := pPd, isParam := false, isConst := false },
           { ty := .record "Outer", isParam := false, isConst := false }]
          [.zeroInit (cnL 1) (.record "Outer"),
           .assign (cnL 0) pPd
             (.addrOf { base := 1,
                        projs := [.field "Outer" 1 (.record "Pd")] } pPd)]))
      { args := [] } 6 = .fault .unsupported ∧
    -- 3. `&s.b` on `struct BFP s` fails closed with `.unsupported`.
    cppRun (cnProg cnPolicy [recBFPad]
        (cnBody [] cnPI32
          [{ ty := cnPI32, isParam := false, isConst := false },
           { ty := .record "BFP", isParam := false, isConst := false }]
          [.assign (cnL 0) cnPI32
             (.addrOf { base := 1, projs := [.field "BFP" 1 cnI32] } cnPI32)]))
      { args := [] } 5 = .fault .unsupported ∧
    -- 4. Control: `int32_t *bp = &w.b; *bp = 42; *(int32_t *)&w = 7;` on
    --    padding-free `struct W` succeeds and returns `42`.
    (∃ m, cppRun (cnProg cnPolicy [cnW]
            (cnBody [] cnI32
              [{ ty := cnI32, isParam := false, isConst := false },
               { ty := .record "W", isParam := false, isConst := false },
               { ty := cnPI32, isParam := false, isConst := false },
               { ty := cnPI32, isParam := false, isConst := false }]
              [.zeroInit (cnL 1) (.record "W"),
               .assign (cnL 2) cnPI32
                 (.addrOf { base := 1, projs := [.field "W" 1 cnI32] } cnPI32),
               .assign { base := 2, projs := [.deref] } cnI32 (cnC 42),
               .assign (cnL 3) cnPI32
                 (.ptrCast cnPI32 (.addrOf (cnL 1) pW)),
               .assign { base := 3, projs := [.deref] } cnI32 (cnC 7),
               .assign (cnL 0) cnI32
                 (.readPlace { base := 1, projs := [.field "W" 1 cnI32] }
                   cnI32)]))
            { args := [] } 10 =
            .done (.returned { ret := .int .w32 .signed 42, mem := m })) ∧
    -- 5. Record with `sizeBytes % alignBytes != 0` (`6 % 4 != 0`) is rejected.
    cppRecordsValid cnPolicy [recBadSz] = false ∧
    -- 6. Ill-typed `.zeroInit` on an initialized `const` aggregate local steps
    --    to `.fault .unsupported` rather than `.fault .undefined`.
    cppRun (cnProg cnPolicy [cnW, cnTA]
        (cnBody [] .void
          [{ ty := .void, isParam := false, isConst := false },
           { ty := .record "W", isParam := false, isConst := false },
           { ty := .record "W", isParam := false, isConst := true }]
          [.zeroInit (cnL 1) (.record "W"),
           .assign (cnL 2) (.record "W") (cnR 1 (.record "W")),
           .zeroInit (cnL 2) (.record "TA")]))
      { args := [] } 6 = .fault .unsupported :=
  ⟨rfl, rfl, rfl, rfl, ⟨_, rfl⟩, rfl, rfl⟩

/-- Canaries verifying converted-RHS overlap checks, LP64 `PTRDIFF_MAX`
(`< 2^63`) object/displacement bounds, power-of-two `alignBytes` and bounded
byte-provenance IDs, and `defaultCppModelGaps` disclosures. -/
theorem canary_r7_overlap_cast_and_ptrdiff_max :
    let cnU32 : CppTy := .int .w32 .unsigned false
    let pU32 : CppTy := .ptr cnU32 false false false
    let pU64 : CppTy := .ptr cnU64 false false false
    let recWrap : CppRecordDef :=
      { recordId := "Wrap", isUnion := false, sizeBytes := 4, alignBytes := 4,
        fields := [{ name := "a", offsetBits := 0, bitWidth := none,
                     ty := cnI32, isConst := false }] }
    let smallMem : CppMemory :=
      { allocs := [{ allocId := 1, sizeBytes := 8, alignBytes := 1,
                     live := true, isConst := false,
                     bytes := cppReplicate 8 (.data (UInt8.ofNat 0)),
                     baseAddr := 4096 }],
        nextAllocId := 2, nextAddr := 4112 }
    -- 1. Partial overlap `*p = *q` (`uint64_t *` at `+0` vs. `uint32_t *` at
    --    `+4`) wrapped in `.intCast` steps to `.fault .unsupported`.
    cppRun (cnProg cnPolicy []
        (cnBody [] .void
          [{ ty := .void, isParam := false, isConst := false },
           { ty := cnU64, isParam := false, isConst := false },
           { ty := pU64, isParam := false, isConst := false },
           { ty := pU32, isParam := false, isConst := false }]
          [.assign (cnL 1) cnU64 (.constInt .w64 .unsigned false 0),
           .assign (cnL 2) pU64 (.addrOf (cnL 1) pU64),
           .assign (cnL 3) pU32
             (.ptrCast pU32
               (.ptrAdd cnUChar cnPUChar
                 (.ptrCast cnPUChar (cnR 2 pU64))
                 (.constInt .w64 .unsigned false 4))),
           .assign { base := 2, projs := [.deref] } cnU64
             (.intCast .w32 .unsigned .w64 .unsigned false
               (.readPlace { base := 3, projs := [.deref] } cnU32))]))
      { args := [] } 8 = .fault .unsupported ∧
    -- 2. Exact overlap with distinct signedness (`*p_i32 = *p_u32`) and
    --    unforced-local `w.a = bit_cast<int32_t>(w)` step to `.unsupported`.
    cppRun (cnProg cnPolicy []
        (cnBody [] .void
          [{ ty := .void, isParam := false, isConst := false },
           { ty := cnI32, isParam := false, isConst := false },
           { ty := cnPI32, isParam := false, isConst := false },
           { ty := pU32, isParam := false, isConst := false }]
          [.assign (cnL 1) cnI32 (cnC 1),
           .assign (cnL 2) cnPI32 (.addrOf (cnL 1) cnPI32),
           .assign (cnL 3) pU32 (.ptrCast pU32 (cnR 2 cnPI32)),
           .assign { base := 2, projs := [.deref] } cnI32
             (.intCast .w32 .unsigned .w32 .signed false
               (.readPlace { base := 3, projs := [.deref] } cnU32))]))
      { args := [] } 8 = .fault .unsupported ∧
    cppRun (cnProg cnPolicy [recWrap]
        (cnBody [.record "Wrap"] .void
          [{ ty := .void, isParam := false, isConst := false },
           { ty := .record "Wrap", isParam := true, isConst := false }]
          [.assign { base := 1, projs := [.field "Wrap" 0 cnI32] } cnI32
             (.bitCast (.record "Wrap") cnI32 (cnR 1 (.record "Wrap")))]))
      { args := [.aggregate (cppReplicate 4 (.data (UInt8.ofNat 0)))] } 6 =
      .fault .unsupported ∧
    -- 3. Disjoint converted copy (`buf[0] = (uint64_t)*(uint32_t *)&buf[1]`)
    --    and arithmetic self-update (`*p = *p + 1`) succeed.
    (∃ m, cppRun (cnProg cnPolicy []
            (cnBody [] cnU64
              [{ ty := cnU64, isParam := false, isConst := false },
               { ty := .array cnU64 2, isParam := false, isConst := false },
               { ty := pU64, isParam := false, isConst := false },
               { ty := pU32, isParam := false, isConst := false },
               { ty := cnU64, isParam := false, isConst := false },
               { ty := cnU64, isParam := false, isConst := false }]
              [.zeroInit (cnL 1) (.array cnU64 2),
               .assign (cnL 4) cnU64 (.constInt .w64 .unsigned false 0),
               .assign (cnL 5) cnU64 (.constInt .w64 .unsigned false 1),
               .assign (cnL 2) pU64
                 (.addrOf { base := 1, projs := [.index cnU64 4] } pU64),
               .assign (cnL 3) pU32
                 (.ptrCast pU32
                   (.addrOf { base := 1, projs := [.index cnU64 5] } pU64)),
               .assign { base := 2, projs := [.deref] } cnU64
                 (.intCast .w32 .unsigned .w64 .unsigned false
                   (.readPlace { base := 3, projs := [.deref] } cnU32)),
               .assign { base := 2, projs := [.deref] } cnU64
                 (.binary .add cnU64
                   (.readPlace { base := 2, projs := [.deref] } cnU64)
                   (.constInt .w64 .unsigned false 1)),
               .assign (cnL 0) cnU64
                 (.readPlace { base := 2, projs := [.deref] } cnU64)]))
            { args := [] } 12 =
            .done (.returned { ret := .int .w64 .unsigned 1, mem := m })) ∧
    -- 4. Objects/arrays `>= 2^63` bytes, `ptrAdd` displacements `>= 2^63`,
    --    non-power-of-two `alignBytes`, and forged `.ptrFrag` IDs fail closed.
    cppTySize? cnPolicy [] (.array cnUChar (Nat.pow 2 63)) = none ∧
    cppBodyAdmitted (cnProg cnPolicy [] cnIncBody)
      (cnBody [] .void
        [{ ty := .void, isParam := false, isConst := false },
         { ty := .array cnUChar (Nat.pow 2 63), isParam := false,
           isConst := false }] []) =
      false ∧
    cppRun (cnProg cnPolicy []
        (cnBody [] .void
          [{ ty := .void, isParam := false, isConst := false },
           { ty := .array cnUChar (Nat.pow 2 63), isParam := false,
             isConst := false }] []))
      { args := [] } 2 = .fault .unsupported ∧
    ptrAddOffset cnPolicy [] smallMem cnUChar (.ptr (some 1) 4096 none)
      (.int .w64 .unsigned (Nat.pow 2 63)) = .error .undefined ∧
    ptrAddOffset cnPolicy [] smallMem cnUChar (.ptr (some 1) 4096 none)
      (.int .w64 .signed (Nat.pow 2 63)) = .error .undefined ∧
    validCppMemory
      { allocs := [{ allocId := 1, sizeBytes := 6, alignBytes := 3,
                     live := true, isConst := false,
                     bytes := cppReplicate 6 (.data (UInt8.ofNat 0)),
                     baseAddr := 4095 }],
        nextAllocId := 2, nextAddr := 4112 } = false ∧
    validCppMemory
      { allocs := [{ allocId := 1, sizeBytes := 8, alignBytes := 8,
                     live := true, isConst := false,
                     bytes := encodePtrBytesAux cnI32 (some 2) 4112 none 0 8,
                     baseAddr := 4096 }],
        nextAllocId := 2, nextAddr := 4112 } = false ∧
    -- 5. `defaultCppModelGaps` discloses caller pointer aliasing, Clang AST
    --    lowering, and compiler policy flags.
    DisclosedGap.callerRawPtrAliasing "cpp_rung0_c11" ∈ defaultCppModelGaps ∧
    DisclosedGap.unverifiedDownstream "clang_ast_lowering" ∈
      defaultCppModelGaps ∧
    DisclosedGap.unverifiedDownstream "cpp_lang_policy_flags" ∈
      defaultCppModelGaps :=
  ⟨rfl, rfl, rfl, ⟨_, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   List.Mem.tail _ (List.Mem.head _),
   List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),
   List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩

end Anneal.CppEquivCanaries

end
