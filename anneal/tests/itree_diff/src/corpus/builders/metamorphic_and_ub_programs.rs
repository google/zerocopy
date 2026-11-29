// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Metamorphic helper-DAG bodies and synthetic UB Lean programs.

pub(in super::super) fn lean_body_pipeline_two_helpers() -> String {
    r#"{
      argumentCount := 2,
      locals := [.int .i32 false, .int .i32 false, .int .i32 false, .int .i32 false],
      basicBlocks := [
        { statements := [],
          terminator := .call 1
            [.copy ⟨1, []⟩, .constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 12)⟩]
            ⟨3, []⟩ (some 1) .continue_ },
        { statements := [],
          terminator := .call 2 [.copy ⟨3, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 2) .continue_ },
        { statements := [], terminator := .return_ }
      ]
    }"#
    .to_string()
}

pub(in super::super) fn lean_body_diamond_helper_dag() -> String {
    r#"{
      argumentCount := 1,
      locals := [.int .i32 false, .int .i32 false, .int .i32 false, .int .i32 false],
      basicBlocks := [
        { statements := [],
          terminator := .call 1
            [.copy ⟨1, []⟩, .constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 5)⟩]
            ⟨2, []⟩ (some 1) .continue_ },
        { statements := [],
          terminator := .call 1
            [.copy ⟨1, []⟩, .constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 9)⟩]
            ⟨3, []⟩ (some 2) .continue_ },
        { statements := [],
          terminator := .call 2 [.copy ⟨2, []⟩, .copy ⟨3, []⟩] ⟨0, []⟩ (some 3) .continue_ },
        { statements := [], terminator := .return_ }
      ]
    }"#
    .to_string()
}

pub(in super::super) fn lean_body_conditional_helper_dispatch() -> String {
    r#"{
      argumentCount := 3,
      locals := [.int .i32 false, .int .i32 false, .int .i32 false, .int .i32 false],
      basicBlocks := [
        { statements := [],
          terminator := .switchInt (.copy ⟨1, []⟩) ⟨[(BitVec.ofNat 128 0, 1)], 2⟩ },
        { statements := [],
          terminator := .call 1 [.copy ⟨2, []⟩, .copy ⟨3, []⟩] ⟨0, []⟩ (some 3) .continue_ },
        { statements := [],
          terminator := .call 2 [.copy ⟨2, []⟩, .copy ⟨3, []⟩] ⟨0, []⟩ (some 3) .continue_ },
        { statements := [], terminator := .return_ }
      ]
    }"#
    .to_string()
}

pub(in super::super) fn lean_body_stateful_counter_pair() -> String {
    r#"{
      argumentCount := 2,
      locals := [.int .i32 false, .int .i32 false, .int .i32 false, .int .i32 false, .int .i32 false],
      basicBlocks := [
        { statements := [],
          terminator := .call 1 [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨3, []⟩ (some 1) .continue_ },
        { statements := [
            .assign ⟨4, []⟩ (.binaryOp .add (.copy ⟨2, []⟩)
              (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 1)⟩))
          ],
          terminator := .call 1 [.copy ⟨3, []⟩, .copy ⟨4, []⟩] ⟨0, []⟩ (some 2) .continue_ },
        { statements := [], terminator := .return_ }
      ]
    }"#
    .to_string()
}

pub(in super::super) fn lean_body_recursive_depth_2_unroll() -> String {
    r#"{
      argumentCount := 2,
      locals := [.int .i32 false, .int .i32 false, .int .i32 false, .int .i32 false, .int .i32 false],
      basicBlocks := [
        { statements := [],
          terminator := .call 1 [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨3, []⟩ (some 1) .continue_ },
        { statements := [],
          terminator := .switchInt (.copy ⟨1, []⟩) ⟨[(BitVec.ofNat 128 0, 2)], 3⟩ },
        { statements := [
            .assign ⟨4, []⟩ (.use (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 0)⟩))
          ],
          terminator := .goto 4 },
        { statements := [
            .assign ⟨4, []⟩ (.binaryOp .sub (.copy ⟨1, []⟩)
              (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 1)⟩))
          ],
          terminator := .goto 4 },
        { statements := [],
          terminator := .call 1 [.copy ⟨4, []⟩, .copy ⟨3, []⟩] ⟨0, []⟩ (some 5) .continue_ },
        { statements := [], terminator := .return_ }
      ]
    }"#
    .to_string()
}

pub(in super::super) fn lean_prog_unreachable_ub() -> String {
    r#"{
      bodies := [
        {
          argumentCount := 1,
          locals := [.int .i32 false, .int .i32 false],
          basicBlocks := [
            { statements := [],
              terminator := .switchInt (.copy ⟨1, []⟩) ⟨[(BitVec.ofNat 128 0, 1)], 2⟩ },
            { statements := [],
              terminator := .unreachable },
            { statements := [
                .assign ⟨0, []⟩ (.binaryOp .add (.copy ⟨1, []⟩)
                  (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 1)⟩))
              ],
              terminator := .return_ }
          ],
          identity := "unreachable_ub"
        }
      ],
      entryDefId := 0,
      pointerWidthBits := 64,
      mirProfileVersion := 1,
      scope := .unit
    }"#
    .to_string()
}

pub(in super::super) fn lean_prog_shl_unchecked_ub() -> String {
    r#"{
      bodies := [
        {
          argumentCount := 2,
          locals := [.int .i32 false, .int .i32 false, .int .i32 false],
          basicBlocks := [
            { statements := [
                .assign ⟨0, []⟩ (.binaryOp .shlUnchecked (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
              ],
              terminator := .return_ }
          ],
          identity := "shift_overflow_ub"
        }
      ],
      entryDefId := 0,
      pointerWidthBits := 64,
      mirProfileVersion := 1,
      scope := .unit
    }"#
    .to_string()
}
