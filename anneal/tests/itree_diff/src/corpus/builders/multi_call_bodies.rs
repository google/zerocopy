// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Multi-call Lean `Trusted.MirAst.Body` templates for Category 4 corpus cases.

// ---------------------------------------------------------------------------
// Lean `Trusted.MirAst.Body` definitions for multi-call callers whose callees
// are REAL `anneal-rustc-capture` captured MIR bodies at indices 1, 2, ...
// ---------------------------------------------------------------------------

pub(in super::super) fn lean_body_call_once_and_postprocess() -> String {
    r#"{
      argumentCount := 2,
      locals := [.int .i32 false, .int .i32 false, .int .i32 false, .int .i32 false],
      basicBlocks := [
        { statements := [],
          terminator := .call 1 [.copy ⟨1, []⟩] ⟨3, []⟩ (some 1) .continue_ },
        { statements := [
            .assign ⟨0, []⟩ (.binaryOp .add (.copy ⟨3, []⟩) (.copy ⟨2, []⟩))
          ],
          terminator := .return_ }
      ]
    }"#
    .to_string()
}

pub(in super::super) fn lean_body_call_twice_sequential() -> String {
    r#"{
      argumentCount := 2,
      locals := [.int .i32 false, .int .i32 false, .int .i32 false, .int .i32 false, .int .i32 false],
      basicBlocks := [
        { statements := [],
          terminator := .call 1 [.copy ⟨1, []⟩] ⟨3, []⟩ (some 1) .continue_ },
        { statements := [
            .assign ⟨4, []⟩ (.binaryOp .add (.copy ⟨3, []⟩) (.copy ⟨2, []⟩))
          ],
          terminator := .call 1 [.copy ⟨4, []⟩] ⟨0, []⟩ (some 2) .continue_ },
        { statements := [], terminator := .return_ }
      ]
    }"#
    .to_string()
}

pub(in super::super) fn lean_body_call_in_branch_arms() -> String {
    r#"{
      argumentCount := 3,
      locals := [.int .i32 false, .int .i32 false, .int .i32 false, .int .i32 false, .int .i32 false],
      basicBlocks := [
        { statements := [
            .assign ⟨4, []⟩ (.binaryOp .bitAnd (.copy ⟨1, []⟩)
              (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 1)⟩))
          ],
          terminator := .switchInt (.copy ⟨4, []⟩) ⟨[(BitVec.ofNat 128 0, 1)], 2⟩ },
        { statements := [],
          terminator := .call 1 [.copy ⟨2, []⟩] ⟨0, []⟩ (some 3) .continue_ },
        { statements := [],
          terminator := .call 2 [.copy ⟨2, []⟩, .copy ⟨3, []⟩] ⟨0, []⟩ (some 3) .continue_ },
        { statements := [], terminator := .return_ }
      ]
    }"#
    .to_string()
}

pub(in super::super) fn lean_body_call_in_bounded_loop_3x() -> String {
    r#"{
      argumentCount := 1,
      locals := [.int .i32 false, .int .i32 false, .int .i32 false, .int .i32 false],
      basicBlocks := [
        { statements := [],
          terminator := .call 1 [.copy ⟨1, []⟩] ⟨2, []⟩ (some 1) .continue_ },
        { statements := [],
          terminator := .call 1 [.copy ⟨2, []⟩] ⟨3, []⟩ (some 2) .continue_ },
        { statements := [],
          terminator := .call 1 [.copy ⟨3, []⟩] ⟨0, []⟩ (some 3) .continue_ },
        { statements := [], terminator := .return_ }
      ]
    }"#
    .to_string()
}

pub(in super::super) fn lean_body_call_bool_oracle_select() -> String {
    r#"{
      argumentCount := 3,
      locals := [.int .i32 false, .int .i32 false, .int .i32 false, .int .i32 false, .bool],
      basicBlocks := [
        { statements := [],
          terminator := .call 1 [.copy ⟨1, []⟩] ⟨4, []⟩ (some 1) .continue_ },
        { statements := [],
          terminator := .switchInt (.copy ⟨4, []⟩) ⟨[(BitVec.ofNat 128 0, 3)], 2⟩ },
        { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩))],
          terminator := .return_ },
        { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨3, []⟩))],
          terminator := .return_ }
      ]
    }"#
    .to_string()
}

pub(in super::super) fn lean_prog_unwind_cleanup() -> String {
    r#"{
      bodies := [
        {
          argumentCount := 2,
          locals := [.int .i32 false, .int .i32 false, .int .i32 false, .int .i32 false],
          basicBlocks := [
            { statements := [.storageLive 3],
              terminator := .call 1 [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨3, []⟩ (some 1) (.cleanup 2) },
            { statements := [
                .assign ⟨0, []⟩ (.binaryOp .add (.copy ⟨3, []⟩)
                  (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 1)⟩))
              ],
              terminator := .return_ },
            { statements := [.nop, .storageDead 3],
              terminator := .unwindResume,
              cleanup := true }
          ],
          identity := "callee_panic_unwind_cleanup"
        },
        {
          argumentCount := 2,
          locals := [.int .i32 false, .int .i32 false, .int .i32 false],
          basicBlocks := [
            { statements := [
                .assign ⟨0, []⟩ (.binaryOp .add (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
              ],
              terminator := .return_ }
          ],
          identity := "ext_may_panic_u32"
        }
      ],
      entryDefId := 0,
      pointerWidthBits := 64,
      mirProfileVersion := 1,
      scope := .unit
    }"#
    .to_string()
}
