// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Negative `"spec-preflight"` vectors for `set_option` and tactics.

pub(super) const VECTORS: &[(&str, &str, &str)] = &[
    (
        "opt-skip-kernel",
        "set_option debug.skipKernelTC true\n",
        "unsupported option debug.skipKernelTC",
    ),
    ("opt-non-num", "set_option maxHeartbeats true\n", "requires a numeric literal"),
    ("opt-non-bool", "set_option linter.unusedVariables 1\n", "requires a boolean literal"),
    (
        "term-opt-bad",
        "def x : Nat := set_option debug.skipKernelTC true in 0\n",
        "unsupported option debug.skipKernelTC",
    ),
    ("tactic-sorry", "theorem t : True := by sorry\n", "unsupported tactic"),
    ("tactic-admit", "theorem t : True := by admit\n", "unsupported tactic"),
    ("tactic-native-decide", "theorem t : 1 = 1 := by native_decide\n", "unsupported tactic"),
    (
        "tactic-decide-native",
        "theorem t : 1 = 1 := by decide +native\n",
        "unsupported decide config option native",
    ),
    (
        "tactic-decide-valcfg",
        "theorem t : 1 = 1 := by decide (config := { native := true })\n",
        "unsupported decide config",
    ),
    ("tactic-bv-decide", "theorem t : true = true := by bv_decide\n", "unsupported tactic"),
    ("tactic-grind", "theorem t : 1 = 1 := by grind\n", "unsupported tactic"),
    ("tactic-rfl-prime", "theorem t : 1 = 1 := by rfl'\n", "unsupported tactic"),
    ("tactic-run-tac", "theorem t : True := by run_tac pure ()\n", "unsupported tactic"),
    ("tactic-open", "theorem t : True := by open Nat in trivial\n", "unsupported tactic"),
    (
        "tactic-set-option",
        "theorem t : True := by set_option maxHeartbeats 1 in trivial\n",
        "unsupported tactic",
    ),
    ("tactic-conv", "theorem t : 1 = 1 := by conv => rfl\n", "unsupported tactic"),
];
