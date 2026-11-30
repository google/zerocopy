// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Undefined Behavior fault classification, cause compatibility matching, and
//! [`ExpectedUbSpec`] definitions.

use super::*;

/// Normalized Undefined Behavior cause category used to verify that two
/// authorities reporting [`TerminalOutcome::FaultUb`] faulted for compatible
/// semantic reasons (preventing an earlier unrelated UB in Miri from silently
/// matching a later UB in Lean or `anneal-mir-eval`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum UbFaultClass {
    /// Invalid scheduled boundary return payload (`ReturnBytes` bit pattern or
    /// byte length rejected before resuming caller).
    ScheduledReturnDecode,
    /// Execution entered `unreachable_unchecked` or
    /// `TerminatorKind.unreachable`, unwound into `UnwindAction.unreachable` or
    /// a `nounwind` frame, or returned from a diverging `!` call.
    UnreachableOrNoUnwind,
    /// Unchecked shift overflow (`unchecked_shl` / `unchecked_shr` /
    /// `.shlUnchecked` / `.shrUnchecked`).
    UncheckedShiftOverflow,
    /// Unchecked integer arithmetic overflow (`unchecked_add`/`sub`/`mul`) or
    /// division/remainder UB (division by zero or `MIN / -1`).
    UncheckedArithOrDivOverflow,
    /// Pointer dereference, alignment, null, out-of-bounds, provenance,
    /// deallocation, or borrow-stack / Tree Borrows violation.
    PointerOrMemoryAccess,
    /// Invalid scalar/enum/bool/char bit pattern, uninitialized read, or dead
    /// local access outside scheduled return decoding.
    InvalidValueOrUninit,
    /// Uncategorized / synthetic UB diagnostic.
    Unclassified,
}

fn extract_rust_scheduled_decode_callee(detail: &str) -> Option<&str> {
    if let Some(rest) = detail.strip_prefix("callee `")
        && let Some((callee, reason)) = rest.split_once("` scheduled ReturnBytes invalid: ")
        && !callee.is_empty()
        && !reason.trim().is_empty()
    {
        return Some(callee);
    }
    None
}

/// Return `true` only when `detail` matches the standalone Rust/Miri harness
/// `anneal_rt::ScheduleDecodeFailed` message emitted on zero-exit
/// `ANNEAL_ITREE_TRACE_JSON` `fault_ub` output.
pub fn is_rust_scheduled_return_decode_fault(detail: &str) -> bool {
    extract_rust_scheduled_decode_callee(detail).is_some()
}

fn extract_scheduled_decode_callee(detail: &str) -> Option<&str> {
    if let Some(callee) = extract_rust_scheduled_decode_callee(detail) {
        return Some(callee);
    }
    if let Some(callee) = detail.strip_prefix("invalid scheduled ReturnBytes for ") {
        let trimmed = callee.trim();
        if !trimmed.is_empty() {
            return Some(trimmed);
        }
    }
    None
}

/// Normalize a Miri, Lean `ITreeDriver`, `anneal-mir-eval`, or standalone Rust
/// harness `FaultUb` diagnostic into a canonical [`UbFaultClass`].
pub fn classify_ub_fault_detail(detail: &str) -> UbFaultClass {
    let lower = detail.to_ascii_lowercase();
    if lower.contains("scheduled returnbytes") {
        UbFaultClass::ScheduledReturnDecode
    } else if lower.contains("unreachable")
        || lower.contains("does not allow unwinding")
        || lower.contains("from diverging call")
    {
        UbFaultClass::UnreachableOrNoUnwind
    } else if lower.contains("overflowing shift")
        || lower.contains("unchecked_shl")
        || lower.contains("unchecked_shr")
        || lower.contains("unchecked shift")
        || lower.contains("shift overflow")
    {
        UbFaultClass::UncheckedShiftOverflow
    } else if lower.contains("unchecked_add")
        || lower.contains("unchecked_sub")
        || lower.contains("unchecked_mul")
        || lower.contains("unchecked arithmetic")
        || lower.contains("unchecked signed arithmetic")
        || lower.contains("unchecked unsigned arithmetic")
        || lower.contains("overflowing arithmetic")
        || lower.contains("division by zero")
        || lower.contains("dividing by zero")
        || lower.contains("remainder by zero")
        || lower.contains("divisor of zero")
        || lower.contains("division or remainder")
        || lower.contains("min / -1")
        || lower.contains("overflow in signed")
    {
        UbFaultClass::UncheckedArithOrDivOverflow
    } else if lower.contains("dereferencing pointer")
        || lower.contains("pointer dereference")
        || lower.contains("pointer arithmetic")
        || lower.contains("pointer or memory access")
        || lower.contains("memory access")
        || lower.contains("memory read")
        || lower.contains("memory write")
        || lower.contains("misaligned")
        || lower.contains("with alignment")
        || lower.contains("null pointer")
        || lower.contains("dangling")
        || lower.contains("use-after-free")
        || lower.contains("deallocating")
        || lower.contains("immutable allocation")
        || lower.contains("out-of-bounds")
        || lower.contains("borrow stack")
        || lower.contains("tree borrows")
        || lower.contains("is forbidden")
        || lower.contains("copy_nonoverlapping")
        || lower.contains("overlapping memory copy")
    {
        UbFaultClass::PointerOrMemoryAccess
    } else if lower.contains("constructing invalid value")
        || lower.contains("using uninitialized")
        || lower.contains("uninitialized")
        || lower.contains("dead local")
        || lower.contains("dead _0")
        || lower.contains("dead destination")
        || lower.contains("entry argument bit-validity")
        || lower.contains("invalid boolean")
        || lower.contains("invalid char")
        || lower.contains("surrogate")
        || lower.contains("invalid ordering")
        || lower.contains("invalid fieldless enum")
        || lower.contains("invalid tag")
        || lower.contains("invalid discriminant")
        || lower.contains("invalid value")
        || lower.contains("validation failure")
        || lower.contains("writeplace undefined")
        || lower.contains("call argument eval undefined")
        || lower.contains("assert condition undefined")
    {
        UbFaultClass::InvalidValueOrUninit
    } else {
        UbFaultClass::Unclassified
    }
}

/// Return `true` only when two `FaultUb` diagnostics denote compatible UB fault
/// causes (matching [`UbFaultClass`] and, for `ScheduledReturnDecode`, matching
/// callee identity whenever both diagnostics name a callee; `Unclassified`
/// strings match only identical non-empty synthetic tokens and never match a
/// classified UB category).
pub fn ub_fault_causes_compatible(ref_detail: &str, cand_detail: &str) -> bool {
    let c1 = classify_ub_fault_detail(ref_detail);
    let c2 = classify_ub_fault_detail(cand_detail);
    match (c1, c2) {
        (UbFaultClass::Unclassified, UbFaultClass::Unclassified) => {
            let t1 = ref_detail.trim();
            !t1.is_empty() && t1 == cand_detail.trim()
        }
        (UbFaultClass::ScheduledReturnDecode, UbFaultClass::ScheduledReturnDecode) => {
            if let (Some(cal1), Some(cal2)) = (
                extract_scheduled_decode_callee(ref_detail),
                extract_scheduled_decode_callee(cand_detail),
            ) {
                cal1 == cal2
            } else {
                true
            }
        }
        (a, b) if a != UbFaultClass::Unclassified && b != UbFaultClass::Unclassified => a == b,
        _ => false,
    }
}

/// Expected Undefined Behavior fault cause and authority diagnostic markers
/// required on [`crate::spec::ExpectedCaseClass::UndefinedBehavior`] cases so
/// negative UB tests cannot pass for an unrelated fault.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExpectedUbSpec {
    pub class: UbFaultClass,
    pub miri_marker: String,
    #[serde(default)]
    pub lean_marker: Option<String>,
    #[serde(default)]
    pub lean_refusal_marker: Option<String>,
    #[serde(default)]
    pub mir_eval_marker: Option<String>,
}

impl ExpectedUbSpec {
    pub fn new(
        class: UbFaultClass,
        miri_marker: impl Into<String>,
        lean_marker: Option<&str>,
    ) -> Self {
        Self {
            class,
            miri_marker: miri_marker.into(),
            lean_marker: lean_marker.map(str::to_owned),
            lean_refusal_marker: None,
            mir_eval_marker: None,
        }
    }

    /// Require conservative Lean `CaptureRefused` outcomes on this UB case (or
    /// in `StrictVerbatim` when the spec also requires strict-mode refusal) to
    /// contain `marker` instead of accepting unrelated refusals.
    pub fn with_lean_refusal_marker(mut self, marker: impl Into<String>) -> Self {
        self.lean_refusal_marker = Some(marker.into());
        self
    }

    /// Require `anneal-mir-eval` `FaultUb` diagnostics to match `marker`.
    pub fn with_mir_eval_marker(mut self, marker: impl Into<String>) -> Self {
        self.mir_eval_marker = Some(marker.into());
        self
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scheduled_return_decode_fault_and_callee_compatibility() {
        let rust_ext = "callee `ext_fn` scheduled ReturnBytes invalid: bad bool";
        let lean_ext = "invalid scheduled ReturnBytes for  ext_fn ";
        assert!(is_rust_scheduled_return_decode_fault(rust_ext));
        for bad in [
            "callee `` scheduled ReturnBytes invalid: bad",
            "callee `ext_fn` scheduled ReturnBytes invalid:   ",
            lean_ext,
        ] {
            assert!(!is_rust_scheduled_return_decode_fault(bad), "{bad}");
        }

        assert!(ub_fault_causes_compatible(rust_ext, lean_ext));
        assert!(!ub_fault_causes_compatible(
            rust_ext,
            "invalid scheduled ReturnBytes for other_fn"
        ));
        assert!(ub_fault_causes_compatible(rust_ext, "scheduled ReturnBytes decode failure"));
        assert!(ub_fault_causes_compatible(rust_ext, "invalid scheduled ReturnBytes for   "));
    }

    #[test]
    fn classify_ub_fault_detail_compatibility_and_expected_spec() {
        for (detail, expected) in [
            ("Scheduled ReturnBytes Decode", UbFaultClass::ScheduledReturnDecode),
            ("Entered UNREACHABLE_UNCHECKED", UbFaultClass::UnreachableOrNoUnwind),
            ("OverFlowing Shift Left", UbFaultClass::UncheckedShiftOverflow),
            ("Division By Zero", UbFaultClass::UncheckedArithOrDivOverflow),
            ("Dangling Pointer Dereference", UbFaultClass::PointerOrMemoryAccess),
            ("Constructing Invalid Value", UbFaultClass::InvalidValueOrUninit),
            ("Synthetic_UB_Token", UbFaultClass::Unclassified),
        ] {
            assert_eq!(classify_ub_fault_detail(detail), expected, "{detail}");
        }

        assert!(ub_fault_causes_compatible(" custom_ub ", "custom_ub"));
        assert!(ub_fault_causes_compatible("division by zero", "MIN / -1"));
        for (lhs, rhs) in [
            ("", ""),
            ("   ", "   "),
            ("custom_a", "custom_b"),
            ("custom_ub", "division by zero"),
            ("division by zero", "dangling pointer"),
        ] {
            assert!(!ub_fault_causes_compatible(lhs, rhs), "{lhs:?} vs {rhs:?}");
        }

        let spec =
            ExpectedUbSpec::new(UbFaultClass::PointerOrMemoryAccess, "dangling", Some("pointer"))
                .with_lean_refusal_marker("unsupported ptr")
                .with_mir_eval_marker("mem_ub");
        assert_eq!(spec.lean_marker.as_deref(), Some("pointer"));
        assert_eq!(spec.lean_refusal_marker.as_deref(), Some("unsupported ptr"));
        assert_eq!(spec.mir_eval_marker.as_deref(), Some("mem_ub"));
    }
}
