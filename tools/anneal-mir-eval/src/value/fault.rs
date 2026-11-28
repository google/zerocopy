// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Fault and undefined-behavior classifications.

use alloc::string::String;
use core::fmt;

use serde::{Deserialize, Serialize};

/// Operational fault classification matching `Trusted.MirSemantics.FaultKind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FaultKind {
    /// Modeled Rust Undefined Behavior.
    Undefined,
    /// Unmodeled MIR construct, type, invariant violation, or profile boundary.
    Unsupported,
}

impl fmt::Display for FaultKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Undefined => f.write_str("undefined"),
            Self::Unsupported => f.write_str("unsupported"),
        }
    }
}

/// Classification of an Undefined Behavior witness for replay gating.
///
/// Distinguishes concrete Rust/Miri Undefined Behavior from conservative
/// over-approximations documented in `Trusted.MirSemantics` so replay gates
/// never silently skip or misclassify model-only failures as confirmed Miri UB.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum WitnessClass {
    /// Concrete Rust/Miri Undefined Behavior expected to reproduce under Miri.
    ReplayableMiriUb,
    /// Conservative model-only or synthetic check that Miri does not
    /// necessarily reject as UB; must be reported as `model_only_unreplayed`.
    ModelOnlyUnreplayed,
}

impl fmt::Display for WitnessClass {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ReplayableMiriUb => f.write_str("replayable_miri_ub"),
            Self::ModelOnlyUnreplayed => f.write_str("model_only_unreplayed"),
        }
    }
}

/// Specific Undefined Behavior cause recorded on [`FaultDetail`] for replay
/// classification and diagnostics.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum UbClass {
    /// Integer division or remainder by zero.
    DivByZero,
    /// Signed integer `MIN / -1` or `MIN % -1` overflow.
    SignedDivOverflow,
    /// Unchecked arithmetic (`AddUnchecked`/`SubUnchecked`/`MulUnchecked`,
    /// `unchecked_*`) overflow or underflow.
    UncheckedArithOverflow,
    /// Unchecked shift amount outside `0..bit_width`.
    UncheckedShiftOverflow,
    /// Reached `Terminator::Unreachable`.
    UnreachableExecuted,
    /// Diverging call (`target = None`) returned to caller.
    DivergingCallReturned,
    /// Read or write of a storage-dead local.
    DeadLocalAccess,
    /// Read of an uninitialized local immediate slot.
    UninitLocalRead,
    /// Read of uninitialized memory bytes into a value requiring init bytes.
    UninitMemoryRead,
    /// Invalid scalar bit pattern decoded from memory (bool/char/enum).
    InvalidMemoryValue,
    /// Non-zero-sized access through a null or provenance-free pointer.
    NullOrNoProvPtrAccess,
    /// Non-zero-sized access or deallocation on an unknown or dead allocation.
    DanglingOrUnknownAllocAccess,
    /// Non-zero-sized memory access out of allocation bounds.
    OutOfBoundsMemoryAccess,
    /// Memory access violating ABI alignment.
    MisalignedMemoryAccess,
    /// Non-zero-sized write to an immutable allocation or via shared pointer.
    WriteToReadOnlyMemory,
    /// `BinOp::Offset` or `CoreCallOp::PtrAdd` overflow or out-of-bounds.
    PtrOffsetOverflowOrOob,
    /// `slice::get_unchecked` range out of bounds (`start > end || end > len`).
    SliceGetUncheckedOutOfBounds,
    /// Non-zero-sized `BackendRepr::Memory` or padded `Assign` copy with
    /// overlapping source and destination places (`copy_nonoverlapping` UB).
    OverlappingMemoryCopy,
    /// Invalid reference produced (null, unaligned, dangling, OOB, read-only).
    InvalidReferenceProduced,
    /// Returned references violate pairwise `&mut` span disjointness.
    OverlappingMutRefsReturned,
    /// Non-zero-sized reference to callee stack storage escaped across return.
    StackRefEscaped,
    /// Projection of `Option::Some` payload (`(.downcast 1).0`) on `None` for a
    /// non-`()` payload (reads uninitialized bytes or an invalid niche bit
    /// pattern in Rust/Miri).
    InactiveOptionPayloadRead,
    /// Conservative model-only: zero-byte offset on a dead or OOB provenance
    /// pointer (accepted by `rustc`/`Miri` `check_and_deref_ptr`).
    ZeroOffsetDeadOrOobPtr,
    /// Conservative model-only: zero-sized access via a null raw pointer
    /// (follows `core::ptr` docs; stricter than the Reference's ZST exception).
    ZstNullRawPtrDeref,
    /// Conservative model-only: zero-sized reference with provenance into a
    /// dead or OOB allocation (zero-size ranges never dangle in Rust/Miri).
    ZstProvenanceDeadOrOob,
    /// Conservative model-only: zero-sized `&mut` into a shared allocation
    /// (skipped by `rustc` CTFE validity checks).
    ZstMutRefImmutableAlloc,
    /// Conservative model-only: reference pointing to uninitialized or invalid
    /// pointee bytes (debated upstream; not recursively checked by Miri).
    RefPointeeUninitOrInvalid,
    /// Conservative model-only: second read after `Operand::Move`
    /// deinitialization (currently a no-op for locals in `rustc`/Miri).
    MoveDeinitLocalRead,
    /// Conservative model-only: `-Zub-checks` `NullPtrDeref` or
    /// `MisalignedPtrDeref` assert (panics at runtime with ub-checks enabled
    /// rather than direct UB).
    CheckPtrAssertOnly,
    /// Conservative model-only: returning a reference to a zero-sized callee
    /// stack local (never dangles in Rust/Miri).
    ZstStackRefEscape,
    /// Conservative model-only: allocation-relative alignment failure
    /// (`alloc.align < access_align`), which requires Miri
    /// `-Zmiri-symbolic-alignment-check` and may succeed under concrete base
    /// addresses in default Miri.
    SymbolicAllocAlignment,
    /// Conservative model-only: overlapping `Assign` copy on a non-`Memory`
    /// type that does not invoke `copy_nonoverlapping` in Miri — specifically
    /// an immediate (non-address-taken) padded `ScalarPair` local (e.g.
    /// `(u32, bool)`) where `rustc_const_eval`/`lean-miri` take the immediate
    /// fast path, or an unmodeled type conservatively classified as
    /// `MemoryCopy`.
    ConservativeOverlappingAssignCopy,
    /// Conservative model-only: projection of the zero-sized `()` payload of
    /// `Option::Some` on `None` (reads zero bytes with no `()` validity
    /// invariant, so Miri accepts it).
    ZstOptionNonePayloadRead,
    /// Entry boundary violation: caller passed an invalid or aliasing reference
    /// outside `ValidEntryArgsV2` before entering the body.
    EntryInvalidRefArg,
    /// Synthetic MIR invalid constant literal or `SwitchInt` branch tag.
    SyntheticInvalidConstOrSwitch,
}

impl UbClass {
    /// Whether this UB class is directly replayable under Miri or is a
    /// documented conservative model-only over-approximation.
    pub const fn witness_class(self) -> WitnessClass {
        match self {
            Self::DivByZero
            | Self::SignedDivOverflow
            | Self::UncheckedArithOverflow
            | Self::UncheckedShiftOverflow
            | Self::UnreachableExecuted
            | Self::DeadLocalAccess
            | Self::UninitLocalRead
            | Self::UninitMemoryRead
            | Self::InvalidMemoryValue
            | Self::NullOrNoProvPtrAccess
            | Self::DanglingOrUnknownAllocAccess
            | Self::OutOfBoundsMemoryAccess
            | Self::MisalignedMemoryAccess
            | Self::WriteToReadOnlyMemory
            | Self::PtrOffsetOverflowOrOob
            | Self::SliceGetUncheckedOutOfBounds
            | Self::OverlappingMemoryCopy
            | Self::InvalidReferenceProduced
            | Self::OverlappingMutRefsReturned
            | Self::StackRefEscaped
            | Self::InactiveOptionPayloadRead => WitnessClass::ReplayableMiriUb,

            Self::ZeroOffsetDeadOrOobPtr
            | Self::ZstNullRawPtrDeref
            | Self::ZstProvenanceDeadOrOob
            | Self::ZstMutRefImmutableAlloc
            | Self::RefPointeeUninitOrInvalid
            | Self::MoveDeinitLocalRead
            | Self::CheckPtrAssertOnly
            | Self::ZstStackRefEscape
            | Self::SymbolicAllocAlignment
            | Self::ConservativeOverlappingAssignCopy
            | Self::ZstOptionNonePayloadRead
            | Self::DivergingCallReturned
            | Self::EntryInvalidRefArg
            | Self::SyntheticInvalidConstOrSwitch => WitnessClass::ModelOnlyUnreplayed,
        }
    }

    /// Diagnostic explanation for `ModelOnlyUnreplayed` classes (`None` for
    /// directly replayable Rust/Miri UB).
    pub const fn model_only_note(self) -> Option<&'static str> {
        match self {
            Self::ZeroOffsetDeadOrOobPtr => Some(
                "conservative Trusted.MirSemantics check: zero-byte offset on a dead or \
                 out-of-bounds provenance pointer is accepted by rustc/Miri check_and_deref_ptr",
            ),
            Self::ZstNullRawPtrDeref => Some(
                "conservative Trusted.MirSemantics check: zero-sized access on a null raw pointer \
                 follows core::ptr non-null docs rather than the Reference's ZST exception",
            ),
            Self::ZstProvenanceDeadOrOob => Some(
                "conservative Trusted.MirSemantics check: zero-sized reference with provenance \
                 into a dead or out-of-bounds allocation never dangles in Rust/Miri",
            ),
            Self::ZstMutRefImmutableAlloc => Some(
                "conservative Trusted.MirSemantics check: zero-sized &mut into a shared \
                 allocation is skipped by rustc's CTFE validity check",
            ),
            Self::RefPointeeUninitOrInvalid => Some(
                "conservative Trusted.MirSemantics check: recursive reference pointee validity is \
                 debated upstream and not enforced recursively by default in Miri",
            ),
            Self::MoveDeinitLocalRead => Some(
                "conservative Trusted.MirSemantics check: Move deinitializes locals in Anneal \
                 whereas rustc/Miri currently leaves moved locals readable",
            ),
            Self::CheckPtrAssertOnly => Some(
                "conservative Trusted.MirSemantics check: -Zub-checks pointer asserts panic at \
                 runtime with ub-checks enabled instead of directly invoking language UB",
            ),
            Self::ZstStackRefEscape => Some(
                "conservative Trusted.MirSemantics check: returning a reference to a zero-sized \
                 callee stack local never dangles in Rust/Miri",
            ),
            Self::SymbolicAllocAlignment => Some(
                "conservative Trusted.MirSemantics check: allocation-relative alignment \
                 (alloc.align < access_align) requires Miri -Zmiri-symbolic-alignment-check and \
                 may succeed under concrete base addresses in default Miri",
            ),
            Self::ConservativeOverlappingAssignCopy => Some(
                "conservative Trusted.MirSemantics check: overlapping Assign copy on an \
                 immediate (non-address-taken) padded ScalarPair local (or an unmodeled \
                 type) does not take Miri's copy_nonoverlapping memory-copy path",
            ),
            Self::ZstOptionNonePayloadRead => Some(
                "conservative Trusted.MirSemantics check: reading the zero-sized () payload of \
                 Option::Some on None touches zero bytes with no validity invariant in Miri",
            ),
            Self::DivergingCallReturned => Some(
                "synthetic MIR artifact: a diverging call terminator (target = None) returning \
                 to its caller cannot arise from standalone safe/unsafe Rust source replay",
            ),
            Self::EntryInvalidRefArg => Some(
                "entry boundary violation: caller passed an invalid or aliasing reference outside \
                 ValidEntryArgsV2 before executing the body",
            ),
            Self::SyntheticInvalidConstOrSwitch => Some(
                "synthetic MIR artifact: invalid constant literal or SwitchInt branch tag cannot \
                 be emitted by normal Rust source replay",
            ),
            _ => None,
        }
    }
}

/// Fault outcome enriched with diagnostic explanation and replay classification
/// while keeping [`FaultKind`] primary for semantic comparisons.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FaultDetail {
    pub kind: FaultKind,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ub_class: Option<UbClass>,
    pub reason: String,
}

impl FaultDetail {
    /// Construct an unclassified `Undefined` fault (fail-closed classified as
    /// [`WitnessClass::ModelOnlyUnreplayed`] for replay gating).
    pub fn undefined(reason: impl Into<String>) -> Self {
        Self { kind: FaultKind::Undefined, ub_class: None, reason: reason.into() }
    }

    /// Construct a classified `Undefined` fault with an explicit [`UbClass`].
    pub fn undefined_classified(ub_class: UbClass, reason: impl Into<String>) -> Self {
        Self { kind: FaultKind::Undefined, ub_class: Some(ub_class), reason: reason.into() }
    }

    /// Construct an `Unsupported` fault.
    pub fn unsupported(reason: impl Into<String>) -> Self {
        Self { kind: FaultKind::Unsupported, ub_class: None, reason: reason.into() }
    }

    /// Replay witness class when `self.kind == FaultKind::Undefined`.
    ///
    /// Unclassified `Undefined` faults fail closed to
    /// [`WitnessClass::ModelOnlyUnreplayed`] so replay gates never assume a
    /// witness is replayable without an explicit classification.
    pub const fn witness_class(&self) -> Option<WitnessClass> {
        match self.kind {
            FaultKind::Undefined => match self.ub_class {
                Some(class) => Some(class.witness_class()),
                None => Some(WitnessClass::ModelOnlyUnreplayed),
            },
            FaultKind::Unsupported => None,
        }
    }

    /// Explanatory note for model-only witnesses (`None` for replayable UB or
    /// `Unsupported` faults).
    pub const fn model_only_note(&self) -> Option<&'static str> {
        match (self.kind, self.ub_class) {
            (FaultKind::Undefined, Some(class)) => class.model_only_note(),
            (FaultKind::Undefined, None) => {
                Some("unclassified model UB witness defaults fail-closed to model_only_unreplayed")
            }
            (FaultKind::Unsupported, _) => None,
        }
    }
}

impl fmt::Display for FaultDetail {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.kind, self.reason)
    }
}
