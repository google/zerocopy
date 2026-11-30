// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Schedule errors, masked bytes, and the `TraceCapture` and
//! `FromScheduleBytes` traits and helper functions.

use super::*;

#[path = "capture/arrays_and_pointers.rs"]
mod arrays_and_pointers;
#[path = "capture/scalars.rs"]
mod scalars;

/// Error returned when a scheduled environment payload violates size or
/// bit-validity invariants of the target Rust type.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ScheduleError {
    /// Payload byte length did not equal `core::mem::size_of::<T>()`.
    PayloadSizeMismatch { context: String, expected: usize, actual: usize },
    /// Payload bytes violated a type bit-validity invariant (`bool > 1`,
    /// surrogate `char`, zero `NonZero*`, or unknown enum discriminant).
    InvalidBitPattern { context: String, reason: String },
    /// Scheduled environment actions remained unconsumed when execution
    /// terminated.
    UnconsumedActions { remaining: usize },
}

impl fmt::Display for ScheduleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::PayloadSizeMismatch { context, expected, actual } => write!(
                f,
                "schedule payload size mismatch for `{context}`: expected {expected} bytes, got {actual}"
            ),
            Self::InvalidBitPattern { context, reason } => {
                write!(f, "invalid bit pattern in schedule payload for `{context}`: {reason}")
            }
            Self::UnconsumedActions { remaining } => {
                write!(
                    f,
                    "{remaining} scheduled environment action(s) remained unconsumed at termination"
                )
            }
        }
    }
}

impl std::error::Error for ScheduleError {}

/// Internal marker payload used by in-process library unit tests when a
/// scheduled `EnvAction::Abort` fires inside `run_with_trace_recorder` (whereas
/// standalone `rustc` and `miri` child binaries flush `ANNEAL_ITREE_PRE_ABORT:`
/// and invoke real `std::process::abort()`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScheduledAbortPayload {
    pub callee: String,
    pub reason: String,
}

/// Internal non-unwind marker payload raised when a scheduled `ReturnBytes`
/// payload violates [`FromScheduleBytes`] validity invariants inside
/// `run_with_trace_recorder`, preventing invalid schedule bytes from being
/// misclassified as a normal callee `Unwind`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScheduleDecodeErrorPayload {
    pub callee: String,
    pub error: ScheduleError,
}

/// Structured terminal disposition of [`run_with_trace_recorder`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TraceRunDisposition<R> {
    Returned(R),
    Unwound { message: String },
    ScheduledAbort(ScheduledAbortPayload),
    InvalidSchedule(ScheduleDecodeErrorPayload),
}

/// Explicit per-byte initialization tag avoiding any conflation between
/// initialized zero bytes (`Init(0)`) and uninitialized/padding bytes (`Pad`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "state", content = "byte", rename_all = "snake_case")]
pub enum MaskedByte {
    Init(u8),
    Pad,
}

impl MaskedByte {
    pub fn to_opt(self) -> Option<u8> {
        match self {
            Self::Init(b) => Some(b),
            Self::Pad => None,
        }
    }

    pub fn from_opt(opt: Option<u8>) -> Self {
        match opt {
            Some(b) => Self::Init(b),
            None => Self::Pad,
        }
    }
}

/// Layout-aware byte capture writing `Some(byte)` at initialized field offsets
/// and leaving inter-field and trailing padding offsets as `None`.
///
/// Implementations only ever touch primitive padding-free leaf values or
/// `#[repr(C)]` field offsets computed via `core::mem::offset_of!`, so padding
/// memory is never read even when uninitialized or poisoned under Miri.
pub trait TraceCapture {
    /// Write initialized bytes of `self` into `dst` (pre-filled with `None` of
    /// length `core::mem::size_of_val(self)`). Padding slots must stay `None`.
    fn write_captured_bytes(&self, dst: &mut [Option<u8>]);

    /// Render a canonical cross-authority string representation matching Lean's
    /// `ITreeDriver.valRepr`.
    fn trace_repr(&self) -> String;
}

/// Capture initialized bytes of `val`, marking every padding byte as `None`.
pub fn capture_value_bytes<T: TraceCapture + ?Sized>(val: &T) -> Vec<Option<u8>> {
    let size = mem::size_of_val(val);
    let mut dst = vec![None; size];
    val.write_captured_bytes(&mut dst);
    dst
}

/// Capture explicit [`MaskedByte`] tags (`Init(b)` vs `Pad`) for `val`.
pub fn capture_masked_bytes<T: TraceCapture + ?Sized>(val: &T) -> Vec<MaskedByte> {
    capture_value_bytes(val).into_iter().map(MaskedByte::from_opt).collect()
}

/// Capture initialized bytes of `val` as raw `Vec<u8>`, deterministically
/// filling padding (`None`) offsets with `0u8` without reading padding memory.
pub fn value_as_raw_bytes<T: TraceCapture + ?Sized>(val: &T) -> Vec<u8> {
    capture_value_bytes(val).into_iter().map(|b| b.unwrap_or(0)).collect()
}

/// Return a boolean mask (`true` = initialized field byte, `false` = padding
/// byte) for `val`.
pub fn capture_padding_mask<T: TraceCapture + ?Sized>(val: &T) -> Vec<bool> {
    capture_value_bytes(val).into_iter().map(|b| b.is_some()).collect()
}

/// Validity-checked deserialization from scheduled bytes without
/// `MaybeUninit::assume_init` or unchecked transmutes.
pub trait FromScheduleBytes: Sized {
    /// Decode `bytes` into `Self` after checking exact byte length and every
    /// scalar/niche/discriminant validity invariant.
    fn from_schedule_bytes(bytes: &[u8]) -> Result<Self, ScheduleError>;
}

/// Helper used by declarative macros to verify exact byte-slice length.
pub fn check_exact_schedule_len(
    context: &str,
    expected: usize,
    actual: usize,
) -> Result<(), ScheduleError> {
    if expected != actual {
        Err(ScheduleError::PayloadSizeMismatch { context: context.to_string(), expected, actual })
    } else {
        Ok(())
    }
}

fn write_le_some(dst: &mut [Option<u8>], bytes: &[u8]) {
    for (slot, &b) in dst.iter_mut().zip(bytes.iter()) {
        *slot = Some(b);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[repr(C)]
    struct PaddedPair {
        a: u8,
        b: u16,
    }

    impl TraceCapture for PaddedPair {
        fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
            self.a.write_captured_bytes(&mut dst[mem::offset_of!(Self, a)..]);
            self.b.write_captured_bytes(&mut dst[mem::offset_of!(Self, b)..]);
        }

        fn trace_repr(&self) -> String {
            format!("PaddedPair({}, {})", self.a, self.b)
        }
    }

    #[test]
    fn schedule_error_display_and_check_exact_schedule_len() {
        let mismatch =
            ScheduleError::PayloadSizeMismatch { context: "u32".into(), expected: 4, actual: 2 };
        assert_eq!(
            mismatch.to_string(),
            "schedule payload size mismatch for `u32`: expected 4 bytes, got 2"
        );
        let invalid =
            ScheduleError::InvalidBitPattern { context: "bool".into(), reason: "bad".into() };
        assert_eq!(invalid.to_string(), "invalid bit pattern in schedule payload for `bool`: bad");
        assert_eq!(
            ScheduleError::UnconsumedActions { remaining: 3 }.to_string(),
            "3 scheduled environment action(s) remained unconsumed at termination"
        );

        assert_eq!(check_exact_schedule_len("u16", 2, 2), Ok(()));
        assert_eq!(
            check_exact_schedule_len("u16", 2, 1),
            Err(ScheduleError::PayloadSizeMismatch {
                context: "u16".into(),
                expected: 2,
                actual: 1
            })
        );
    }

    #[test]
    fn masked_byte_and_padded_struct_capture_preserve_padding_vs_init() {
        assert_eq!(MaskedByte::from_opt(Some(0x2a)), MaskedByte::Init(0x2a));
        assert_eq!(MaskedByte::Init(0x2a).to_opt(), Some(0x2a));
        assert_eq!(MaskedByte::from_opt(None), MaskedByte::Pad);
        assert_eq!(MaskedByte::Pad.to_opt(), None);

        let pair = PaddedPair { a: 0x12, b: 0x3456 };
        assert_eq!(capture_value_bytes(&pair), [Some(0x12), None, Some(0x56), Some(0x34)]);
        assert_eq!(
            capture_masked_bytes(&pair),
            [
                MaskedByte::Init(0x12),
                MaskedByte::Pad,
                MaskedByte::Init(0x56),
                MaskedByte::Init(0x34)
            ]
        );
        assert_eq!(value_as_raw_bytes(&pair), [0x12, 0, 0x56, 0x34]);
        assert_eq!(capture_padding_mask(&pair), [true, false, true, true]);
        assert_eq!(capture_padding_mask(&PaddedPair { a: 0, b: 1 }), [true, false, true, true]);
        assert_eq!(pair.trace_repr(), "PaddedPair(18, 13398)");
    }
}
