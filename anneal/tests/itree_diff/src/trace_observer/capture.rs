// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Schedule errors, masked bytes, and the `TraceCapture` and
//! `FromScheduleBytes` traits with their primitive, array, and pointer
//! implementations.

use super::*;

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

impl TraceCapture for () {
    fn write_captured_bytes(&self, _dst: &mut [Option<u8>]) {}

    fn trace_repr(&self) -> String {
        "()".to_string()
    }
}

impl FromScheduleBytes for () {
    fn from_schedule_bytes(bytes: &[u8]) -> Result<Self, ScheduleError> {
        check_exact_schedule_len("()", 0, bytes.len())?;
        Ok(())
    }
}

impl TraceCapture for bool {
    fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
        if let Some(slot) = dst.first_mut() {
            *slot = Some(u8::from(*self));
        }
    }

    fn trace_repr(&self) -> String {
        if *self { "true".to_string() } else { "false".to_string() }
    }
}

impl FromScheduleBytes for bool {
    fn from_schedule_bytes(bytes: &[u8]) -> Result<Self, ScheduleError> {
        check_exact_schedule_len("bool", 1, bytes.len())?;
        match bytes[0] {
            0 => Ok(false),
            1 => Ok(true),
            other => Err(ScheduleError::InvalidBitPattern {
                context: "bool".to_string(),
                reason: format!("expected 0 or 1 for `bool`, got {other:#04x}"),
            }),
        }
    }
}

impl TraceCapture for char {
    fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
        write_le_some(dst, &(*self as u32).to_le_bytes());
    }

    fn trace_repr(&self) -> String {
        format!("char({})", *self as u32)
    }
}

impl FromScheduleBytes for char {
    fn from_schedule_bytes(bytes: &[u8]) -> Result<Self, ScheduleError> {
        check_exact_schedule_len("char", 4, bytes.len())?;
        let raw = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
        char::from_u32(raw).ok_or_else(|| ScheduleError::InvalidBitPattern {
            context: "char".to_string(),
            reason: format!("invalid Unicode scalar value {raw:#010x}"),
        })
    }
}

impl TraceCapture for core::cmp::Ordering {
    fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
        let b: i8 = match self {
            core::cmp::Ordering::Less => -1,
            core::cmp::Ordering::Equal => 0,
            core::cmp::Ordering::Greater => 1,
        };
        write_le_some(dst, &b.to_le_bytes());
    }

    fn trace_repr(&self) -> String {
        match self {
            core::cmp::Ordering::Less => "Less".to_string(),
            core::cmp::Ordering::Equal => "Equal".to_string(),
            core::cmp::Ordering::Greater => "Greater".to_string(),
        }
    }
}

impl FromScheduleBytes for core::cmp::Ordering {
    fn from_schedule_bytes(bytes: &[u8]) -> Result<Self, ScheduleError> {
        check_exact_schedule_len("Ordering", 1, bytes.len())?;
        match bytes[0] as i8 {
            -1 => Ok(core::cmp::Ordering::Less),
            0 => Ok(core::cmp::Ordering::Equal),
            1 => Ok(core::cmp::Ordering::Greater),
            other => Err(ScheduleError::InvalidBitPattern {
                context: "Ordering".to_string(),
                reason: format!("expected -1, 0, or 1 for `Ordering`, got {other}"),
            }),
        }
    }
}

macro_rules! impl_prim_trace_capture {
    ($($ty:ty),* $(,)?) => {
        $(
            impl TraceCapture for $ty {
                fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
                    write_le_some(dst, &self.to_le_bytes());
                }

                fn trace_repr(&self) -> String {
                    format!("{self}")
                }
            }

            impl FromScheduleBytes for $ty {
                fn from_schedule_bytes(bytes: &[u8]) -> Result<Self, ScheduleError> {
                    const N: usize = mem::size_of::<$ty>();
                    check_exact_schedule_len(stringify!($ty), N, bytes.len())?;
                    let mut arr = [0u8; N];
                    arr.copy_from_slice(bytes);
                    Ok(<$ty>::from_le_bytes(arr))
                }
            }
        )*
    };
}

impl_prim_trace_capture!(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize, f32, f64);

macro_rules! impl_nonzero_trace_capture {
    ($($nz:ty => $prim:ty),* $(,)?) => {
        $(
            impl TraceCapture for $nz {
                fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
                    self.get().write_captured_bytes(dst);
                }

                fn trace_repr(&self) -> String {
                    format!("{}", self.get())
                }
            }

            impl FromScheduleBytes for $nz {
                fn from_schedule_bytes(bytes: &[u8]) -> Result<Self, ScheduleError> {
                    let raw = <$prim as FromScheduleBytes>::from_schedule_bytes(bytes).map_err(
                        |e| match e {
                            ScheduleError::PayloadSizeMismatch { expected, actual, .. } => {
                                ScheduleError::PayloadSizeMismatch {
                                    context: stringify!($nz).to_string(),
                                    expected,
                                    actual,
                                }
                            }
                            other => other,
                        },
                    )?;
                    <$nz>::new(raw).ok_or_else(|| ScheduleError::InvalidBitPattern {
                        context: stringify!($nz).to_string(),
                        reason: "zero is not valid for NonZero*".to_string(),
                    })
                }
            }
        )*
    };
}

impl_nonzero_trace_capture!(
    NonZeroU8 => u8,
    NonZeroU16 => u16,
    NonZeroU32 => u32,
    NonZeroU64 => u64,
    NonZeroU128 => u128,
    NonZeroUsize => usize,
    NonZeroI8 => i8,
    NonZeroI16 => i16,
    NonZeroI32 => i32,
    NonZeroI64 => i64,
    NonZeroI128 => i128,
    NonZeroIsize => isize,
);

impl<T: TraceCapture, const N: usize> TraceCapture for [T; N] {
    fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
        let stride = mem::size_of::<T>();
        for (idx, item) in self.iter().enumerate() {
            let start = idx * stride;
            let end = start + stride;
            if let Some(slice) = dst.get_mut(start..end) {
                item.write_captured_bytes(slice);
            }
        }
    }

    fn trace_repr(&self) -> String {
        let elems: Vec<String> = self.iter().map(TraceCapture::trace_repr).collect();
        format!("[{}]", elems.join(","))
    }
}

impl<T: FromScheduleBytes, const N: usize> FromScheduleBytes for [T; N] {
    fn from_schedule_bytes(bytes: &[u8]) -> Result<Self, ScheduleError> {
        let stride = mem::size_of::<T>();
        check_exact_schedule_len("[T; N]", stride * N, bytes.len())?;
        let mut items = Vec::with_capacity(N);
        for idx in 0..N {
            let start = idx * stride;
            items.push(T::from_schedule_bytes(&bytes[start..start + stride])?);
        }
        items.try_into().map_err(|_| ScheduleError::InvalidBitPattern {
            context: "[T; N]".to_string(),
            reason: "failed array conversion".to_string(),
        })
    }
}

impl<T> TraceCapture for &T {
    fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
        let addr = core::ptr::from_ref::<T>(*self).addr();
        write_le_some(dst, &addr.to_le_bytes());
    }

    fn trace_repr(&self) -> String {
        format!("ptr({:#x})", core::ptr::from_ref::<T>(*self).addr())
    }
}

impl<T> TraceCapture for &mut T {
    fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
        let addr = core::ptr::from_ref::<T>(&**self).addr();
        write_le_some(dst, &addr.to_le_bytes());
    }

    fn trace_repr(&self) -> String {
        format!("ptr({:#x})", core::ptr::from_ref::<T>(&**self).addr())
    }
}

impl<T> TraceCapture for *const T {
    fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
        let addr = (*self).addr();
        write_le_some(dst, &addr.to_le_bytes());
    }

    fn trace_repr(&self) -> String {
        format!("ptr({:#x})", (*self).addr())
    }
}

impl<T> TraceCapture for *mut T {
    fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
        let addr = (*self).addr();
        write_le_some(dst, &addr.to_le_bytes());
    }

    fn trace_repr(&self) -> String {
        format!("ptr({:#x})", (*self).addr())
    }
}
