// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Value capture for the embedded `anneal_rt` prelude.

/// The `TraceCapture` and `FromScheduleBytes` traits and their impls for
/// primitive, reference, and pointer types (the start of `mod anneal_rt`).
macro_rules! anneal_rt_capture {
    () => {
        r#"
#[allow(dead_code)]
mod anneal_rt {
    use std::cell::{Cell, RefCell};
    use std::collections::{BTreeMap, VecDeque};
    use std::io::Write as _;

    pub trait TraceCapture {
        fn write_captured_bytes(&self, dst: &mut [Option<u8>]);
        fn trace_repr(&self) -> String;
    }

    pub trait FromScheduleBytes: Sized {
        fn from_schedule_bytes(bytes: &[u8]) -> Result<Self, String>;
    }

    pub fn capture_value_bytes<T: TraceCapture + ?Sized>(val: &T) -> Vec<Option<u8>> {
        let mut dst = vec![None; core::mem::size_of_val(val)];
        val.write_captured_bytes(&mut dst);
        dst
    }

    fn write_le(dst: &mut [Option<u8>], bytes: &[u8]) {
        for (slot, &b) in dst.iter_mut().zip(bytes.iter()) {
            *slot = Some(b);
        }
    }

    impl TraceCapture for () {
        fn write_captured_bytes(&self, _dst: &mut [Option<u8>]) {}
        fn trace_repr(&self) -> String { "()".to_string() }
    }

    impl FromScheduleBytes for () {
        fn from_schedule_bytes(bytes: &[u8]) -> Result<Self, String> {
            if bytes.is_empty() { Ok(()) } else { Err(format!("expected 0 bytes for (), got {}", bytes.len())) }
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
        fn from_schedule_bytes(bytes: &[u8]) -> Result<Self, String> {
            if bytes.len() != 1 {
                return Err(format!("expected 1 byte for bool, got {}", bytes.len()));
            }
            match bytes[0] {
                0 => Ok(false),
                1 => Ok(true),
                b => Err(format!("invalid bool bit pattern {b:#04x}")),
            }
        }
    }

    impl TraceCapture for char {
        fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
            write_le(dst, &(*self as u32).to_le_bytes());
        }
        fn trace_repr(&self) -> String {
            format!("char({})", *self as u32)
        }
    }

    impl FromScheduleBytes for char {
        fn from_schedule_bytes(bytes: &[u8]) -> Result<Self, String> {
            if bytes.len() != 4 {
                return Err(format!("expected 4 bytes for char, got {}", bytes.len()));
            }
            let raw = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
            char::from_u32(raw).ok_or_else(|| format!("invalid Unicode scalar {raw:#010x}"))
        }
    }

    impl TraceCapture for core::cmp::Ordering {
        fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
            let b: i8 = match self {
                core::cmp::Ordering::Less => -1,
                core::cmp::Ordering::Equal => 0,
                core::cmp::Ordering::Greater => 1,
            };
            write_le(dst, &b.to_le_bytes());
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
        fn from_schedule_bytes(bytes: &[u8]) -> Result<Self, String> {
            if bytes.len() != 1 {
                return Err(format!("expected 1 byte for Ordering, got {}", bytes.len()));
            }
            match bytes[0] as i8 {
                -1 => Ok(core::cmp::Ordering::Less),
                0 => Ok(core::cmp::Ordering::Equal),
                1 => Ok(core::cmp::Ordering::Greater),
                b => Err(format!("invalid Ordering discriminant {b}")),
            }
        }
    }

    macro_rules! impl_num_capture {
        ($($t:ty),*) => {
            $(
                impl TraceCapture for $t {
                    fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
                        write_le(dst, &self.to_le_bytes());
                    }
                    fn trace_repr(&self) -> String {
                        format!("{self}")
                    }
                }

                impl FromScheduleBytes for $t {
                    fn from_schedule_bytes(bytes: &[u8]) -> Result<Self, String> {
                        const N: usize = core::mem::size_of::<$t>();
                        if bytes.len() != N {
                            return Err(format!("expected {N} bytes for {}, got {}", stringify!($t), bytes.len()));
                        }
                        let mut arr = [0u8; N];
                        arr.copy_from_slice(bytes);
                        Ok(<$t>::from_le_bytes(arr))
                    }
                }
            )*
        };
    }

    impl_num_capture!(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize);

    impl<T> TraceCapture for &T {
        fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
            write_le(dst, &core::ptr::from_ref::<T>(*self).addr().to_le_bytes());
        }
        fn trace_repr(&self) -> String {
            format!("ptr({:#x})", core::ptr::from_ref::<T>(*self).addr())
        }
    }

    impl<T> TraceCapture for *const T {
        fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
            write_le(dst, &(*self).addr().to_le_bytes());
        }
        fn trace_repr(&self) -> String {
            format!("ptr({:#x})", (*self).addr())
        }
    }
"#
    };
}

pub(super) use anneal_rt_capture;
