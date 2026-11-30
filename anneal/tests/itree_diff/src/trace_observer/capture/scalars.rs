// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Scalar, character, `Ordering`, integer, float, and `NonZero*`
//! implementations of `TraceCapture` and `FromScheduleBytes`.

use super::{
    super::*, FromScheduleBytes, ScheduleError, TraceCapture, check_exact_schedule_len,
    write_le_some,
};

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

#[cfg(test)]
mod tests {
    use super::*;

    fn cap<T: TraceCapture, const N: usize>(v: &T) -> ([Option<u8>; N], String) {
        let mut buf = [None; N];
        v.write_captured_bytes(&mut buf);
        (buf, v.trace_repr())
    }

    fn bad_bits<T: core::fmt::Debug>(res: Result<T, ScheduleError>, ctx: &str, sub: &str) {
        let Err(ScheduleError::InvalidBitPattern { context, reason }) = res else {
            panic!("expected InvalidBitPattern({ctx}), got {res:?}");
        };
        assert_eq!(context, ctx);
        assert!(reason.contains(sub), "missing `{sub}` in `{reason}`");
    }

    fn size_err(context: &str, expected: usize, actual: usize) -> ScheduleError {
        ScheduleError::PayloadSizeMismatch { context: context.into(), expected, actual }
    }

    #[test]
    fn bool_capture_and_schedule_decode_enforce_bit_patterns_and_bounds() {
        true.write_captured_bytes(&mut []);
        let mut dst = [None, Some(9)];
        true.write_captured_bytes(&mut dst);
        assert_eq!(dst, [Some(1), Some(9)]);
        assert_eq!(cap::<_, 1>(&false), ([Some(0)], "false".into()));
        assert_eq!(true.trace_repr(), "true");
        assert_eq!(bool::from_schedule_bytes(&[0]), Ok(false));
        assert_eq!(bool::from_schedule_bytes(&[1]), Ok(true));
        assert_eq!(bool::from_schedule_bytes(&[]), Err(size_err("bool", 1, 0)));
        bad_bits(bool::from_schedule_bytes(&[2]), "bool", "0x02");
    }

    #[test]
    fn char_and_ordering_capture_and_schedule_decode_enforce_encodings_and_ranges() {
        assert_eq!(cap::<_, 4>(&'a'), ([Some(97), Some(0), Some(0), Some(0)], "char(97)".into()));
        assert_eq!(char::from_schedule_bytes(&('a' as u32).to_le_bytes()), Ok('a'));
        assert_eq!(char::from_schedule_bytes(&[97]), Err(size_err("char", 4, 1)));
        for bad in [0xD800u32, 0x0011_0000] {
            let b = bad.to_le_bytes();
            bad_bits(char::from_schedule_bytes(&b), "char", &format!("{bad:#010x}"));
        }

        use core::cmp::Ordering::{self, Equal, Greater, Less};
        for (ord, byte, repr) in
            [(Less, 0xffu8, "Less"), (Equal, 0, "Equal"), (Greater, 1, "Greater")]
        {
            assert_eq!(cap::<_, 1>(&ord), ([Some(byte)], repr.into()));
            assert_eq!(Ordering::from_schedule_bytes(&[byte]), Ok(ord));
        }
        assert_eq!(Ordering::from_schedule_bytes(&[]), Err(size_err("Ordering", 1, 0)));
        for (bad, signed) in [(0x02u8, "2"), (0xfeu8, "-2")] {
            bad_bits(Ordering::from_schedule_bytes(&[bad]), "Ordering", signed);
        }
    }

    #[test]
    fn nonzero_capture_and_schedule_decode_rewrite_size_context_and_reject_zero() {
        let nz32 = NonZeroU32::new(0x0102_0304).unwrap();
        assert_eq!(cap::<_, 4>(&nz32), ([Some(4), Some(3), Some(2), Some(1)], "16909060".into()));
        assert_eq!(NonZeroU32::from_schedule_bytes(&0x0102_0304u32.to_le_bytes()), Ok(nz32));
        assert_eq!(NonZeroU32::from_schedule_bytes(&[1, 2]), Err(size_err("NonZeroU32", 4, 2)));
        assert_eq!(
            NonZeroU32::from_schedule_bytes(&[0; 4]),
            Err(ScheduleError::InvalidBitPattern {
                context: "NonZeroU32".into(),
                reason: "zero is not valid for NonZero*".into()
            })
        );

        let nz16 = NonZeroI16::new(-7).unwrap();
        assert_eq!(cap::<_, 2>(&nz16), ([Some(0xf9), Some(0xff)], "-7".into()));
        assert_eq!(NonZeroI16::from_schedule_bytes(&(-7i16).to_le_bytes()), Ok(nz16));
        assert_eq!(NonZeroI16::from_schedule_bytes(&[0]), Err(size_err("NonZeroI16", 2, 1)));
    }
}
