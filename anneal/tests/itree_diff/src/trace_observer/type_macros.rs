// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Declarative `#[macro_export]` macros for padding-safe traced structs and
//! fieldless enums.

#[cfg(doc)]
use super::{FromScheduleBytes, TraceCapture};

/// Define a `#[repr(C)]` struct and implement padding-safe [`TraceCapture`]
/// (via `core::mem::offset_of!`, leaving padding offsets as `None`) and
/// validity-checked [`FromScheduleBytes`] with zero proc-macros and zero
/// `unsafe`.
#[macro_export]
macro_rules! define_traced_struct {
    (
        $(#[$meta:meta])*
        $vis:vis struct $name:ident {
            $(
                $(#[$fmeta:meta])*
                $fvis:vis $fname:ident : $fty:ty
            ),* $(,)?
        }
    ) => {
        $(#[$meta])*
        #[repr(C)]
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        $vis struct $name {
            $(
                $(#[$fmeta])*
                $fvis $fname : $fty,
            )*
        }

        impl $crate::trace_observer::TraceCapture for $name {
            fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
                $(
                    let off = core::mem::offset_of!($name, $fname);
                    let len = core::mem::size_of::<$fty>();
                    if let Some(slice) = dst.get_mut(off..off + len) {
                        $crate::trace_observer::TraceCapture::write_captured_bytes(
                            &self.$fname,
                            slice,
                        );
                    }
                )*
            }

            fn trace_repr(&self) -> String {
                let parts: Vec<String> = vec![
                    $(
                        format!(
                            "{}={}",
                            stringify!($fname),
                            $crate::trace_observer::TraceCapture::trace_repr(&self.$fname)
                        )
                    ),*
                ];
                format!("{}{{{}}}", stringify!($name), parts.join(","))
            }
        }

        impl $crate::trace_observer::FromScheduleBytes for $name {
            fn from_schedule_bytes(
                bytes: &[u8],
            ) -> Result<Self, $crate::trace_observer::ScheduleError> {
                $crate::trace_observer::check_exact_schedule_len(
                    stringify!($name),
                    core::mem::size_of::<$name>(),
                    bytes.len(),
                )?;
                Ok(Self {
                    $(
                        $fname: {
                            let off = core::mem::offset_of!($name, $fname);
                            let len = core::mem::size_of::<$fty>();
                            <$fty as $crate::trace_observer::FromScheduleBytes>::from_schedule_bytes(
                                &bytes[off..off + len],
                            )?
                        },
                    )*
                })
            }
        }
    };
}

/// Define a fieldless `#[repr($repr)]` enum and implement [`TraceCapture`] and
/// validity-checked [`FromScheduleBytes`] rejecting undeclared discriminants.
#[macro_export]
macro_rules! define_traced_enum {
    (
        #[repr($repr:ty)]
        $(#[$meta:meta])*
        $vis:vis enum $name:ident {
            $(
                $variant:ident = $discr:expr
            ),* $(,)?
        }
    ) => {
        $(#[$meta])*
        #[repr($repr)]
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        $vis enum $name {
            $(
                $variant = $discr,
            )*
        }

        impl $crate::trace_observer::TraceCapture for $name {
            fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
                let raw: $repr = *self as $repr;
                $crate::trace_observer::TraceCapture::write_captured_bytes(&raw, dst);
            }

            fn trace_repr(&self) -> String {
                let raw: $repr = *self as $repr;
                format!("enum({raw})")
            }
        }

        impl $crate::trace_observer::FromScheduleBytes for $name {
            fn from_schedule_bytes(
                bytes: &[u8],
            ) -> Result<Self, $crate::trace_observer::ScheduleError> {
                let raw = <$repr as $crate::trace_observer::FromScheduleBytes>::from_schedule_bytes(
                    bytes,
                )
                .map_err(|e| match e {
                    $crate::trace_observer::ScheduleError::PayloadSizeMismatch {
                        expected,
                        actual,
                        ..
                    } => $crate::trace_observer::ScheduleError::PayloadSizeMismatch {
                        context: stringify!($name).to_string(),
                        expected,
                        actual,
                    },
                    other => other,
                })?;
                match raw {
                    $(
                        x if x == ($discr as $repr) => Ok(Self::$variant),
                    )*
                    other => Err($crate::trace_observer::ScheduleError::InvalidBitPattern {
                        context: stringify!($name).to_string(),
                        reason: format!(
                            "invalid discriminant {other:?} for enum `{}`",
                            stringify!($name)
                        ),
                    }),
                }
            }
        }
    };
}

#[cfg(test)]
mod tests {
    use crate::trace_observer::{
        FromScheduleBytes, ScheduleError, TraceCapture, capture_value_bytes,
    };

    crate::define_traced_struct! {
        struct SamplePadded {
            flag: bool,
            word: u16,
        }
    }

    crate::define_traced_enum! {
        #[repr(i8)]
        enum SampleEnum {
            Neg = -2,
            Zero = 0,
            Pos = 3,
        }
    }

    #[test]
    fn define_traced_struct_capture_repr_and_schedule_decode() {
        let sample = SamplePadded { flag: true, word: 513 };
        assert_eq!(capture_value_bytes(&sample), vec![Some(1), None, Some(1), Some(2)]);
        sample.write_captured_bytes(&mut []);
        let mut one = [None; 1];
        sample.write_captured_bytes(&mut one);
        assert_eq!(one, [Some(1)]);
        assert_eq!(sample.trace_repr(), "SamplePadded{flag=true,word=513}");

        assert_eq!(SamplePadded::from_schedule_bytes(&[1, 0xAA, 1, 2]), Ok(sample));
        assert_eq!(
            SamplePadded::from_schedule_bytes(&[1, 0, 1]),
            Err(ScheduleError::PayloadSizeMismatch {
                context: "SamplePadded".to_string(),
                expected: 4,
                actual: 3,
            })
        );
        assert!(matches!(
            SamplePadded::from_schedule_bytes(&[2, 0, 1, 2]),
            Err(ScheduleError::InvalidBitPattern { .. })
        ));
    }

    #[test]
    fn define_traced_enum_capture_repr_and_schedule_decode() {
        for (val, byte, repr) in [
            (SampleEnum::Neg, (-2i8).to_le_bytes()[0], "enum(-2)"),
            (SampleEnum::Zero, 0, "enum(0)"),
            (SampleEnum::Pos, 3, "enum(3)"),
        ] {
            assert_eq!(capture_value_bytes(&val), vec![Some(byte)]);
            assert_eq!(val.trace_repr(), repr);
            assert_eq!(SampleEnum::from_schedule_bytes(&[byte]), Ok(val));
        }

        assert_eq!(
            SampleEnum::from_schedule_bytes(&[0, 1]),
            Err(ScheduleError::PayloadSizeMismatch {
                context: "SampleEnum".to_string(),
                expected: 1,
                actual: 2,
            })
        );
        assert!(matches!(
            SampleEnum::from_schedule_bytes(&[1]),
            Err(ScheduleError::InvalidBitPattern { context, reason })
                if context == "SampleEnum"
                    && reason.contains("invalid discriminant 1 for enum `SampleEnum`")
        ));
    }
}
