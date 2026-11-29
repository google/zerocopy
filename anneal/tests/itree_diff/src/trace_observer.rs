// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Zero-proc-macro declarative observable-trace recorder, padding-safe byte
//! capture, validity-checked schedule materializer, and shadow provenance
//! table.
//!
//! Uses safe Rust traits and `macro_rules!` with `core::mem::offset_of!` (zero
//! `proc-macro` crates, zero `unsafe` padding reads, zero
//! `MaybeUninit::assume_init`, and zero `#[repr(Rust)]` layout assumptions) so
//! all traced structs, enums, and external call boundaries remain Miri-clean
//! and compliant with Anneal's Cargo boundary policy.
//!
//! Architectural split:
//! 1. **In-process library primitives** (`TraceRecorder`, `MaskedByte`,
//!    `ShadowProvenanceTable`, `ScopedAllocationGuard`, `traced_external_fn!`,
//!    and `run_with_trace_recorder`) support direct in-process Rust unit and
//!    integration tests without spawning subprocess compilers.
//! 2. **Standalone subprocess runtime** (`render_embedded_trace_prelude`,
//!    emitting `mod anneal_rt`) is spliced into standalone single-file `rustc`
//!    (`-O0`/`-O2`) and `miri` binaries by `render_standalone_rust_harness`
//!    so subprocesses run with zero external crate dependencies.

use std::{
    cell::RefCell,
    collections::{BTreeMap, VecDeque},
    fmt::{self, Write as _},
    mem,
    num::{
        NonZeroI8, NonZeroI16, NonZeroI32, NonZeroI64, NonZeroI128, NonZeroIsize, NonZeroU8,
        NonZeroU16, NonZeroU32, NonZeroU64, NonZeroU128, NonZeroUsize,
    },
    panic::{self, AssertUnwindSafe},
};

use serde::{Deserialize, Deserializer, Serialize, Serializer};
use sha2::{Digest, Sha256};

mod capture;
mod prelude;
mod provenance;
mod recorder;
mod spine;

pub use capture::*;
pub use prelude::*;
pub use provenance::*;
pub use recorder::*;
pub use spine::*;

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

/// Define a traced boundary function using pure declarative `macro_rules!`.
///
/// Records `CallEnter`, checks the active [`TraceRecorder`] [`EnvSchedule`]
/// (validating scheduled `ReturnBytes` via [`FromScheduleBytes`], surfacing
/// invalid bit patterns via [`ScheduleDecodeErrorPayload`] rather than normal
/// callee unwinds, or triggering `Unwind` / `Abort`), or runs the real body
/// under `catch_unwind` recording `CallReturn` or `CallUnwind`.
#[macro_export]
macro_rules! traced_external_fn {
    (
        $(#[$meta:meta])*
        $vis:vis fn $name:ident ( $( $arg:ident : $arg_ty:ty ),* $(,)? ) -> $ret_ty:ty $body:block
    ) => {
        $(#[$meta])*
        #[inline(never)]
        $vis fn $name ( $( $arg : $arg_ty ),* ) -> $ret_ty {
            let __callee = stringify!($name);
            let __arg_bytes: Vec<Vec<Option<u8>>> = vec![
                $( $crate::trace_observer::capture_value_bytes(&$arg) ),*
            ];
            let __arg_reprs: Vec<String> = vec![
                $( $crate::trace_observer::TraceCapture::trace_repr(&$arg) ),*
            ];
            $crate::trace_observer::record_call_enter(__callee, __arg_bytes, __arg_reprs);

            if let Some(__action) = $crate::trace_observer::pop_scheduled_action(__callee) {
                match __action {
                    $crate::trace_observer::EnvAction::ReturnBytes(__raw) => {
                        match <$ret_ty as $crate::trace_observer::FromScheduleBytes>::from_schedule_bytes(&__raw) {
                            Ok(__val) => {
                                let __ret_bytes = $crate::trace_observer::capture_value_bytes(&__val);
                                let __ret_repr = $crate::trace_observer::TraceCapture::trace_repr(&__val);
                                $crate::trace_observer::record_call_return(
                                    __callee,
                                    __ret_bytes,
                                    __ret_repr,
                                );
                                return __val;
                            }
                            Err(__err) => {
                                $crate::trace_observer::record_schedule_error(
                                    __callee,
                                    __err.clone(),
                                );
                                std::panic::panic_any(
                                    $crate::trace_observer::ScheduleDecodeErrorPayload {
                                        callee: __callee.to_string(),
                                        error: __err,
                                    },
                                );
                            }
                        }
                    }
                    $crate::trace_observer::EnvAction::Unwind { message } => {
                        $crate::trace_observer::record_call_unwind(__callee, &message);
                        panic!("{message}");
                    }
                    $crate::trace_observer::EnvAction::Abort { reason } => {
                        $crate::trace_observer::record_call_unwind(
                            __callee,
                            &format!("abort:{reason}"),
                        );
                        std::panic::panic_any($crate::trace_observer::ScheduledAbortPayload {
                            callee: __callee.to_string(),
                            reason,
                        });
                    }
                }
            }

            let __res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || -> $ret_ty {
                $body
            }));
            match __res {
                Ok(__val) => {
                    let __ret_bytes = $crate::trace_observer::capture_value_bytes(&__val);
                    let __ret_repr = $crate::trace_observer::TraceCapture::trace_repr(&__val);
                    $crate::trace_observer::record_call_return(__callee, __ret_bytes, __ret_repr);
                    __val
                }
                Err(__payload) => {
                    if __payload.is::<$crate::trace_observer::ScheduledAbortPayload>()
                        || __payload.is::<$crate::trace_observer::ScheduleDecodeErrorPayload>()
                    {
                        std::panic::resume_unwind(__payload);
                    }
                    let __msg = $crate::trace_observer::panic_payload_message(&*__payload);
                    $crate::trace_observer::record_call_unwind(__callee, &__msg);
                    std::panic::resume_unwind(__payload);
                }
            }
        }
    };
}
