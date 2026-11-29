// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Declarative `#[macro_export]` macro for schedule-aware traced boundary
//! functions.

#[cfg(doc)]
use super::{EnvSchedule, FromScheduleBytes, ScheduleDecodeErrorPayload, TraceRecorder};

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
