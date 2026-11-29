// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Fixed-size array, reference, and raw-pointer implementations of
//! `TraceCapture` and `FromScheduleBytes`.

use super::{
    super::*, FromScheduleBytes, ScheduleError, TraceCapture, check_exact_schedule_len,
    write_le_some,
};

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
