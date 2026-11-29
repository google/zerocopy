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

#[cfg(test)]
mod tests {
    use super::*;

    fn assert_ptr_capture<T: TraceCapture>(val: &T, expected_addr: usize) {
        let mut dst = vec![None; mem::size_of::<usize>()];
        val.write_captured_bytes(&mut dst);
        let expected: Vec<Option<u8>> = expected_addr.to_le_bytes().into_iter().map(Some).collect();
        assert_eq!(dst, expected);
        assert_eq!(val.trace_repr(), format!("ptr({expected_addr:#x})"));
    }

    #[test]
    fn array_trace_capture_writes_elements_at_stride_and_formats_repr() {
        let arr = [0x0102u16, 0x0304u16, 0x0506u16];
        let mut dst = [None; 6];
        arr.write_captured_bytes(&mut dst);
        assert_eq!(dst, [Some(0x02), Some(0x01), Some(0x04), Some(0x03), Some(0x06), Some(0x05)]);
        assert_eq!(arr.trace_repr(), "[258,772,1286]");

        let mut short = [None; 3];
        arr.write_captured_bytes(&mut short);
        assert_eq!(short, [Some(0x02), Some(0x01), None]);

        let empty: [u16; 0] = [];
        let mut empty_dst: [Option<u8>; 0] = [];
        empty.write_captured_bytes(&mut empty_dst);
        assert_eq!(empty.trace_repr(), "[]");
    }

    #[test]
    fn array_from_schedule_bytes_decodes_elements_and_rejects_invalid_inputs() {
        assert_eq!(
            <[u16; 3]>::from_schedule_bytes(&[0x02, 0x01, 0x04, 0x03, 0x06, 0x05]),
            Ok([0x0102u16, 0x0304u16, 0x0506u16])
        );
        assert_eq!(<[u16; 0]>::from_schedule_bytes(&[]), Ok([]));
        assert_eq!(
            <[u16; 3]>::from_schedule_bytes(&[0u8; 5]),
            Err(ScheduleError::PayloadSizeMismatch {
                context: "[T; N]".to_string(),
                expected: 6,
                actual: 5,
            })
        );
        match <[bool; 2]>::from_schedule_bytes(&[0x00, 0x02]) {
            Err(ScheduleError::InvalidBitPattern { context, .. }) => assert_eq!(context, "bool"),
            other => panic!("expected InvalidBitPattern for bool, got {other:?}"),
        }
    }

    #[test]
    fn pointer_and_reference_trace_capture_records_non_zero_and_null_addresses() {
        let val_a: u32 = 1;
        let mut val_b: u32 = 2;
        let addr_a = core::ptr::from_ref(&val_a).addr();
        let addr_b = core::ptr::from_ref(&val_b).addr();
        assert_ne!(addr_a, 0);
        assert_ne!(addr_b, 0);

        let ref_a: &u32 = &val_a;
        let ptr_const: *const u32 = &raw const val_a;
        assert_ptr_capture(&ref_a, addr_a);
        assert_ptr_capture(&ptr_const, addr_a);

        let mut_b: &mut u32 = &mut val_b;
        assert_ptr_capture(&mut_b, addr_b);
        let ptr_mut: *mut u32 = &raw mut val_b;
        assert_ptr_capture(&ptr_mut, addr_b);

        assert_ptr_capture(&core::ptr::null::<u32>(), 0);
        assert_ptr_capture(&core::ptr::null_mut::<u32>(), 0);
    }
}
