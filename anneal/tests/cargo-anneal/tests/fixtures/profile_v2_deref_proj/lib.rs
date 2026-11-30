// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#[repr(C)]
pub struct WithTailZst {
    pub a: u32,
    pub z: [u8; 0],
}

#[repr(C)]
pub struct WithHeadZst {
    pub z: [u8; 0],
    pub a: u32,
}

#[repr(C)]
pub struct PairU32 {
    pub a: u32,
    pub b: u32,
}

pub unsafe fn read_tail_zst(p: *const WithTailZst) -> u64 {
    let _z: [u8; 0] = (*p).z;
    42
}

pub unsafe fn read_arr_tail_zst(p: *const [WithTailZst; 2]) -> u64 {
    let _z: [u8; 0] = (*p)[1].z;
    43
}

pub unsafe fn read_head_zst(p: *const WithHeadZst) -> u64 {
    let _z: [u8; 0] = (*p).z;
    44
}

pub unsafe fn addr_of_field_a_const(p: *const PairU32) -> *const u32 {
    &raw const (*p).a
}

pub unsafe fn addr_of_field_a_mut(p: *mut PairU32) -> *mut u32 {
    &raw mut (*p).a
}

pub unsafe fn addr_of_field_b_const(p: *const PairU32) -> *const u32 {
    &raw const (*p).b
}

pub unsafe fn addr_of_arr_elem_const(p: *const [u32; 2]) -> *const u32 {
    &raw const (*p)[0]
}

pub unsafe fn read_field_a_direct(p: *const PairU32) -> u32 {
    (*p).a
}

pub unsafe fn write_field_a(p: *mut PairU32, v: u32) -> u32 {
    (*p).a = v;
    v
}

pub unsafe fn write_tail_zst(p: *mut WithTailZst) -> u64 {
    (*p).z = [];
    55
}

pub unsafe fn write_head_zst(p: *mut WithHeadZst) -> u64 {
    (*p).z = [];
    56
}
