// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Category 2: padded `#[repr(C)]` structs and fieldless enums.

pub(in crate::corpus) const CAT2_ENUM_SRC: &str = r#"
#![no_std]

#[repr(u8)]
#[derive(Clone, Copy)]
pub enum DispatchMode {
    Add = 0,
    Sub = 1,
    Xor = 2,
    SelectLeft = 3,
}

#[inline(never)]
pub fn c_like_enum_dispatch(mode: DispatchMode, x: u32, y: u32) -> u32 {
    match mode {
        DispatchMode::Add => x + y,
        DispatchMode::Sub => {
            if x >= y {
                x - y
            } else {
                y - x
            }
        }
        DispatchMode::Xor => x ^ y,
        DispatchMode::SelectLeft => x,
    }
}
"#;

pub(in crate::corpus) const CAT2_ENUM_TRACED_SRC: &str = r#"
#[repr(u8)]
#[derive(Clone, Copy)]
pub enum DispatchMode {
    Add = 0,
    Sub = 1,
    Xor = 2,
    SelectLeft = 3,
}

impl anneal_rt::TraceCapture for DispatchMode {
    fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
        let raw = *self as u8;
        raw.write_captured_bytes(dst);
    }
    fn trace_repr(&self) -> String {
        format!("enum({})", *self as u8)
    }
}

#[inline(never)]
pub fn c_like_enum_dispatch(mode: DispatchMode, x: u32, y: u32) -> u32 {
    match mode {
        DispatchMode::Add => x.wrapping_add(y),
        DispatchMode::Sub => {
            if x >= y {
                x.wrapping_sub(y)
            } else {
                y.wrapping_sub(x)
            }
        }
        DispatchMode::Xor => x ^ y,
        DispatchMode::SelectLeft => x,
    }
}
"#;

pub(in crate::corpus) const CAT2_PADDED_PURE_SRC: &str = r#"
#![no_std]

#[repr(C)]
#[derive(Clone, Copy)]
pub struct PaddedHeader {
    pub tag: u8,
    pub len: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct NestedPair {
    pub flag: u8,
    pub left: u32,
    pub right: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct MaybeU32 {
    pub is_some: bool,
    pub val: u32,
}

#[inline(never)]
pub fn repr_c_padded_header(tag: u8, len: u32, bonus: u32) -> PaddedHeader {
    let out_len = if tag == 1 { len + bonus } else { len ^ bonus };
    PaddedHeader { tag, len: out_len }
}

#[inline(never)]
pub fn nested_padded_pair_sum(flag: u8, left: u32, right: u32, scale: u32) -> u32 {
    let pair = NestedPair { flag, left, right };
    let base = pair.left + pair.right;
    if pair.flag != 0 {
        base * scale
    } else {
        base
    }
}

#[inline(never)]
pub fn option_u32_map_or(is_some: bool, val: u32, fallback: u32, addend: u32) -> u32 {
    let opt = MaybeU32 { is_some, val };
    if opt.is_some {
        opt.val + addend
    } else {
        fallback
    }
}
"#;

pub(in crate::corpus) const CAT2_PADDED_TRACED_SRC: &str = r#"
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PaddedHeader {
    pub tag: u8,
    pub len: u32,
}

impl anneal_rt::TraceCapture for PaddedHeader {
    fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
        let off_tag = core::mem::offset_of!(PaddedHeader, tag);
        self.tag.write_captured_bytes(&mut dst[off_tag..off_tag + core::mem::size_of::<u8>()]);
        let off_len = core::mem::offset_of!(PaddedHeader, len);
        self.len.write_captured_bytes(&mut dst[off_len..off_len + core::mem::size_of::<u32>()]);
    }
    fn trace_repr(&self) -> String {
        format!("PaddedHeader{{tag={},len={}}}", self.tag, self.len)
    }
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NestedPair {
    pub flag: u8,
    pub left: u32,
    pub right: u32,
}

impl anneal_rt::TraceCapture for NestedPair {
    fn write_captured_bytes(&self, dst: &mut [Option<u8>]) {
        let o0 = core::mem::offset_of!(NestedPair, flag);
        self.flag.write_captured_bytes(&mut dst[o0..o0 + 1]);
        let o1 = core::mem::offset_of!(NestedPair, left);
        self.left.write_captured_bytes(&mut dst[o1..o1 + 4]);
        let o2 = core::mem::offset_of!(NestedPair, right);
        self.right.write_captured_bytes(&mut dst[o2..o2 + 4]);
    }
    fn trace_repr(&self) -> String {
        format!("NestedPair{{flag={},left={},right={}}}", self.flag, self.left, self.right)
    }
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MaybeU32 {
    pub is_some: bool,
    pub val: u32,
}

#[inline(never)]
pub fn repr_c_padded_header(tag: u8, len: u32, bonus: u32) -> PaddedHeader {
    let out_len = if tag == 1 { len + bonus } else { len ^ bonus };
    PaddedHeader { tag, len: out_len }
}

#[inline(never)]
pub fn nested_padded_pair_sum(flag: u8, left: u32, right: u32, scale: u32) -> u32 {
    let pair = NestedPair { flag, left, right };
    let cap = anneal_rt::capture_value_bytes(&pair);
    assert!(cap[1].is_none() && cap[2].is_none() && cap[3].is_none());
    let base = pair.left + pair.right;
    if pair.flag != 0 {
        base * scale
    } else {
        base
    }
}

#[inline(never)]
pub fn option_u32_map_or(is_some: bool, val: u32, fallback: u32, addend: u32) -> u32 {
    let opt = MaybeU32 { is_some, val };
    if opt.is_some {
        opt.val + addend
    } else {
        fallback
    }
}
"#;
