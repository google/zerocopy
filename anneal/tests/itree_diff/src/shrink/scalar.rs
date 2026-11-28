// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Non-monotonic candidate reduction for scalar arguments.

/// Enumerate strictly smaller `u32` candidates (`cand < v`) sorted in ascending
/// magnitude without assuming threshold monotonicity: includes `0..=12`, powers
/// of two and `(1 << k) - 1`, dyadic/midpoint fractions (`v / 8`, `v / 4`,
/// `(3 * v) / 8`, `v / 2`, `(5 * v) / 8`, `(3 * v) / 4`, `(7 * v) / 8`),
/// decimal quotients (`v / 100`, `v / 10`), byte-masked prefixes and byte
/// shifts, single-bit clears `v & !(1 << k)`, and immediate predecessors toward
/// `0` (`v - 8`, `v - 4`, `v - 2`, `v - 1`).
pub fn smaller_u32_candidates(v: u32) -> Vec<u32> {
    if v == 0 {
        return Vec::new();
    }
    let mut cands = Vec::with_capacity(48);
    for small in 0..=12u32 {
        if small < v {
            cands.push(small);
        }
    }
    for k in 0..32u32 {
        let pow = 1u32 << k;
        if pow < v {
            cands.push(pow);
        }
        let mask = pow.saturating_sub(1);
        if mask < v {
            cands.push(mask);
        }
        if (v & pow) != 0 {
            cands.push(v & !pow);
        }
    }
    for num in 1..=7u64 {
        let frac = ((u64::from(v) * num) / 8) as u32;
        if frac < v {
            cands.push(frac);
        }
    }
    for dec in [v / 100, v / 10] {
        if dec < v {
            cands.push(dec);
        }
    }
    for masked in [v & 0xFF, v & 0xFFFF, v & 0x00FF_FFFF, v >> 8, v >> 16, v >> 24] {
        if masked < v {
            cands.push(masked);
        }
    }
    for delta in [8u32, 4, 2, 1] {
        let sub = v.saturating_sub(delta);
        if sub < v {
            cands.push(sub);
        }
    }
    cands.retain(|&c| c < v);
    cands.sort_unstable();
    cands.dedup();
    cands
}

/// Narrow an unsigned `u32` scalar to a fixed point over
/// [`smaller_u32_candidates`] without discarding smaller candidates when a
/// midpoint fails to reproduce `pred`.
pub fn shrink_u32_non_monotonic(initial: u32, mut pred: impl FnMut(u32) -> bool) -> u32 {
    let mut cur = initial;
    while cur > 0 {
        let mut reduced = None;
        for cand in smaller_u32_candidates(cur) {
            if pred(cand) {
                reduced = Some(cand);
                break;
            }
        }
        match reduced {
            Some(next) => cur = next,
            None => break,
        }
    }
    cur
}

/// Enumerate signed `i32` candidates strictly simpler than `v` under the
/// well-founded order `(|a|, a < 0) < (|v|, v < 0)` (smaller magnitude first,
/// preferring `+m` over `-m`), including `0`, `1`, `-1`, sign-flip `|v|`,
/// signed dyadic fractions and bit clears, and unit steps `v - 1` / `v + 1`
/// toward `0`.
pub fn smaller_i32_candidates(v: i32) -> Vec<i32> {
    if v == 0 {
        return Vec::new();
    }
    let v_key = (v.unsigned_abs(), v < 0);
    let mut cands = vec![0, 1, -1];
    if let Some(pos) = v.checked_abs() {
        cands.push(pos);
    }
    cands.push(if v > 0 { v - 1 } else { v + 1 });
    for u in smaller_u32_candidates(v.unsigned_abs()) {
        if let Ok(pos) = i32::try_from(u) {
            cands.push(pos);
            if let Some(neg) = pos.checked_neg() {
                cands.push(neg);
            }
        }
    }
    cands.retain(|&c| (c.unsigned_abs(), c < 0) < v_key);
    cands.sort_by_key(|&c| (c.unsigned_abs(), c < 0));
    cands.dedup();
    cands
}

/// Narrow a signed `i32` scalar to a fixed point over
/// [`smaller_i32_candidates`] without assuming threshold monotonicity.
pub fn shrink_i32_non_monotonic(initial: i32, mut pred: impl FnMut(i32) -> bool) -> i32 {
    let mut cur = initial;
    while cur != 0 {
        let mut reduced = None;
        for cand in smaller_i32_candidates(cur) {
            if pred(cand) {
                reduced = Some(cand);
                break;
            }
        }
        match reduced {
            Some(next) => cur = next,
            None => break,
        }
    }
    cur
}
