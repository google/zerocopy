// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use super::*;

pub(super) fn shrink_param_values<F: FnMut(&GenProgram) -> ShrinkOutcome>(
    best: &mut GenProgram,
    oracle: &mut MemoizedOracle<F>,
) -> bool {
    let n = best.params.len();
    if n == 0 {
        return false;
    }
    let mut improved = false;
    let mut converged = vec![false; n];
    while !converged.iter().all(|&c| c) {
        for idx in 0..n {
            if converged[idx] {
                continue;
            }
            if oracle.budget_exhausted {
                return improved;
            }
            let (did_narrow, finished_scan) = narrow_single_param(best, idx, oracle);
            if did_narrow {
                improved = true;
                converged.fill(false);
            }
            if finished_scan {
                converged[idx] = true;
            }
            if oracle.budget_exhausted || !finished_scan {
                return improved;
            }
        }
    }
    improved
}

fn narrow_single_param<F: FnMut(&GenProgram) -> ShrinkOutcome>(
    best: &mut GenProgram,
    idx: usize,
    oracle: &mut MemoizedOracle<F>,
) -> (bool, bool) {
    let mut improved = false;
    loop {
        if oracle.budget_exhausted {
            return (improved, false);
        }
        let cur_val = best.params[idx].value.clone();
        let cur_rank = value_rank(&cur_val);
        let cands = value_narrowing_candidates(&cur_val);
        let mut accepted = false;
        for cand_val in cands {
            if value_rank(&cand_val) >= cur_rank {
                continue;
            }
            let mut cand = best.clone();
            cand.params[idx].value = cand_val;
            match oracle.eval(&cand) {
                Some(true) => {
                    *best = cand;
                    improved = true;
                    accepted = true;
                    break;
                }
                Some(false) => {}
                None => return (improved, false),
            }
        }
        if !accepted {
            return (improved, true);
        }
    }
}

/// Strictly simpler candidate values in ascending [`value_rank`] order without
/// monotonicity assumptions (a rejected intermediate probe never prunes
/// remaining candidates).
pub(super) fn int_narrowing_candidates(k: IntKind, cur_bits: u128) -> Vec<MirValue> {
    let mask = k.mask();
    let cur_masked = cur_bits & mask;
    if cur_masked == 0 {
        return Vec::new();
    }
    let cur_val = MirValue::Int { int_kind: k, bits: cur_masked };
    let cur_rank = value_rank(&cur_val);

    let mag = if k.is_signed() { k.to_signed_i128(cur_masked).unsigned_abs() } else { cur_masked };

    let mut mags = BTreeSet::new();
    for small in 0u128..=12 {
        if small < mag {
            mags.insert(small);
        }
    }

    const SPARSE_POW2_BITS: &[u32] = &[4, 5, 6, 7, 8, 12, 16, 24, 31, 32, 48, 63, 64, 96, 127];
    for &b in SPARSE_POW2_BITS {
        if b < k.bits() {
            let p = 1u128 << b;
            if p < mag {
                mags.insert(p);
            }
        }
    }
    if mag >= 2 {
        let top_bit = 127 - mag.leading_zeros();
        let highest_pow2 = 1u128 << top_bit;
        for shift in [0u32, 1, 2] {
            let p = highest_pow2 >> shift;
            if p > 0 && p < mag {
                mags.insert(p);
            }
        }
    }

    for byte_mask in [0xFFu128, 0xFFFF, 0xFFFF_FFFF, 0xFFFF_FFFF_FFFF_FFFF] {
        if byte_mask < mag {
            mags.insert(byte_mask);
        }
    }

    for num in 1u128..=7 {
        let dyadic = (mag >> 3) * num + (((mag & 7) * num) >> 3);
        if dyadic < mag {
            mags.insert(dyadic);
        }
    }

    let set_bits: Vec<u32> = (0..k.bits()).filter(|&b| ((mag >> b) & 1) == 1).collect();
    if set_bits.len() <= 16 {
        for b in set_bits {
            mags.insert(mag & !(1u128 << b));
        }
    } else {
        for &b in set_bits.iter().take(8).chain(set_bits.iter().rev().take(8)) {
            mags.insert(mag & !(1u128 << b));
        }
    }

    mags.insert(mag.saturating_sub(2));
    mags.insert(mag.saturating_sub(1));

    let mut out = Vec::new();
    if !k.is_signed() {
        for m in mags {
            out.push(MirValue::Int { int_kind: k, bits: m & mask });
        }
    } else {
        let sv = k.to_signed_i128(cur_masked);
        let max_pos = (1u128 << (k.bits() - 1)) - 1;
        if sv > 0 {
            if sv > 1 {
                out.push(MirValue::Int { int_kind: k, bits: mask }); // -1
            }
            for m in mags {
                if m <= max_pos {
                    out.push(MirValue::Int { int_kind: k, bits: m & mask });
                }
            }
        } else {
            out.push(MirValue::Int { int_kind: k, bits: mag.min(max_pos) & mask });
            for small in 0u128..=12 {
                if small <= max_pos && small <= mag {
                    out.push(MirValue::Int { int_kind: k, bits: small & mask });
                }
            }
            for m in mags {
                if m >= 1 && m < mag {
                    let neg_bits = 0u128.wrapping_sub(m) & mask;
                    out.push(MirValue::Int { int_kind: k, bits: neg_bits });
                }
            }
        }
    }

    out.retain(|v| value_rank(v) < cur_rank);
    out.sort_by_key(value_rank);
    out.dedup();
    out
}

/// Strictly simpler candidate values for scalar and enum parameters.
pub(super) fn value_narrowing_candidates(val: &MirValue) -> Vec<MirValue> {
    let mut out = Vec::new();
    match val {
        MirValue::Int { int_kind, bits } => {
            return int_narrowing_candidates(*int_kind, *bits);
        }
        MirValue::Bool { value: true } => {
            out.push(MirValue::Bool { value: false });
        }
        MirValue::Char { scalar } => {
            let mut raw = vec![0u32, u32::from(b'A')];
            if *scalar > 1 {
                let half = *scalar / 2;
                if char::from_u32(half).is_some() {
                    raw.push(half);
                }
                let prev = if *scalar == 0xE000 { 0xD7FF } else { *scalar - 1 };
                if char::from_u32(prev).is_some() {
                    raw.push(prev);
                }
            }
            let cur_rank = value_rank(val);
            for sc in raw {
                let mv = MirValue::Char { scalar: sc };
                if value_rank(&mv) < cur_rank && !out.contains(&mv) {
                    out.push(mv);
                }
            }
        }
        MirValue::Ordering { value } => {
            if *value != OrderingKind::Equal {
                out.push(MirValue::Ordering { value: OrderingKind::Equal });
            }
            if *value == OrderingKind::Greater {
                out.push(MirValue::Ordering { value: OrderingKind::Less });
            }
        }
        MirValue::Enum { enum_type, variant_index, .. } if *variant_index > 0 => {
            if let Some(ek) =
                crate::r#gen::GenEnumKind::ALL.iter().copied().find(|k| k.rust_name() == enum_type)
            {
                out.push(ek.mir_value(0));
                if *variant_index > 1 {
                    out.push(ek.mir_value(variant_index - 1));
                }
            }
        }
        _ => {}
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::r#gen::GenEnumKind;
    #[test]
    fn param_narrowing_candidates_cover_scalars_signs_chars_and_enums() {
        let nc = value_narrowing_candidates;
        assert!(nc(&MirValue::Int { int_kind: IntKind::U32, bits: 0 }).is_empty());
        assert!(nc(&MirValue::Unit).is_empty() && nc(&MirValue::Bool { value: false }).is_empty());
        assert_eq!(nc(&MirValue::Bool { value: true }), vec![MirValue::Bool { value: false }]);
        assert_eq!(
            nc(&MirValue::Ordering { value: OrderingKind::Greater }),
            vec![
                MirValue::Ordering { value: OrderingKind::Equal },
                MirValue::Ordering { value: OrderingKind::Less },
            ]
        );
        assert_eq!(nc(&MirValue::Ordering { value: OrderingKind::Equal }), vec![]);
        let neg = nc(&MirValue::Int { int_kind: IntKind::I8, bits: (-40i8 as u8) as u128 });
        assert!(neg.windows(2).all(|w| value_rank(&w[0]) < value_rank(&w[1])));
        assert!(neg.contains(&MirValue::Int { int_kind: IntKind::I8, bits: 40 }));
        assert!(
            neg.contains(&MirValue::Int { int_kind: IntKind::I8, bits: (-20i8 as u8) as u128 })
        );
        let ch = nc(&MirValue::Char { scalar: 0xE000 });
        assert!(ch.contains(&MirValue::Char { scalar: 0xD7FF }));
        assert!(nc(&MirValue::Char { scalar: 0 }).is_empty());
        let ek = GenEnumKind::ALL[0];
        assert_eq!(nc(&ek.mir_value(2)), vec![ek.mir_value(0), ek.mir_value(1)]);
        assert!(nc(&ek.mir_value(0)).is_empty());
    }
}
