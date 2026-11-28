// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! One-minimal `ddmin` reduction of step sequences.

use super::*;

/// Result of deterministic 1-minimal shrinking over a sequence of items.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SequenceShrinkOutcome<T> {
    pub original_len: usize,
    pub minimized: Vec<T>,
    pub predicate_evaluations: usize,
    pub succeeded: bool,
    pub is_one_minimal: bool,
}

impl<T> SequenceShrinkOutcome<T> {
    pub fn reduction_ratio(&self) -> f64 {
        if self.original_len == 0 {
            0.0
        } else {
            1.0 - (self.minimized.len() as f64 / self.original_len as f64)
        }
    }
}

/// Deterministically minimize `initial` using Zeller's `ddmin` algorithm until
/// a 1-minimal fixpoint is reached: removing ANY single element from
/// `minimized` causes `predicate` to return `false`.
pub fn shrink_sequence_1_minimal<T, F>(initial: &[T], mut predicate: F) -> SequenceShrinkOutcome<T>
where
    T: Clone,
    F: FnMut(&[T]) -> bool,
{
    let mut evals = 1usize;
    if !predicate(initial) {
        return SequenceShrinkOutcome {
            original_len: initial.len(),
            minimized: initial.to_vec(),
            predicate_evaluations: evals,
            succeeded: false,
            is_one_minimal: false,
        };
    }

    let mut best = initial.to_vec();
    if best.is_empty() {
        return SequenceShrinkOutcome {
            original_len: 0,
            minimized: best,
            predicate_evaluations: evals,
            succeeded: true,
            is_one_minimal: true,
        };
    }

    // Fast path: check empty sequence first.
    evals += 1;
    if predicate(&[]) {
        best.clear();
        return SequenceShrinkOutcome {
            original_len: initial.len(),
            minimized: best,
            predicate_evaluations: evals,
            succeeded: true,
            is_one_minimal: true,
        };
    }

    let mut n = 2usize;
    while best.len() >= 2 {
        let len = best.len();
        let gran = n.min(len);
        let mut reduced = false;

        // Pass A: try reducing directly to a single partition subset.
        for i in 0..gran {
            let start = (i * len) / gran;
            let end = ((i + 1) * len) / gran;
            if start >= end || (end - start) == len {
                continue;
            }
            let subset = &best[start..end];
            evals += 1;
            if predicate(subset) {
                best = subset.to_vec();
                n = 2;
                reduced = true;
                break;
            }
        }
        if reduced {
            continue;
        }

        // Pass B: try removing each partition complement.
        for i in 0..gran {
            let start = (i * len) / gran;
            let end = ((i + 1) * len) / gran;
            if start >= end {
                continue;
            }
            let mut complement = Vec::with_capacity(len - (end - start));
            complement.extend_from_slice(&best[..start]);
            complement.extend_from_slice(&best[end..]);
            evals += 1;
            if predicate(&complement) {
                best = complement;
                n = (gran - 1).max(2);
                reduced = true;
                break;
            }
        }
        if reduced {
            continue;
        }

        if gran >= len {
            break;
        }
        n = (gran * 2).min(len);
    }

    // Final fixpoint sweep guaranteeing exact 1-minimality.
    loop {
        let mut changed = false;
        let mut idx = 0usize;
        while idx < best.len() {
            let mut cand = Vec::with_capacity(best.len() - 1);
            cand.extend_from_slice(&best[..idx]);
            cand.extend_from_slice(&best[idx + 1..]);
            evals += 1;
            if predicate(&cand) {
                best = cand;
                changed = true;
            } else {
                idx += 1;
            }
        }
        if !changed {
            break;
        }
    }

    SequenceShrinkOutcome {
        original_len: initial.len(),
        minimized: best,
        predicate_evaluations: evals,
        succeeded: true,
        is_one_minimal: true,
    }
}
