// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Caller-frame snapshots and the caller-frame preservation law.

use super::*;

/// Snapshot of caller-frame local slots and caller-visible allocation bytes
/// taken immediately before and after a callee invocation or unwind cleanup.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallerFrameSnapshot {
    /// Named/indexed local slots mapped to layout-aware byte views (`None` =
    /// padding or uninit).
    pub locals: BTreeMap<String, Vec<Option<u8>>>,
    /// Allocation IDs mapped to layout-aware byte views (`None` = padding or
    /// uninit).
    pub allocs: BTreeMap<u64, Vec<Option<u8>>>,
}

impl CallerFrameSnapshot {
    pub fn locals_digest(&self) -> String {
        let json = serde_json::to_string(&self.locals).unwrap_or_default();
        sha256_hex(json.as_bytes())
    }

    pub fn mem_digest(&self) -> String {
        let slots: Vec<Vec<Option<u8>>> = self.allocs.values().cloned().collect();
        compute_boundary_mem_digest(&slots)
    }
}

/// Verification receipt for the caller-frame preservation law across call and
/// cleanup-unwind boundaries.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallerFrameLaw {
    pub caller_locals_preserved: bool,
    pub untouched_alloc_bytes_preserved: bool,
    pub padding_mask_respected: bool,
    pub violations: Vec<String>,
}

impl Default for CallerFrameLaw {
    fn default() -> Self {
        Self::all_satisfied()
    }
}

impl CallerFrameLaw {
    pub fn all_satisfied() -> Self {
        Self {
            caller_locals_preserved: true,
            untouched_alloc_bytes_preserved: true,
            padding_mask_respected: true,
            violations: Vec::new(),
        }
    }

    pub fn is_satisfied(&self) -> bool {
        self.caller_locals_preserved
            && self.untouched_alloc_bytes_preserved
            && self.padding_mask_respected
            && self.violations.is_empty()
    }

    /// Compare `before` and `after` caller snapshots, verifying:
    /// 1. Every local not listed in `allowed_modified_locals` is preserved.
    /// 2. Every allocation not listed in `allowed_modified_allocs` has every
    ///    initialized byte preserved.
    /// 3. Padding offsets (`None` in `before`) are never silently treated as
    ///    initialized mismatches or overwritten with spurious bytes on
    ///    untouched slots.
    pub fn verify(
        before: &CallerFrameSnapshot,
        after: &CallerFrameSnapshot,
        allowed_modified_locals: &[&str],
        allowed_modified_allocs: &[u64],
    ) -> Self {
        let mut caller_locals_preserved = true;
        let mut untouched_alloc_bytes_preserved = true;
        let mut padding_mask_respected = true;
        let mut violations = Vec::new();

        for (local_name, before_bytes) in &before.locals {
            if allowed_modified_locals.contains(&local_name.as_str()) {
                continue;
            }
            match after.locals.get(local_name) {
                None => {
                    caller_locals_preserved = false;
                    violations.push(format!("caller local `{local_name}` disappeared after call"));
                }
                Some(after_bytes) => {
                    if before_bytes.len() != after_bytes.len() {
                        caller_locals_preserved = false;
                        violations.push(format!(
                            "caller local `{local_name}` size changed: {} -> {}",
                            before_bytes.len(),
                            after_bytes.len()
                        ));
                    } else {
                        for (idx, (b, a)) in before_bytes.iter().zip(after_bytes.iter()).enumerate()
                        {
                            match (b, a) {
                                (Some(x), Some(y)) if x != y => {
                                    caller_locals_preserved = false;
                                    violations.push(format!(
                                        "caller local `{local_name}` byte[{idx}] mutated: {x:#04x} -> {y:#04x}"
                                    ));
                                }
                                (None, Some(y)) => {
                                    padding_mask_respected = false;
                                    violations.push(format!(
                                        "caller local `{local_name}` padding byte[{idx}] leaked/initialized to {y:#04x}"
                                    ));
                                }
                                (Some(x), None) => {
                                    caller_locals_preserved = false;
                                    padding_mask_respected = false;
                                    violations.push(format!(
                                        "caller local `{local_name}` initialized byte[{idx}] ({x:#04x}) cleared to padding/uninit"
                                    ));
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
        }

        for (alloc_id, before_bytes) in &before.allocs {
            if allowed_modified_allocs.contains(alloc_id) {
                continue;
            }
            match after.allocs.get(alloc_id) {
                None => {
                    untouched_alloc_bytes_preserved = false;
                    violations.push(format!("untouched allocation #{alloc_id} disappeared"));
                }
                Some(after_bytes) => {
                    if before_bytes.len() != after_bytes.len() {
                        untouched_alloc_bytes_preserved = false;
                        violations.push(format!(
                            "untouched allocation #{alloc_id} length changed: {} -> {}",
                            before_bytes.len(),
                            after_bytes.len()
                        ));
                    } else {
                        for (idx, (b, a)) in before_bytes.iter().zip(after_bytes.iter()).enumerate()
                        {
                            match (b, a) {
                                (Some(x), Some(y)) if x != y => {
                                    untouched_alloc_bytes_preserved = false;
                                    violations.push(format!(
                                        "untouched allocation #{alloc_id} byte[{idx}] mutated: {x:#04x} -> {y:#04x}"
                                    ));
                                }
                                (None, Some(y)) => {
                                    padding_mask_respected = false;
                                    violations.push(format!(
                                        "untouched allocation #{alloc_id} padding byte[{idx}] leaked value {y:#04x}"
                                    ));
                                }
                                (Some(x), None) => {
                                    untouched_alloc_bytes_preserved = false;
                                    padding_mask_respected = false;
                                    violations.push(format!(
                                        "untouched allocation #{alloc_id} byte[{idx}] ({x:#04x}) cleared"
                                    ));
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
        }

        Self {
            caller_locals_preserved,
            untouched_alloc_bytes_preserved,
            padding_mask_respected,
            violations,
        }
    }

    pub fn merge(&mut self, other: &Self) {
        self.caller_locals_preserved &= other.caller_locals_preserved;
        self.untouched_alloc_bytes_preserved &= other.untouched_alloc_bytes_preserved;
        self.padding_mask_respected &= other.padding_mask_respected;
        self.violations.extend(other.violations.iter().cloned());
    }
}
