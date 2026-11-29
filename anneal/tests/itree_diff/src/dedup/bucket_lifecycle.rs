// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Witness eviction, bucket attachment, and open-bucket initialization helpers.

use super::*;

fn pick_scope_preserving_eviction_idx(
    witnesses: &[RetainedWitness],
    protected_repro_id: &str,
    incoming_scope: &str,
    target_scope: &str,
) -> Option<usize> {
    (0..witnesses.len())
        .rev()
        .find(|&evict_idx| {
            if !protected_repro_id.is_empty()
                && witnesses[evict_idx].repro_case_id == protected_repro_id
            {
                return false;
            }
            let mut remaining = incoming_scope.to_string();
            for (idx, w) in witnesses.iter().enumerate() {
                if idx != evict_idx {
                    remaining = merge_branch_scope(&remaining, &w.fingerprint.branch_scope);
                }
            }
            remaining == target_scope
        })
        .or_else(|| {
            witnesses.iter().rposition(|w| {
                protected_repro_id.is_empty() || w.repro_case_id != protected_repro_id
            })
        })
}

pub(super) fn attach_or_reopen_bucket(
    bucket: &mut BugBucket,
    fp: &CanonicalBugFingerprint,
    retained: RetainedWitness,
) -> DedupRecordOutcome {
    bucket.hit_count += 1;
    let target_scope = merge_branch_scope(&bucket.branch_scope, &fp.branch_scope);
    let scope_widened = target_scope != bucket.branch_scope;
    let was_fixed = bucket.status == BugStatus::Fixed;
    let repro_id = retained.repro_case_id.clone();

    if let Some(slot_idx) = bucket
        .witnesses
        .iter()
        .position(|w| w.minimized_skeleton_hash == retained.minimized_skeleton_hash)
    {
        let slot_merged_scope = merge_branch_scope(
            &bucket.witnesses[slot_idx].fingerprint.branch_scope,
            &fp.branch_scope,
        );
        if was_fixed {
            reopen_bucket_with_primary(bucket, fp, &retained);
            bucket.witnesses[slot_idx] = retained;
        }
        bucket.witnesses[slot_idx].fingerprint.branch_scope = slot_merged_scope;
        sync_bucket_scope(bucket);
        return DedupRecordOutcome::DuplicateHit {
            bug_id: bucket.bug_id.clone(),
            repro_case_id: repro_id,
            hit_count: bucket.hit_count,
        };
    }

    if was_fixed || scope_widened {
        // When reopening Fixed, any prior witness may be evicted (including
        // the old Fixed primary) so `target_scope` stays preserved; when
        // widening Open, keep `bucket.repro_case_id` in `witnesses`.
        let protected_repro = if was_fixed { "" } else { &bucket.repro_case_id };
        while bucket.witnesses.len() >= MAX_WITNESSES_PER_BUG {
            let Some(evict_idx) = pick_scope_preserving_eviction_idx(
                &bucket.witnesses,
                protected_repro,
                &fp.branch_scope,
                &target_scope,
            ) else {
                break;
            };
            bucket.witnesses.remove(evict_idx);
        }
    }

    if bucket.witnesses.len() < MAX_WITNESSES_PER_BUG {
        if was_fixed {
            reopen_bucket_with_primary(bucket, fp, &retained);
        }
        bucket.witnesses.push(retained);
        sync_bucket_scope(bucket);
        return DedupRecordOutcome::NewSkeletonAttached {
            bug_id: bucket.bug_id.clone(),
            repro_case_id: repro_id,
            retained_count: bucket.witnesses.len(),
        };
    }

    sync_bucket_scope(bucket);
    DedupRecordOutcome::DuplicateHit {
        bug_id: bucket.bug_id.clone(),
        repro_case_id: repro_id,
        hit_count: bucket.hit_count,
    }
}

pub(super) fn make_open_bug_bucket(
    bug_id: String,
    repo: &str,
    fp: CanonicalBugFingerprint,
    sig: &ShrinkFailureSignature,
    retained: RetainedWitness,
    exposed_on_main: bool,
    head_sha: &str,
) -> BugBucket {
    let summary = format_bug_summary(&fp, retained.evals, retained.converged_1_minimal);
    BugBucket {
        bug_id,
        repo: repo.to_string(),
        branch_scope: fp.branch_scope.clone(),
        exposed_on_main,
        dialect_key: fp.dialect_key.clone(),
        source: ITREE_FUZZER_SOURCE.to_string(),
        status: BugStatus::Open,
        severity: derive_severity(sig).to_string(),
        witness_polarity: derive_witness_polarity(sig).to_string(),
        primary_fingerprint: fp,
        summary,
        tracking_url: String::new(),
        repro_case_id: retained.repro_case_id.clone(),
        introduced_sha: head_sha.to_string(),
        fixed_sha: String::new(),
        witnesses: vec![retained],
        hit_count: 1,
        split_children: Vec::new(),
    }
}

pub(super) fn skeleton_prefix6(skel_hash: &str) -> String {
    skel_hash.chars().take(6).collect()
}
