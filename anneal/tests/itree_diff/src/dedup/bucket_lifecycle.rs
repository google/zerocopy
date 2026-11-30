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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{outcome::UbFaultClass, shrink::ShrinkFailureSignature};

    fn mk_w(case_id: &str, scope: &str, skel: &str, p0: bool) -> RetainedWitness {
        let (verdict_kind, mismatch_category) =
            if p0 { ("unsound_accept", "missed_ub") } else { ("sm", "spurious_lean_ub") };
        let sigs = vec!["assign".into()];
        let fp = CanonicalBugFingerprint::new(scope, "mir_v1", "vc", sigs, "ub", "ret", skel);
        RetainedWitness {
            minimized_skeleton_hash: skel.into(),
            repro_case_id: case_id.into(),
            signature: ShrinkFailureSignature {
                verdict_kind,
                ref_outcome_kind: "fault_ub",
                lean_outcome_kind: "returned",
                mismatch_category,
                ref_ub_class: Some(UbFaultClass::PointerOrMemoryAccess),
                lean_ub_class: None,
                lean_fault_site_kind: "returned".into(),
                metamorphic_relations: Vec::new(),
                metamorphic_leg_kinds: String::new(),
                spine_relation: None,
            },
            fingerprint: fp,
            program: None,
            shrinkable_case: None,
            repro_schedule: None,
            repro_rust_source: String::new(),
            mir_lean_source: String::new(),
            first_seen_sha: "seen".into(),
            evals: 4,
            converged_1_minimal: true,
        }
    }

    fn mk_b(id: &str, case: &str, scope: &str, skel: &str) -> BugBucket {
        let w = mk_w(case, scope, skel, false);
        let fp = w.fingerprint.clone();
        let sig = w.signature.clone();
        make_open_bug_bucket(id.into(), "zc", fp, &sig, w, false, "i")
    }

    fn attach(b: &mut BugBucket, w: RetainedWitness) -> DedupRecordOutcome {
        let fp = w.fingerprint.clone();
        attach_or_reopen_bucket(b, &fp, w)
    }

    #[test]
    fn prefix_and_make_open_bucket_initialize_expected_fields() {
        assert_eq!(skeleton_prefix6("abcdef123456"), "abcdef");
        assert_eq!(skeleton_prefix6("abc"), "abc");

        let b = mk_b("B1", "c0", "unstable_only", "s0");
        assert_eq!(b.bug_id, "B1");
        assert_eq!(b.repo, "zc");
        assert_eq!(b.branch_scope, "unstable_only");
        assert!(!b.exposed_on_main);
        assert_eq!(b.source, ITREE_FUZZER_SOURCE);
        assert_eq!(b.status, BugStatus::Open);
        assert_eq!(b.severity, "P2");
        assert_eq!(b.witness_polarity, "spurious_lean_ub");
        assert_eq!(b.repro_case_id, "c0");
        assert_eq!(b.introduced_sha, "i");
        assert!(b.fixed_sha.is_empty());
        assert!(b.tracking_url.is_empty());
        assert_eq!(b.witnesses.len(), 1);
        assert_eq!(b.hit_count, 1);
        assert!(b.split_children.is_empty());
    }

    #[test]
    fn attach_reopen_and_scope_preserving_eviction_handle_full_and_fixed_buckets() {
        let mut b = mk_b("B2", "c0", "unstable_only", "s0");

        let out = attach(&mut b, mk_w("c0-m", "main", "s0", false));
        assert!(matches!(out, DedupRecordOutcome::DuplicateHit { hit_count: 2, .. }));
        assert_eq!(b.branch_scope, "both");
        assert!(b.exposed_on_main);
        assert_eq!(b.witnesses[0].fingerprint.branch_scope, "both");

        b.status = BugStatus::Fixed;
        b.fixed_sha = "sha-f".into();
        let out = attach(&mut b, mk_w("c0-r", "main", "s0", true));
        assert!(matches!(out, DedupRecordOutcome::DuplicateHit { hit_count: 3, .. }));
        assert_eq!(b.status, BugStatus::Open);
        assert!(b.fixed_sha.is_empty());
        assert_eq!(b.severity, "P0");
        assert_eq!(b.repro_case_id, "c0-r");
        assert_eq!(b.witnesses[0].repro_case_id, "c0-r");

        let mut full = mk_b("B3", "prim", "unstable_only", "k0");
        for i in 1..MAX_WITNESSES_PER_BUG {
            let w = mk_w(&format!("c{i}"), "unstable_only", &format!("k{i}"), false);
            assert!(matches!(
                attach(&mut full, w),
                DedupRecordOutcome::NewSkeletonAttached { retained_count, .. }
                    if retained_count == i + 1
            ));
        }

        let out = attach(&mut full, mk_w("c8", "unstable_only", "k8", false));
        assert!(matches!(out, DedupRecordOutcome::DuplicateHit { .. }));
        assert_eq!(full.witnesses.len(), MAX_WITNESSES_PER_BUG);

        let out = attach(&mut full, mk_w("c9", "main", "k9", false));
        assert!(matches!(out, DedupRecordOutcome::NewSkeletonAttached { retained_count: 8, .. }));
        assert_eq!(full.branch_scope, "both");
        assert_eq!(full.witnesses[0].repro_case_id, "prim");
        assert_eq!(full.witnesses.last().unwrap().repro_case_id, "c9");

        full.status = BugStatus::Fixed;
        full.fixed_sha = "sha-f2".into();
        let out = attach(&mut full, mk_w("c10", "unstable_only", "k10", true));
        assert!(matches!(out, DedupRecordOutcome::NewSkeletonAttached { retained_count: 8, .. }));
        assert_eq!(full.status, BugStatus::Open);
        assert!(full.fixed_sha.is_empty());
        assert_eq!(full.repro_case_id, "c10");
        let ws = [
            mk_w("p", "unstable_only", "a", false),
            mk_w("u", "unstable_only", "b", false),
            mk_w("m", "main", "c", false),
        ];
        let pick = pick_scope_preserving_eviction_idx;
        assert_eq!(pick(&ws, "p", "unstable_only", "both"), Some(1));
        assert_eq!(pick(&ws[..2], "u", "main", "both"), Some(0));
        assert_eq!(pick(&ws[..1], "p", "unstable_only", "both"), None);
        assert_eq!(pick(&ws[..1], "", "unstable_only", "both"), Some(0));
    }
}
