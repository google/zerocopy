// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Split-bucket routing, branch-scope merging, and bucket reopening helpers.

use std::collections::{BTreeMap, BTreeSet};

use super::*;

pub(super) enum SplitRouteTarget {
    UseRoot,
    ExistingChild(String),
    NewSplitChild { parent_id: String, use_full_skel_id: bool },
}

pub(super) fn find_split_target(
    buckets: &BTreeMap<String, BugBucket>,
    root_id: &str,
    skel_hash: &str,
) -> SplitRouteTarget {
    let Some(root) = buckets.get(root_id) else {
        return SplitRouteTarget::UseRoot;
    };
    if root.split_children.is_empty() {
        return SplitRouteTarget::UseRoot;
    }

    // Traverse reachable split descendants, preferring exact witness match.
    let mut stack = root.split_children.clone();
    let mut visited = BTreeSet::new();
    let mut descendants = Vec::new();
    while let Some(cid) = stack.pop() {
        if !visited.insert(cid.clone()) {
            continue;
        }
        if let Some(child) = buckets.get(&cid) {
            if child.witnesses.iter().any(|w| w.minimized_skeleton_hash == skel_hash) {
                return SplitRouteTarget::ExistingChild(cid);
            }
            for gc in &child.split_children {
                stack.push(gc.clone());
            }
            descendants.push(cid);
        }
    }

    if root.witnesses.iter().any(|w| w.minimized_skeleton_hash == skel_hash) {
        return SplitRouteTarget::UseRoot;
    }

    let skel6 = skeleton_prefix6(skel_hash);
    let expected_child = format!("{root_id}-{skel6}");
    if descendants.contains(&expected_child) || buckets.contains_key(&expected_child) {
        // `expected_child` already holds an unrelated skeleton sharing this
        // 6-hex prefix (whether Open or Fixed), so isolate the new skeleton in
        // a full-12-hex split child under `root_id`.
        return SplitRouteTarget::NewSplitChild {
            parent_id: root_id.to_string(),
            use_full_skel_id: true,
        };
    }

    if root.status == BugStatus::Fixed {
        return SplitRouteTarget::NewSplitChild {
            parent_id: root_id.to_string(),
            use_full_skel_id: false,
        };
    }

    SplitRouteTarget::UseRoot
}

pub(super) fn merge_branch_scope(existing: &str, incoming: &str) -> String {
    if existing.is_empty() {
        incoming.to_string()
    } else if incoming.is_empty() || existing == incoming {
        existing.to_string()
    } else {
        "both".to_string()
    }
}

fn recompute_retained_scope(witnesses: &[RetainedWitness]) -> (String, bool) {
    let mut scope = String::new();
    for w in witnesses {
        scope = merge_branch_scope(&scope, &w.fingerprint.branch_scope);
    }
    let exposed = scope != "unstable_only";
    (scope, exposed)
}

pub(super) fn sync_bucket_scope(bucket: &mut BugBucket) {
    let (recomputed_scope, recomputed_exposed) = recompute_retained_scope(&bucket.witnesses);
    bucket.branch_scope = recomputed_scope.clone();
    bucket.exposed_on_main = recomputed_exposed;
    bucket.primary_fingerprint.branch_scope = recomputed_scope;
}

pub(super) fn reopen_bucket_with_primary(
    bucket: &mut BugBucket,
    fp: &CanonicalBugFingerprint,
    retained: &RetainedWitness,
) {
    // Re-observing an active failure against a previously Fixed bucket reopens
    // it while keeping `introduced_sha` and `tracking_url` intact, and
    // retargets primary metadata to the re-observed failing witness. Callers
    // must invoke `sync_bucket_scope(bucket)` after updating `witnesses`.
    bucket.status = BugStatus::Open;
    bucket.fixed_sha.clear();
    bucket.repro_case_id = retained.repro_case_id.clone();
    bucket.primary_fingerprint = fp.clone();
    bucket.summary = format_bug_summary(
        &bucket.primary_fingerprint,
        retained.evals,
        retained.converged_1_minimal,
    );
    bucket.severity = derive_severity(&retained.signature).to_string();
    bucket.witness_polarity = derive_witness_polarity(&retained.signature).to_string();
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{outcome::UbFaultClass, shrink::ShrinkFailureSignature};

    fn mk_fp(scope: &str, skel: &str) -> CanonicalBugFingerprint {
        let sigs = vec!["assign".into()];
        CanonicalBugFingerprint::new(scope, "mir_v1_strict", "vc", sigs, "ub", "ret", skel)
    }

    fn mk_witness(case_id: &str, scope: &str, skel: &str, evals: usize) -> RetainedWitness {
        let signature = ShrinkFailureSignature {
            verdict_kind: "semantic_mismatch",
            ref_outcome_kind: "fault_ub",
            lean_outcome_kind: "returned",
            mismatch_category: "spurious_lean_ub",
            ref_ub_class: Some(UbFaultClass::PointerOrMemoryAccess),
            lean_ub_class: None,
            lean_fault_site_kind: "returned".into(),
            metamorphic_relations: Vec::new(),
            metamorphic_leg_kinds: String::new(),
            spine_relation: None,
        };
        RetainedWitness {
            minimized_skeleton_hash: skel.into(),
            repro_case_id: case_id.into(),
            signature,
            fingerprint: mk_fp(scope, skel),
            program: None,
            shrinkable_case: None,
            repro_schedule: None,
            repro_rust_source: String::new(),
            mir_lean_source: String::new(),
            first_seen_sha: "sha-first".into(),
            evals,
            converged_1_minimal: true,
        }
    }

    fn mk_bucket(id: &str, status: BugStatus, scope: &str, skel: &str) -> BugBucket {
        let w = mk_witness("case-init", scope, skel, 3);
        let fp = w.fingerprint.clone();
        let sig = w.signature.clone();
        let exposed = scope != "unstable_only";
        let mut b = make_open_bug_bucket(id.into(), "repo", fp, &sig, w, exposed, "intro-sha");
        b.status = status;
        if status == BugStatus::Fixed {
            b.fixed_sha = "fixed-sha".into();
        }
        b
    }

    #[test]
    fn find_split_target_routes_roots_cycles_prefix_collisions_and_statuses() {
        let is_root = |t| matches!(t, SplitRouteTarget::UseRoot);
        let mut buckets = BTreeMap::new();
        assert!(is_root(find_split_target(&buckets, "B0", "aaaaaa111111")));

        let mut root = mk_bucket("B1", BugStatus::Fixed, "main", "000000aaaaaa");
        buckets.insert("B1".into(), root.clone());
        assert!(is_root(find_split_target(&buckets, "B1", "111111bbbbbb")));

        let mut c1 = mk_bucket("B1-111111", BugStatus::Open, "main", "111111cccccc");
        c1.split_children = vec!["B1-111111".into(), "B1-222222".into(), "B1-missing".into()];
        let mut c2 = mk_bucket("B1-222222", BugStatus::Fixed, "main", "222222dddddd");
        c2.split_children = vec!["B1-111111".into()];
        root.split_children = vec!["B1-111111".into()];
        buckets.insert("B1".into(), root);
        buckets.insert("B1-111111".into(), c1);
        buckets.insert("B1-222222".into(), c2);

        assert!(matches!(
            find_split_target(&buckets, "B1", "222222dddddd"),
            SplitRouteTarget::ExistingChild(ref cid) if cid == "B1-222222"
        ));
        assert!(is_root(find_split_target(&buckets, "B1", "000000aaaaaa")));
        assert!(matches!(
            find_split_target(&buckets, "B1", "111111ffffff"),
            SplitRouteTarget::NewSplitChild { ref parent_id, use_full_skel_id: true } if parent_id == "B1"
        ));

        let c3 = mk_bucket("B1-333333", BugStatus::Open, "main", "333333000000");
        buckets.insert("B1-333333".into(), c3);
        assert!(matches!(
            find_split_target(&buckets, "B1", "333333eeeeee"),
            SplitRouteTarget::NewSplitChild { ref parent_id, use_full_skel_id: true } if parent_id == "B1"
        ));
        assert!(matches!(
            find_split_target(&buckets, "B1", "999999eeeeee"),
            SplitRouteTarget::NewSplitChild { ref parent_id, use_full_skel_id: false } if parent_id == "B1"
        ));

        buckets.get_mut("B1").unwrap().status = BugStatus::Open;
        assert!(is_root(find_split_target(&buckets, "B1", "999999eeeeee")));
    }

    #[test]
    fn merge_and_sync_branch_scope_track_main_unstable_and_both() {
        assert_eq!(merge_branch_scope("", "main"), "main");
        assert_eq!(merge_branch_scope("unstable_only", ""), "unstable_only");
        assert_eq!(merge_branch_scope("main", "main"), "main");
        assert_eq!(merge_branch_scope("main", "unstable_only"), "both");
        assert_eq!(merge_branch_scope("unstable_only", "main"), "both");

        assert_eq!(recompute_retained_scope(&[]), (String::new(), true));
        let w_u = mk_witness("c1", "unstable_only", "aaaa", 1);
        let w_m = mk_witness("c2", "main", "bbbb", 2);
        let one = std::slice::from_ref(&w_u);
        assert_eq!(recompute_retained_scope(one), ("unstable_only".into(), false));

        let mut bucket = mk_bucket("B2", BugStatus::Open, "main", "aaaa");
        bucket.witnesses = vec![w_u];
        bucket.branch_scope = "stale".into();
        bucket.exposed_on_main = true;
        bucket.primary_fingerprint.branch_scope = "stale".into();
        sync_bucket_scope(&mut bucket);
        assert_eq!(bucket.branch_scope, "unstable_only");
        assert!(!bucket.exposed_on_main);
        assert_eq!(bucket.primary_fingerprint.branch_scope, "unstable_only");

        bucket.witnesses.push(w_m);
        sync_bucket_scope(&mut bucket);
        assert_eq!(bucket.branch_scope, "both");
        assert!(bucket.exposed_on_main);
        assert_eq!(bucket.primary_fingerprint.branch_scope, "both");
    }

    #[test]
    fn reopen_bucket_with_primary_resets_status_and_preserves_provenance() {
        let mut bucket = mk_bucket("B3", BugStatus::Fixed, "unstable_only", "111111111111");
        bucket.tracking_url = "https://example.invalid/issues/99".into();

        let new_fp = mk_fp("main", "222222222222");
        let mut new_w = mk_witness("case-reopen", "main", "222222222222", 19);
        new_w.signature.verdict_kind = "unsound_accept";
        new_w.signature.mismatch_category = "missed_ub";
        new_w.converged_1_minimal = false;

        reopen_bucket_with_primary(&mut bucket, &new_fp, &new_w);
        assert_eq!(bucket.status, BugStatus::Open);
        assert!(bucket.fixed_sha.is_empty());
        assert_eq!(bucket.introduced_sha, "intro-sha");
        assert_eq!(bucket.tracking_url, "https://example.invalid/issues/99");
        assert_eq!(bucket.repro_case_id, "case-reopen");
        assert_eq!(bucket.primary_fingerprint, new_fp);
        assert_eq!(bucket.summary, format_bug_summary(&new_fp, 19, false));
        assert_eq!(bucket.severity, "P0");
        assert_eq!(bucket.witness_polarity, "unsound_missed_ub");
    }
}
