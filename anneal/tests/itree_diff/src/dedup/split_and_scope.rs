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
