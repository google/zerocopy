// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Per-shard Lean proof generation helper for cyclic cross-shard DAG tests.

use super::*;

pub(super) fn render_shard_proof(shard: &Value, cycle_idx: usize, caller_idx: usize, leaf_00_ret: u64) -> String {
    let s_idx = shard["shard_idx"].as_u64().unwrap() as usize;
    let ids = shard["identities"].as_array().unwrap();
    let offset = shard["global_def_id_range"][0].as_u64().unwrap();
    let mut imports = format!(
        "public import Anneal.MirWp\npublic import Anneal.SccSharding\n\
         public import Captured.Shard_{s_idx:03}\npublic import Proof.IdTree\npublic import Spec"
    );
    if s_idx == caller_idx {
        let _ = write!(imports, "\npublic import Proof.Shard_{cycle_idx:03}");
    }
    let mut body = format!(
        "@[expose] public section\n\nnamespace Proof.Shard_{s_idx:03}\n\
         open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.SccSharding\n\
         open Captured.Shard_{s_idx:03}\n\n"
    );
    let tree_expr = if ids.len() == 1 {
        ".leaf body_0"
    } else {
        ".branch 1 (.leaf body_0) (.leaf body_1)"
    };
    let uniq_proof = if ids.len() == 1 {
        "BinChunkTree.allIdx_leaf rfl"
    } else {
        "BinChunkTree.allIdx_branch rfl \
         (BinChunkTree.allIdx_leaf rfl) \
         (BinChunkTree.allIdx_leaf rfl)"
    };
    let _ = writeln!(
        body,
        concat!(
            "def shardTree : BinChunkTree Body := {tree}\n",
            "theorem shardBodies_eq : shard_bodies = BinChunkTree.toList shardTree := rfl\n",
            "theorem shardSize : BinChunkTree.size shardTree = {count} := rfl\n",
            "theorem shardWf : BinChunkTree.wf shardTree = true := rfl\n",
            "theorem shardUniq : BinChunkTree.allIdx\n",
            "    (checkBodyIdentityAt Proof.IdTree.idDecisionTree) shardTree {offset} = true :=\n",
            "  {uniq}",
        ),
        tree = tree_expr,
        count = ids.len(),
        offset = offset,
        uniq = uniq_proof,
    );
    if ids.iter().any(|v| {
        let s = v.as_str().unwrap();
        s.ends_with("::cycle_a") || s.ends_with("::cycle_b")
    }) {
        body.push_str(concat!(
            "private theorem safeFrom_cycle2 {body : Body} {s0 s1 : State}\n",
            "    (h0 : evalStep (bodyProg body) 0 s0 = .step s1)\n",
            "    (h1 : evalStep (bodyProg body) 0 s1 = .step s0) :\n",
            "    SafeFrom body s0 := by\n",
            "  refine safeFrom_invariant (fun st => st = s0 ∨ st = s1) (Or.inl rfl) ?_ ?_\n",
            "  · intro before after hb ht\n",
            "    cases hb with\n",
            "    | inl e =>\n",
            "      subst e; rw [h0] at ht; injection ht with ha; exact Or.inr ha.symm\n",
            "    | inr e =>\n",
            "      subst e; rw [h1] at ht; injection ht with ha; exact Or.inl ha.symm\n",
            "  · intro st hst reason hf\n",
            "    cases hst with\n",
            "    | inl e => subst e; rw [h0] at hf; cases hf\n",
            "    | inr e => subst e; rw [h1] at hf; cases hf\n",
            "private def reachesCycle2 (body : Body) : Nat → State → Prop\n",
            "  | 0, s =>\n",
            "    match evalStep (bodyProg body) 0 s with\n",
            "    | .step s1 => evalStep (bodyProg body) 0 s1 = .step s\n",
            "    | _ => False\n",
            "  | n + 1, s =>\n",
            "    match evalStep (bodyProg body) 0 s with\n",
            "    | .step s' => reachesCycle2 body n s'\n",
            "    | _ => False\n",
            "private theorem safeFrom_reachesCycle2 (body : Body) :\n",
            "    ∀ (n : Nat) (s : State), reachesCycle2 body n s → SafeFrom body s\n",
            "  | 0, s, h => by\n",
            "    rw [reachesCycle2.eq_1] at h\n",
            "    cases h0 : evalStep (bodyProg body) 0 s with\n",
            "    | fault _ => rw [h0] at h; exact False.elim h\n",
            "    | done _ => rw [h0] at h; exact False.elim h\n",
            "    | step s1 => rw [h0] at h; exact safeFrom_cycle2 h0 h\n",
            "  | n + 1, s, h => by\n",
            "    rw [reachesCycle2.eq_2] at h\n",
            "    cases hStep : evalStep (bodyProg body) 0 s with\n",
            "    | fault _ => rw [hStep] at h; exact False.elim h\n",
            "    | done _ => rw [hStep] at h; exact False.elim h\n",
            "    | step s' =>\n",
            "      rw [hStep] at h\n",
            "      exact safeFrom_next hStep (safeFrom_reachesCycle2 body n s' h)\n",
        ));
    }
    let mut loc_names = Vec::new();
    for (local_i, id_val) in ids.iter().enumerate() {
        let ident = id_val.as_str().unwrap();
        let loc = format!("loc_{local_i}");
        if ident.ends_with("::cycle_a") || ident.ends_with("::cycle_b") {
            let _ = writeln!(
                body,
                concat!(
                    "private theorem {loc} : LocalBodyVerified body_{i}\n",
                    "    (Spec.specs.safety body_{i}.identity) := by\n",
                    "  refine localBodyVerified_intro rfl (fun args hValid hReq => ?_)\n",
                    "  have hEq : args = [.bool true] := (hReq rfl).2\n",
                    "  subst hEq\n",
                    "  exact safeFrom_reachesCycle2 body_{i} 4\n",
                    "    (mkState 0 0 (initLocalsLoop body_{i} [.bool true] 0 body_{i}.locals)) rfl",
                ),
                loc = loc,
                i = local_i,
            );
        } else if ident.ends_with("::top_caller") {
            let _ = writeln!(
                body,
                concat!(
                    "private theorem {loc} : LocalBodyVerified body_{i}\n",
                    "    (Spec.specs.safety body_{i}.identity) := by\n",
                    "  have _callee_shard_dep : BinChunkTree.size Proof.Shard_{cyc:03}.shardTree = 2 :=\n",
                    "    Proof.Shard_{cyc:03}.shardSize\n",
                    "  refine localBodyVerified_intro rfl (fun args hValid hReq => ?_)\n",
                    "  have hEq : args = [.bool true] := (hReq rfl).2\n",
                    "  subst hEq\n",
                    "  have hRuns : Runs body_{i} 16 [.bool true]\n",
                    "      (.scalar ⟨.i64, false, BitVec.ofNat 128 1⟩) := rfl\n",
                    "  exact (run_initial_success hRuns).1",
                ),
                loc = loc,
                i = local_i,
                cyc = cycle_idx,
            );
        } else {
            let ret_n = if ident.ends_with("::leaf_00") { leaf_00_ret } else { 0 };
            let _ = writeln!(
                body,
                concat!(
                    "private theorem {loc} : LocalBodyVerified body_{i}\n",
                    "    (Spec.specs.safety body_{i}.identity) := by\n",
                    "  have hRuns : Runs body_{i} 2 []\n",
                    "      (.scalar ⟨.i64, false, BitVec.ofNat 128 {ret}⟩) := rfl\n",
                    "  exact localBodyVerified_of_runs0 rfl rfl hRuns",
                ),
                loc = loc,
                i = local_i,
                ret = ret_n,
            );
        }
        loc_names.push(loc);
    }
    let ver_term = if loc_names.len() == 1 {
        loc_names[0].clone()
    } else {
        format!("⟨{}, {}⟩", loc_names[0], loc_names[1])
    };
    let _ = writeln!(
        body,
        "\ntheorem shardVerified : TreeLocalVerified Spec.specs shardTree := {ver_term}\n\
         end Proof.Shard_{s_idx:03}\n\nend"
    );
    lean_module_source(&imports, &body)
}

#[test]
fn render_shard_proof_single_leaf_shard_formats_header_and_leaf_00_ret() {
    let shard = json!({
        "shard_idx": 7,
        "identities": ["crate::leaf_00"],
        "global_def_id_range": [12, 13],
    });
    let out = render_shard_proof(&shard, 3, 9, 42);
    assert!(out.contains("public import Captured.Shard_007"));
    assert!(!out.contains("public import Proof.Shard_003"));
    assert!(out.contains("namespace Proof.Shard_007"));
    assert!(out.contains("open Captured.Shard_007"));
    assert!(out.contains("def shardTree : BinChunkTree Body := .leaf body_0"));
    assert!(out.contains("theorem shardSize : BinChunkTree.size shardTree = 1 := rfl"));
    assert!(out.contains(") shardTree 12 = true :=\n  BinChunkTree.allIdx_leaf rfl"));
    assert!(out.contains("BitVec.ofNat 128 42"));
    assert!(
        out.contains("theorem shardVerified : TreeLocalVerified Spec.specs shardTree := loc_0")
    );
    assert!(out.contains("end Proof.Shard_007\n\nend"));
}

#[test]
fn render_shard_proof_cycle_and_caller_shards_emit_cycle_and_dep_proofs() {
    let cycle = json!({
        "shard_idx": 1,
        "identities": ["crate::cycle_a", "crate::cycle_b"],
        "global_def_id_range": [2, 4],
    });
    let cyc_out = render_shard_proof(&cycle, 1, 9, 0);
    assert!(cyc_out.contains(".branch 1 (.leaf body_0) (.leaf body_1)"));
    assert!(cyc_out.contains("theorem shardSize : BinChunkTree.size shardTree = 2 := rfl"));
    assert!(cyc_out.contains(") shardTree 2 = true :=\n  BinChunkTree.allIdx_branch rfl"));
    assert!(cyc_out.contains("private theorem safeFrom_cycle2"));
    assert!(cyc_out.contains("private theorem safeFrom_reachesCycle2"));
    assert!(cyc_out.contains("private theorem loc_0 : LocalBodyVerified body_0"));
    assert!(cyc_out.contains("private theorem loc_1 : LocalBodyVerified body_1"));
    assert!(cyc_out.contains("TreeLocalVerified Spec.specs shardTree := ⟨loc_0, loc_1⟩"));

    let caller = json!({
        "shard_idx": 9,
        "identities": ["crate::top_caller"],
        "global_def_id_range": [0, 1],
    });
    let caller_out = render_shard_proof(&caller, 1, 9, 0);
    assert!(caller_out.contains("public import Proof.Shard_001"));
    assert!(caller_out.contains("BinChunkTree.size Proof.Shard_001.shardTree = 2"));
    assert!(caller_out.contains("exact (run_initial_success hRuns).1"));
}

#[test]
fn render_shard_proof_non_leaf_00_body_uses_zero_ret_alongside_leaf_00() {
    let shard = json!({
        "shard_idx": 12,
        "identities": ["crate::other_fn", "crate::leaf_00"],
        "global_def_id_range": [4, 6],
    });
    let out = render_shard_proof(&shard, 0, 1, 99);
    assert!(out.contains("namespace Proof.Shard_012"));
    assert!(out.contains("LocalBodyVerified body_0"));
    assert!(out.contains("Runs body_0 2 []\n      (.scalar ⟨.i64, false, BitVec.ofNat 128 0⟩)"));
    assert!(out.contains("LocalBodyVerified body_1"));
    assert!(out.contains("Runs body_1 2 []\n      (.scalar ⟨.i64, false, BitVec.ofNat 128 99⟩)"));
    assert!(out.contains("TreeLocalVerified Spec.specs shardTree := ⟨loc_0, loc_1⟩"));
}
