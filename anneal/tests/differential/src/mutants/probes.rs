// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Lean AST mutant probe source construction and execution helpers.

use std::{collections::BTreeMap, fs, path::Path};

use anneal_testkit::{Invocation, Termination};

use super::MUTANT_PROBE_TIMEOUT_SECS;
use crate::{
    corpus::LitmusCase,
    lean_runner::{
        CapturedModule, LEAN_COMPILE_FLAGS, LeanSession, effective_timeout_secs, lean_val_expr,
        parse_lean_payload, run_supervised_cmd_in_tmp,
    },
    verdict::ObservedOutcome,
};

fn format_manifest_args(
    case_by_id: &BTreeMap<&str, &LitmusCase>,
    cap: &CapturedModule,
    case_id: &str,
) -> Result<(usize, usize, String), String> {
    let case = case_by_id
        .get(case_id)
        .copied()
        .ok_or_else(|| format!("missing manifest case {case_id:?} for mutant probe"))?;
    let def_id = cap
        .body_ids_by_fn
        .get(&case.function)
        .copied()
        .ok_or_else(|| format!("missing defId for function {:?} ({case_id})", case.function))?;
    let args_lean = case
        .args
        .iter()
        .enumerate()
        .map(|(arg_idx, val)| lean_val_expr(val, def_id, arg_idx))
        .collect::<Result<Vec<_>, _>>()?
        .join(", ");
    Ok((def_id, case.fuel, args_lean))
}

const SHARED_AST_MUTATORS_LEAN: &str = r#"
import Captured
import Anneal.MirTotal.ExecTotal
open Trusted.MirAst Trusted.MirSemantics Anneal.MirTotal

def widthName : IntWidth → String
  | .i8 => "i8" | .i16 => "i16" | .i32 => "i32"
  | .i64 => "i64" | .i128 => "i128" | .isize => "isize"

def renderPrim : Val → String
  | .scalar sv => "INT:" ++ widthName sv.width ++ ":" ++ (if sv.signed then "s" else "u") ++ ":" ++ toString sv.bits.toNat
  | .bool b => if b then "BOOL:true" else "BOOL:false"
  | _ => "OTHER"

def argEnumVal (prog : Program) (defId argIdx variantIdx : Nat) : Val :=
  match (prog.bodies[defId]?).bind (fun b => b.locals[argIdx + 1]?) with
  | some (.enum ety) => .enumVal ety variantIdx
  | _ => .unit

def evalMutatedProg (prog : Program) (fuel : Nat) (args : List Val) : String :=
  match initStateBy (mirTyBeqAt 8) prog { args := args } with
  | .error .undefined => "INIT_UNDEFINED"
  | .error .unsupported => "INIT_UNSUPPORTED"
  | .ok s0 =>
    match evalMirFuelBy (mirTyBeqAt 8) prog fuel s0 with
    | .step _ => "OUT_OF_FUEL"
    | .fault .undefined => "FAULT:undefined"
    | .fault .unsupported => "FAULT:unsupported"
    | .done (.unwound _) => "UNWOUND"
    | .done (.aborted _) => "ABORTED"
    | .done (.returned out) => "RETURNED:" ++ renderPrim out.ret

def mapBody (defId : Nat) (f : Body → Body) (p : Program) : Program :=
  let bodies' := p.bodies.mapIdx (fun i b => if i == defId then f b else b)
  { p with bodies := bodies', entryDefId := defId }

def mapStmts (f : StatementKind → StatementKind) (b : Body) : Body :=
  { b with basicBlocks := b.basicBlocks.map (fun bb => { bb with statements := bb.statements.map f }) }

def mapTerminators (f : TerminatorKind → TerminatorKind) (b : Body) : Body :=
  { b with basicBlocks := b.basicBlocks.map (fun bb => { bb with terminator := f bb.terminator }) }
"#;

pub(super) fn build_mutant_probe_sources(
    arith_cap: &CapturedModule,
    cf_cap: &CapturedModule,
    ub_cap: &CapturedModule,
    case_by_id: &BTreeMap<&str, &LitmusCase>,
) -> Result<(String, String, String), String> {
    let (ub_add, ub_add_fuel, ub_add_args) =
        format_manifest_args(case_by_id, ub_cap, "ub_unchecked_add_u32_ovf")?;
    let (ub_sub, ub_sub_fuel, ub_sub_args) =
        format_manifest_args(case_by_id, ub_cap, "ub_unchecked_sub_i32_ovf")?;
    let (ub_mul, ub_mul_fuel, ub_mul_args) =
        format_manifest_args(case_by_id, ub_cap, "ub_unchecked_mul_i8_ovf")?;
    let (arith_shl, arith_shl_fuel, arith_shl_args) =
        format_manifest_args(case_by_id, arith_cap, "arith_u32_shl_over_width")?;
    let (cf_cast, cf_cast_fuel, cf_cast_args) =
        format_manifest_args(case_by_id, cf_cap, "cast_char_bool_int_branch_false")?;

    let ub_probe = format!(
        "{SHARED_AST_MUTATORS_LEAN}\n\
         def sysrootKindEq : SysrootNumKind → SysrootNumKind → Bool\n\
         \x20\x20| .uncheckedAdd, .uncheckedAdd => true\n\
         \x20\x20| .uncheckedSub, .uncheckedSub => true\n\
         \x20\x20| .uncheckedMul, .uncheckedMul => true\n\
         \x20\x20| .wrappingAdd, .wrappingAdd => true\n\
         \x20\x20| .wrappingSub, .wrappingSub => true\n\
         \x20\x20| .wrappingMul, .wrappingMul => true\n\
         \x20\x20| _, _ => false\n\n\
         def rewriteSysrootKind (fromKind toKind : SysrootNumKind) : TerminatorKind → TerminatorKind\n\
         \x20\x20| .sysrootCall op args dst target unwind =>\n\
         \x20\x20\x20\x20if sysrootKindEq op.kind fromKind then\n\
         \x20\x20\x20\x20\x20\x20.sysrootCall {{ op with kind := toKind }} args dst target unwind\n\
         \x20\x20\x20\x20else\n\
         \x20\x20\x20\x20\x20\x20.sysrootCall op args dst target unwind\n\
         \x20\x20| t => t\n\n\
         def moveDeinitProg : Program :=\n\
         \x20\x20{{ bodies := [Body.mk 1 [.int .i32 false, .int .i32 false] [BasicBlock.mk [.assign ⟨0, []⟩ (.use (.move ⟨1, []⟩)), .assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))] .return_ false] false \"mutant::move_deinit\"],\n\
         \x20\x20\x20\x20entryDefId := 0,\n\
         \x20\x20\x20\x20pointerWidthBits := 64,\n\
         \x20\x20\x20\x20mirProfileVersion := 1,\n\
         \x20\x20\x20\x20scope := .unit,\n\
         \x20\x20\x20\x20overflowChecks := false,\n\
         \x20\x20\x20\x20panicStrategy := .unwind,\n\
         \x20\x20\x20\x20hasLocalPanicHandler := true }}\n\n\
         def rewriteMoveToCopy : StatementKind → StatementKind\n\
         \x20\x20| .assign dst (.use (.move p)) => .assign dst (.use (.copy p))\n\
         \x20\x20| s => s\n\n\
         #eval \"MUTANT:mutant_unchecked_add_wraps:\" ++ (evalMutatedProg (mapBody {ub_add} (mapTerminators (rewriteSysrootKind .uncheckedAdd .wrappingAdd)) Captured.program) {ub_add_fuel} [{ub_add_args}])\n\
         #eval \"MUTANT:mutant_unchecked_sub_wraps:\" ++ (evalMutatedProg (mapBody {ub_sub} (mapTerminators (rewriteSysrootKind .uncheckedSub .wrappingSub)) Captured.program) {ub_sub_fuel} [{ub_sub_args}])\n\
         #eval \"MUTANT:mutant_unchecked_mul_wraps:\" ++ (evalMutatedProg (mapBody {ub_mul} (mapTerminators (rewriteSysrootKind .uncheckedMul .wrappingMul)) Captured.program) {ub_mul_fuel} [{ub_mul_args}])\n\
         #eval \"MUTANT:ref_move_deinit:\" ++ (evalMutatedProg moveDeinitProg 50 [.scalar ⟨.i32, false, BitVec.ofNat 128 42⟩])\n\
         #eval \"MUTANT:probe_move_deinit_ignored:\" ++ (evalMutatedProg (mapBody 0 (mapStmts rewriteMoveToCopy) moveDeinitProg) 50 [.scalar ⟨.i32, false, BitVec.ofNat 128 42⟩])\n"
    );

    let arith_probe = format!(
        "{SHARED_AST_MUTATORS_LEAN}\n\
         def rewriteShlToShr : StatementKind → StatementKind\n\
         \x20\x20| .assign dst (.binaryOp .shl l r) => .assign dst (.binaryOp .shr l r)\n\
         \x20\x20| s => s\n\n\
         #eval \"MUTANT:mutant_shl_swapped_to_shr:\" ++ (evalMutatedProg (mapBody {arith_shl} (mapStmts rewriteShlToShr) Captured.program) {arith_shl_fuel} [{arith_shl_args}])\n"
    );

    let cf_probe = format!(
        "{SHARED_AST_MUTATORS_LEAN}\n\
         def dropSignedExtCast : StatementKind → StatementKind\n\
         \x20\x20| .assign dst (.cast .intToInt op (.int .i32 true)) => .assign dst (.cast .intToInt op (.int .i16 false))\n\
         \x20\x20| s => s\n\n\
         def dropSignedExtLocal (b : Body) : Body :=\n\
         \x20\x20let b' := {{ b with locals := b.locals.mapIdx (fun idx ty => if idx == 0 || idx > b.argumentCount then match ty with | .int .i32 true => .int .i16 false | _ => ty else ty) }}\n\
         \x20\x20mapStmts dropSignedExtCast b'\n\n\
         #eval \"MUTANT:mutant_int_to_int_drops_sign_extend:\" ++ (evalMutatedProg (mapBody {cf_cast} dropSignedExtLocal Captured.program) {cf_cast_fuel} [{cf_cast_args}])\n"
    );

    Ok((ub_probe, arith_probe, cf_probe))
}

pub(super) fn run_mutant_probes(
    lean: &LeanSession,
    dir: &Path,
    probes: &(String, String, String),
    arith_cap: &CapturedModule,
    cf_cap: &CapturedModule,
    ub_cap: &CapturedModule,
) -> Result<BTreeMap<String, ObservedOutcome>, String> {
    let mut results = BTreeMap::new();
    let specs = [
        (dir.join("mut_ub.lean"), &ub_cap.olean_dir, &probes.0),
        (dir.join("mut_arith.lean"), &arith_cap.olean_dir, &probes.1),
        (dir.join("mut_cf.lean"), &cf_cap.olean_dir, &probes.2),
    ];

    let probe_timeout = effective_timeout_secs(MUTANT_PROBE_TIMEOUT_SECS)?;
    for (path, olean_dir, src) in specs {
        fs::write(&path, src).map_err(|e| format!("write {}: {e}", path.display()))?;
        let lean_path = lean.lean_path_with(Some(olean_dir))?;
        let inv = lean.apply_lean_env(
            Invocation::new(&lean.lean_bin, LEAN_COMPILE_FLAGS)
                .arg(&path)
                .env("LEAN_PATH", &lean_path),
        );
        let out = run_supervised_cmd_in_tmp(
            &inv,
            dir,
            probe_timeout,
            lean.validated_tmpdir.as_deref(),
            &format!("mutant probe {}", path.display()),
        )?;
        match out.termination {
            Termination::Exited(s) if s.success() => {}
            other => {
                return Err(format!(
                    "mutant probe {} failed ({}):\nstdout:\n{}\nstderr:\n{}",
                    path.display(),
                    other.describe(),
                    String::from_utf8_lossy(&out.stdout),
                    String::from_utf8_lossy(&out.stderr)
                ));
            }
        }
        let stdout = String::from_utf8_lossy(&out.stdout);
        for line in stdout.lines() {
            let trimmed = line.trim();
            let unquoted =
                trimmed.strip_prefix('"').and_then(|s| s.strip_suffix('"')).unwrap_or(trimmed);
            if let Some(rest) = unquoted.strip_prefix("MUTANT:")
                && let Some((id, payload)) = rest.split_once(':')
            {
                results.insert(id.to_owned(), parse_lean_payload(payload)?);
            }
        }
    }
    Ok(results)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verdict::{Expectation::Pass, MirValue as M};
    fn m(fns: &[(&str, usize)]) -> CapturedModule {
        CapturedModule {
            capture_dir: Default::default(),
            capture_json: Default::default(),
            captured_lean: Default::default(),
            olean_dir: Default::default(),
            body_ids_by_fn: fns.iter().map(|&(k, v)| (k.into(), v)).collect(),
            kernel_whnf_eligible_by_fn: Default::default(),
            kernel_whnf_ub_sysroot_by_fn: Default::default(),
            move_reinit_fns: Default::default(),
        }
    }
    #[test]
    fn mutant_probes_format_and_build_sources() {
        let cases: Vec<_> = [
            ("ub_unchecked_add_u32_ovf", "a", 11, vec![M::Bool { value: true }, M::Unit]),
            ("ub_unchecked_sub_i32_ovf", "s", 12, vec![M::Unit]),
            ("ub_unchecked_mul_i8_ovf", "m", 13, vec![M::Bool { value: true }]),
            ("arith_u32_shl_over_width", "l", 14, vec![M::Bool { value: true }]),
            ("cast_char_bool_int_branch_false", "c", 15, vec![M::Unit]),
        ]
        .into_iter()
        .map(|(id, f, fuel, args)| LitmusCase {
            id: id.into(),
            source_rel: Default::default(),
            source_abs: Default::default(),
            function: f.into(),
            category: String::new(),
            expected: Pass,
            miri_ub_contains: None,
            expected_miri: None,
            args,
            expected_return: None,
            fuel,
        })
        .collect();
        let by_id: BTreeMap<_, _> = cases.iter().map(|c| (c.id.as_str(), c)).collect();
        let (ub, ar, cf) = (m(&[("a", 3), ("s", 4), ("m", 5)]), m(&[("l", 6)]), m(&[("c", 7)]));
        let fma = |x, id| format_manifest_args(&by_id, x, id);
        assert!(fma(&ub, "nope").unwrap_err().contains("missing manifest case"));
        assert!(fma(&ar, &cases[0].id).unwrap_err().contains("missing defId for function"));
        assert_eq!(fma(&ub, &cases[0].id).unwrap(), (3, 11, ".bool true, .unit".into()));
        let (u, a, c) = build_mutant_probe_sources(&ar, &cf, &ub, &by_id).unwrap();
        let has = |s: &str, p: &str| p.split('|').for_each(|x| assert!(s.contains(x)));
        has(&u, "MUTANT:mutant_unchecked_add_wraps:|(mapBody 3 |) 11 [.bool true, .unit])");
        has(&u, "MUTANT:mutant_unchecked_sub_wraps:|(mapBody 4 |) 12 [.unit])");
        has(&u, "MUTANT:mutant_unchecked_mul_wraps:|(mapBody 5 |) 13 [.bool true])");
        has(&u, "MUTANT:ref_move_deinit:|MUTANT:probe_move_deinit_ignored:");
        has(&a, "MUTANT:mutant_shl_swapped_to_shr:|(mapBody 6 |) 14 [.bool true])");
        has(&c, "MUTANT:mutant_int_to_int_drops_sign_extend:|(mapBody 7 |) 15 [.unit])");
    }
}
