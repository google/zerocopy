// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `anneal-lower-cpp`: lowers a `RawCppBundle` (schema v1, emitted by
//! `anneal-clang-dump`) to a `CapturedCpp.lean` file defining a
//! `Trusted.CppAst.CppProgram`.
//!
//! The pipeline parses the bundle, applies the language-policy gate, runs
//! the per-function SSENF gate and CFG lowering, and renders deterministic
//! Lean. Every stage fails closed
//! with a [`LowerError`]; there is no best-effort output.

pub mod error;
pub mod ir;
pub mod lower;
pub mod raw;
pub mod ssenf;

pub use error::LowerError;
pub use lower::Options;

/// Options for rendering the Lean file.
#[derive(Debug, Clone)]
pub struct EmitOptions {
    pub lower: Options,
    /// Lean namespace for the generated definitions.
    pub namespace: String,
}

impl Default for EmitOptions {
    fn default() -> Self {
        EmitOptions { lower: Options::default(), namespace: "CapturedCpp".to_owned() }
    }
}

/// Parses and lowers a bundle, returning the `Trusted.CppAst` program.
pub fn lower_bundle_json(text: &str, opts: &Options) -> Result<ir::Program, LowerError> {
    let bundle = raw::parse_bundle(text)?;
    lower::lower_bundle(&bundle, opts)
}

/// Parses, lowers, and renders a bundle as the contents of
/// `CapturedCpp.lean`.
pub fn lower_bundle_json_to_lean(text: &str, opts: &EmitOptions) -> Result<String, LowerError> {
    let bundle = raw::parse_bundle(text)?;
    let program = lower::lower_bundle(&bundle, &opts.lower)?;
    if !is_lean_namespace(&opts.namespace) {
        return Err(LowerError::Malformed {
            detail: format!("`{}` is not a valid Lean namespace", opts.namespace),
        });
    }
    Ok(program.lean(&ir::EmitMeta {
        namespace: &opts.namespace,
        tu_main_file: &bundle.tu_main_file,
        target_triple: &bundle.target_triple,
        lang_standard: &bundle.lang_policy.lang_standard,
    }))
}

fn is_lean_namespace(s: &str) -> bool {
    !s.is_empty()
        && s.split('.').all(|part| {
            let mut cs = part.chars();
            matches!(cs.next(), Some(c) if c.is_ascii_alphabetic() || c == '_')
                && cs.all(|c| c.is_ascii_alphanumeric() || c == '_')
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ir::{Expr, Stmt, Terminator, UnOp},
        raw::{RawExprKind, RawStmt, UnaryOp},
    };

    const I32: &str = r#"{"kind":"int","bits":32,"signed":true}"#;
    const READ_X: &str = r#"{"kind":"cast","ty":{"kind":"int","bits":32,"signed":true},"value_category":"prvalue","cast_kind":"lvalue_to_rvalue","sub":{"kind":"var_ref","ty":{"kind":"int","bits":32,"signed":true},"value_category":"lvalue","var_id":1,"is_param":true,"param_idx":0}}"#;

    fn i32_bundle(body_stmt: &str) -> String {
        format!(
            r#"{{"schema_version":1,"tu_main_file":"t.c","target_triple":"x86_64-unknown-linux-gnu","lang_policy":{{"is_cplusplus":false,"lang_standard":"c11","pointer_width_bits":64,"char_is_signed":true,"strict_aliasing":true,"signed_overflow":"wrapv","exceptions_enabled":false,"fast_math":false}},"records":[],"functions":[{{"symbol":"f","unmangled_name":"f","is_definition":true,"return_ty":{I32},"params":[{{"name":"x","ty":{I32}}}],"abi_witness":{{"cc":"c","return_passing":{{"kind":"direct_int","bits":32}},"param_passing":[{{"kind":"direct_int","bits":32}}]}},"body_stmt":{body_stmt}}}]}}"#
        )
    }

    #[test]
    fn unary_minus_parses_and_lowers_negation_distinct_from_unary_plus() {
        let mk = |op: &str| {
            i32_bundle(&format!(
                r#"{{"kind":"return","expr":{{"kind":"unary_op","op":"{op}","ty":{I32},"value_category":"prvalue","sub":{READ_X}}}}}"#
            ))
        };
        let (minus_json, plus_json) = (mk("minus"), mk("plus"));
        let raw_minus = raw::parse_bundle(&minus_json).unwrap();
        let Some(RawStmt::Return(Some(e))) = &raw_minus.functions[0].body else { panic!("ret") };
        assert!(matches!(e.kind, RawExprKind::Unary { op: UnaryOp::Minus, .. }));
        let ir_minus = lower_bundle_json(&minus_json, &Options::default()).unwrap();
        assert!(ir_minus.bodies[0].blocks.iter().any(|b| {
            b.stmts.iter().any(|s| matches!(s, Stmt::Assign(_, _, Expr::Unary(UnOp::Neg, ..))))
        }));
        let lean_minus = lower_bundle_json_to_lean(&minus_json, &EmitOptions::default()).unwrap();
        let lean_plus = lower_bundle_json_to_lean(&plus_json, &EmitOptions::default()).unwrap();
        assert!(lean_minus != lean_plus && lean_minus.contains(".neg"), "{lean_minus}");
    }

    #[test]
    fn switch_with_default_routes_unmatched_dispatch_to_default_block() {
        let json = i32_bundle(
            r#"{"kind":"switch","cond":{"kind":"cast","ty":{"kind":"int","bits":32,"signed":true},"value_category":"prvalue","cast_kind":"lvalue_to_rvalue","sub":{"kind":"var_ref","ty":{"kind":"int","bits":32,"signed":true},"value_category":"lvalue","var_id":1,"is_param":true,"param_idx":0}},"body":{"kind":"compound","stmts":[{"kind":"case","value_str":"1","sub":{"kind":"return","expr":{"kind":"int_lit","ty":{"kind":"int","bits":32,"signed":true},"value_category":"prvalue","value_str":"10","bits":32,"signed":true}}},{"kind":"default","sub":{"kind":"return","expr":{"kind":"int_lit","ty":{"kind":"int","bits":32,"signed":true},"value_category":"prvalue","value_str":"42","bits":32,"signed":true}}}]}}"#,
        );
        let prog = lower_bundle_json(&json, &Options::default()).unwrap();
        let blocks = &prog.bodies[0].blocks;
        let unmatched = blocks
            .iter()
            .find_map(|b| if let Terminator::Branch(_, _, f) = b.term { Some(f) } else { None })
            .expect("switch dispatch branch");
        let Terminator::Goto(target) = blocks[unmatched].term else {
            panic!("expected goto from unmatched switch dispatch");
        };
        assert!(
            blocks[target]
                .stmts
                .iter()
                .any(|s| matches!(s, Stmt::Assign(_, _, Expr::ConstInt(_, _, _, 42)))),
            "unmatched branch jumped to non-default block {target}: {:?}",
            blocks[target]
        );
    }
}
