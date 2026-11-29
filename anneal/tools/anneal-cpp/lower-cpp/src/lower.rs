// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Lowering from the structured Clang AST in a `RawCppBundle` to the
//! basic-block CFG of `Trusted.CppAst`.
//!
//! Invariants of the output:
//!
//! * Local `0` is the return slot, locals `1..=K` are the `K` parameters, and
//!   user locals and compiler temporaries follow.
//! * All control flow (`if`, loops, `switch`, `goto`, `&&`, `||`, `?:`, calls)
//!   is explicit in block terminators; `CppExpr` is side-effect free.
//! * Every full-expression has passed the SSENF gate (`crate::ssenf`), so the
//!   single evaluation order chosen here is observationally equivalent to
//!   every order C11 permits. Expressions returned by `rvalue` read places
//!   lazily (when the consuming statement executes); the gate guarantees no
//!   intervening write to those places, and values that a later sequenced
//!   effect could change (`x++`, `++x` and assignments used as values, call
//!   results, `&&`/`||`/`?:` results) are materialized into fresh temporaries.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::{
    error::{malformed, LowerError, Result},
    ir::{Expr, LocalDecl, RecordDef, Signature, Stmt, Terminator, Ty},
    raw::RawFunction,
};

mod assign;
mod bundle;
mod call;
mod cast_and_branch;
mod cxx_analysis;
mod fn_ctx;
mod function;
mod helpers;
mod init;
mod init_extras;
mod place;
mod policy;
mod rvalue;
mod stmt;
mod stmt_finish;

pub use self::{
    bundle::lower_bundle,
    policy::{check_abi, check_policy, lower_ty},
};

#[derive(Debug, Clone, Default)]
pub struct Options {
    /// Symbol of the entry function. Defaults to the bundle's first function
    /// (the extractor lists `--entry` roots first).
    pub entry: Option<String>,
}

// -------------------------------------------------------------------------
// Function lowering
// -------------------------------------------------------------------------

struct FnSig {
    params: Vec<Ty>,
    ret: Ty,
    is_variadic: bool,
    abi_cxx: bool,
    param_non_null: Vec<bool>,
}

struct Shared<'a> {
    /// The translation unit is C++ (Rung 1): scopes run destructors and
    /// C++-only constructs are admitted.
    cxx: bool,
    /// Non-trivial destructor of each C++ record, by record id.
    record_dtors: &'a HashMap<String, Option<String>>,
    /// Records that contain a `mutable` field in themselves or a subobject.
    mutable_records: &'a HashSet<String>,
    /// Records that cannot be copied bitwise (non-trivially copyable,
    /// non-trivial destructor, or address-dependent constructor).
    not_copyable: &'a HashSet<String>,
    records: &'a HashMap<String, Result<(RecordDef, BTreeSet<String>)>>,
    sigs: &'a HashMap<String, FnSig>,
    /// Why a function's signature could not be lowered; reported only if
    /// the function is lowered or called.
    sig_errors: &'a HashMap<String, LowerError>,
    used_records: BTreeSet<String>,
    /// Synthesized external load stubs for scalar globals, by stub symbol.
    global_stubs: BTreeMap<String, Ty>,
}

impl Shared<'_> {
    fn sig(&self, sym: &str) -> Result<&FnSig> {
        match (self.sigs.get(sym), self.sig_errors.get(sym)) {
            (Some(s), _) => Ok(s),
            (None, Some(e)) => Err(e.clone()),
            (None, None) => malformed(format!("callee `{sym}` is not declared in the bundle")),
        }
    }
}

/// Prefix of the synthesized external callee that models reading a global.
pub const GLOBAL_LOAD_STUB_PREFIX: &str = "anneal.global_load.";

struct Targets {
    brk: usize,
    cont: Option<usize>,
    /// Number of enclosing scopes outside the loop or switch; a jump to
    /// `brk`/`cont` ends the lifetimes of the scopes above it.
    depth: usize,
}

struct SwitchCtx {
    blocks: Vec<usize>,
    labels: Vec<Option<i128>>,
    next: usize,
    /// Number of scopes open outside the `switch` body.
    depth: usize,
}

/// A `goto` whose target is resolved once every label is known. It jumps to
/// `block`, which `finish` fills with the `storageDead`s of the scopes the
/// jump leaves and a jump to the label.
struct PendingGoto {
    block: usize,
    label: String,
    /// Open scopes at the `goto` (outermost first), with their live locals.
    scopes: Vec<(usize, Vec<usize>)>,
}

struct FnLower<'s, 'a> {
    shared: &'s mut Shared<'a>,
    symbol: String,
    ret_ty: Ty,
    num_params: usize,
    locals: Vec<LocalDecl>,
    var_map: HashMap<u32, usize>,
    blocks: Vec<(Vec<Stmt>, Option<Terminator>)>,
    cur: usize,
    targets: Vec<Targets>,
    switches: Vec<SwitchCtx>,
    labels: HashMap<String, usize>,
    defined_labels: HashSet<String>,
    /// Open scopes at each label (outermost first), with how many locals
    /// each had declared before the label.
    label_scopes: HashMap<String, Vec<(usize, usize)>>,
    pending_gotos: Vec<PendingGoto>,
    /// A unique id for each entry of `scopes`.
    scope_ids: Vec<usize>,
    next_scope_id: usize,
    escaped: HashSet<u32>,
    written_vars: HashSet<u32>,
    top_level_vars: HashSet<u32>,
    temp_counter: usize,
    /// Locals of each open scope in declaration order, with their
    /// non-trivial destructors (always `None` in C).
    scopes: Vec<Vec<(usize, Option<String>)>>,
    /// C++ temporaries of the current full-expression.
    fe_temps: Vec<(usize, Option<String>)>,
    /// Dominating entry block of the current full-expression.
    fe_entry_bb: Option<usize>,
    /// Nesting depth of conditionally evaluated operands (`&&`, `||`, `?:`).
    cond_depth: usize,
    /// True while lowering a branch/switch controlling expression.
    in_cond: bool,
    has_this: bool,
    ret_is_ref: bool,
    /// Destructors only: member and base destructor calls that follow the
    /// body on every exit.
    dtor_epilogue: Vec<(Expr, String)>,
    abi_cxx: bool,
    param_non_null: Vec<bool>,
}
