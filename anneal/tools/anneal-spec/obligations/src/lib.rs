// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Builds a per-function evidence ledger for Anneal verification obligations.
//!
//! [`build`] combines three kinds of input into one [`Ledger`]:
//!
//! - Receipt Schema v3 documents written by `cargo anneal verify`. Their
//!   compiler census enumerates the crate's functions, and the `selected` list
//!   of a verified receipt names the functions, and the instances of generic
//!   functions, that the run's theorem covers.
//! - `request.json` files. A whole-crate request states a specification for
//!   every function in the crate; a selected-unit request states one for its
//!   `scope.roots`, the functions its zero-argument and lifetime-only
//!   `scope.instantiations` name, and the generic functions and instances that
//!   its type- or const-parameterized `scope.instantiations` entries produce.
//! - Rust sources carrying `anneal::spec` attributes or
//!   `anneal::external_spec!` blocks. Their targets also have a stated
//!   specification.
//!
//! Each function gets exactly one [`Tier`]. Nothing here re-checks a proof or
//! a receipt's integrity: the ledger only projects what its inputs say, so
//! receipts should first pass `cargo anneal inspect`.

#![forbid(unsafe_code)]

mod binding;

// The ledger's inputs, receipt and request parsing, ledger construction,
// and ratchet live in these modules. Their public items are re-exported
// below.
mod input;
mod ledger;
mod ratchet;
mod receipt;
mod request;

use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

use anneal_spec_lower::{list_targets, Source};
pub use binding::SpecSource;
use binding::{
    canonical_request_sha256, is_region_only_args, matches_instantiation_with_ctx,
    opt_sha256_field, parse_receipt_instantiations, same_monomorphic_def, split_callable_owner,
    MatchContext,
};
use serde_json::{json, Map, Value};

/// The JSON ledger format that [`Ledger::to_json`] writes and
/// [`Baseline::from_json`] reads.
pub const SCHEMA: &str = "anneal-obligations/1";

/// The prefix of every item ID. The rest of the ID is the function's compiler
/// census path, which is also the path that `request.json` roots and
/// `anneal-spec` targets use.
pub const ID_PREFIX: &str = "rust-path-v1::";

const SUCCESS_STATUSES: [&str; 4] = [
    "crate_verified",
    "selected_unit_verified",
    "tainted_crate_verified",
    "tainted_selected_unit_verified",
];
const FAILURE_STATUSES: [&str; 4] =
    ["compiler_failed", "proof_failed", "tool_failed", "unsupported"];
const FOUNDATION_AXIOMS: [&str; 3] = ["Classical.choice", "Quot.sound", "propext"];
/// The Profile v1, Profile v2, and MIR envelope theorems, in that order, that
/// `audit.canonicalRoot` names on a whole-crate receipt.
const CRATE_ROOTS: [&str; 3] = [
    "Trusted.MirSemantics.CrateTheorem",
    "Trusted.MirSemantics.CrateTheoremV2",
    "Trusted.Framework.CrateMirEnvelopeTheorem",
];
/// The same, on a selected-unit receipt.
const UNIT_ROOTS: [&str; 3] = [
    "Trusted.MirSemantics.UnitTheorem",
    "Trusted.MirSemantics.UnitTheoremV2",
    "Trusted.Framework.UnitMirEnvelopeTheorem",
];
/// Census kinds that the ledger tracks: the definitions that selected-unit
/// verification accepts as roots.
const FUNCTION_KINDS: [&str; 2] = ["AssocFn", "Fn"];
const SORRY_TAINT: &str = "sorry_in_proof";
const SORRY_AXIOM: &str = "sorryAx";

/// How much evidence an item has, ordered from weakest to strongest.
///
/// The derived order is the ratchet order: an item regresses when its tier
/// becomes smaller.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum Tier {
    /// A function in a receipt census with no stated specification.
    #[default]
    Uncontracted,
    /// A function with a stated specification but no complete verified proof
    /// among the inputs.
    Deferred,
    /// [`Tier::ProvenConditional`] as reported under `--audit-assumptions`,
    /// which refuses to count a proof whose receipt discloses conditions.
    Assumed,
    /// Reserved for runtime-checked obligations. No input format produces it
    /// yet.
    RuntimeChecked,
    /// Reserved for runtime-checked obligations that are also exercised by a
    /// fuzzing or Miri harness. No input format produces it yet.
    CheckedFuzz,
    /// Reserved for values minted by a verified validator. No input format
    /// produces it yet.
    EnvelopeMinted,
    /// Covered by a verified receipt that discloses at least one condition.
    ProvenConditional,
    /// Covered by a verified receipt that discloses no condition.
    ProvenClosed,
}

impl Tier {
    /// Every tier, weakest first.
    pub const ALL: [Tier; 8] = [
        Tier::Uncontracted,
        Tier::Deferred,
        Tier::Assumed,
        Tier::RuntimeChecked,
        Tier::CheckedFuzz,
        Tier::EnvelopeMinted,
        Tier::ProvenConditional,
        Tier::ProvenClosed,
    ];

    /// The tier's name in text and JSON output.
    pub const fn name(self) -> &'static str {
        match self {
            Tier::Uncontracted => "uncontracted",
            Tier::Deferred => "deferred",
            Tier::Assumed => "assumed",
            Tier::RuntimeChecked => "runtime_checked",
            Tier::CheckedFuzz => "checked_fuzz",
            Tier::EnvelopeMinted => "envelope_minted",
            Tier::ProvenConditional => "proven_conditional",
            Tier::ProvenClosed => "proven_closed",
        }
    }

    /// Parses a tier name.
    pub fn from_name(name: &str) -> Option<Tier> {
        Tier::ALL.into_iter().find(|t| t.name() == name)
    }

    /// Whether a verified receipt covers the item. [`Tier::Assumed`] is not
    /// proven: it is how `--audit-assumptions` reports a conditional proof.
    pub fn is_proven(self) -> bool {
        self >= Tier::ProvenConditional
    }
}

/// What a verified receipt establishes for the functions it selects.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Discharge {
    /// The kernel accepted a proof that uses neither `sorry` nor an axiom
    /// outside the Lean foundation, subject to the listed conditions.
    Proven(BTreeSet<String>),
    /// The proof uses `sorry` or a non-foundation axiom, for the listed
    /// reasons, so it establishes nothing about the selected functions.
    Incomplete(BTreeSet<String>),
}

pub use self::{
    input::{spec_inputs, Input, LabeledInput},
    ledger::{build, Entry, Ledger, SourceInfo},
    ratchet::{ratchet, Baseline},
    receipt::Receipt,
    request::{Request, ScopeKind},
};

fn describe_crate(name: &Option<String>) -> String {
    name.as_ref().map_or_else(|| "(none)".to_owned(), |n| format!("`{}`", escape_controls(n)))
}

fn item_id(path: &str) -> String {
    format!("{ID_PREFIX}{path}")
}

fn unify_crate(current: &mut Option<String>, found: &str, label: &str) -> Result<(), String> {
    match current {
        Some(name) if name != found => Err(escape_controls(&format!(
            "{label} is for crate `{found}`, but the ledger is for crate `{name}`"
        ))),
        Some(_) => Ok(()),
        None => {
            *current = Some(found.to_owned());
            Ok(())
        }
    }
}

fn field<'a>(obj: &'a Map<String, Value>, key: &str, ptr: &str) -> Result<&'a Value, String> {
    obj.get(key).ok_or_else(|| format!("missing {ptr}/{key}"))
}

fn str_field<'a>(obj: &'a Map<String, Value>, key: &str, ptr: &str) -> Result<&'a str, String> {
    field(obj, key, ptr)?.as_str().ok_or_else(|| format!("{ptr}/{key} must be a string"))
}

fn bool_field(obj: &Map<String, Value>, key: &str, ptr: &str) -> Result<bool, String> {
    field(obj, key, ptr)?.as_bool().ok_or_else(|| format!("{ptr}/{key} must be a boolean"))
}

fn obj_field<'a>(
    obj: &'a Map<String, Value>,
    key: &str,
    ptr: &str,
) -> Result<&'a Map<String, Value>, String> {
    field(obj, key, ptr)?.as_object().ok_or_else(|| format!("{ptr}/{key} must be an object"))
}

fn array_field<'a>(
    obj: &'a Map<String, Value>,
    key: &str,
    ptr: &str,
) -> Result<&'a Vec<Value>, String> {
    field(obj, key, ptr)?.as_array().ok_or_else(|| format!("{ptr}/{key} must be an array"))
}

fn u64_field(obj: &Map<String, Value>, key: &str, ptr: &str) -> Result<u64, String> {
    field(obj, key, ptr)?.as_u64().ok_or_else(|| format!("{ptr}/{key} must be an unsigned integer"))
}

fn value_str_array(value: &Value, ptr: &str) -> Result<Vec<String>, String> {
    value
        .as_array()
        .and_then(|a| a.iter().map(|v| v.as_str().map(str::to_owned)).collect::<Option<Vec<_>>>())
        .ok_or_else(|| format!("{ptr} must be an array of strings"))
}

/// Adds `<prefix>:<status>:<id>` for each entry of `obj`'s optional
/// `tcb_shims` array whose status is not `proved`.
fn shim_conditions(
    obj: &Map<String, Value>,
    ptr: &str,
    prefix: &str,
    conditions: &mut BTreeSet<String>,
) -> Result<(), String> {
    let Some(shims) = obj.get("tcb_shims") else {
        return Ok(());
    };
    let shims = shims.as_array().ok_or_else(|| format!("{ptr}/tcb_shims must be an array"))?;
    for (i, shim) in shims.iter().enumerate() {
        let ptr = format!("{ptr}/tcb_shims/{i}");
        let shim = shim.as_object().ok_or_else(|| format!("{ptr} must be an object"))?;
        let status = str_field(shim, "status", &ptr)?;
        if status != "proved" {
            let id = str_field(shim, "id", &ptr)?;
            conditions.insert(format!("{prefix}:{status}:{id}"));
        }
    }
    Ok(())
}

/// Adds `<label>:none` when `obj`'s optional `model_system_relation` has kind
/// `none`, which declares no relation between the model and the system.
fn relation_condition(
    obj: &Map<String, Value>,
    ptr: &str,
    label: &str,
    conditions: &mut BTreeSet<String>,
) -> Result<(), String> {
    let Some(relation) = obj.get("model_system_relation") else {
        return Ok(());
    };
    let ptr = format!("{ptr}/model_system_relation");
    let relation = relation.as_object().ok_or_else(|| format!("{ptr} must be an object"))?;
    if str_field(relation, "kind", &ptr)? == "none" {
        conditions.insert(format!("{label}:none"));
    }
    Ok(())
}

/// Escapes the control, line/paragraph-separator, and bidirectional-formatting
/// characters in `s`, an input string bound for human-readable output, so that
/// an input cannot forge output lines or send sequences to a terminal. JSON
/// output needs no such step.
pub fn escape_controls(s: &str) -> String {
    escape_chars(s, false)
}

/// Like [`escape_controls`], preserving `\n` line breaks between diagnostic
/// lines rendered by `anneal-spec-lower`.
fn escape_diagnostic_lines(s: &str) -> String {
    escape_chars(s, true)
}

fn escape_chars(s: &str, keep_lf: bool) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        if keep_lf && c == '\n' {
            out.push('\n');
            continue;
        }
        let unsafe_sep_or_bidi = matches!(
            c,
            '\u{061c}'
                | '\u{200e}'
                | '\u{200f}'
                | '\u{2028}'
                | '\u{2029}'
                | '\u{202a}'..='\u{202e}'
                | '\u{2066}'..='\u{2069}'
        );
        if c.is_control() || unsafe_sep_or_bidi {
            out.extend(c.escape_default());
        } else {
            out.push(c);
        }
    }
    out
}

fn str_array(obj: &Map<String, Value>, key: &str, ptr: &str) -> Result<Vec<String>, String> {
    array_field(obj, key, ptr)?
        .iter()
        .map(|v| v.as_str().map(str::to_owned))
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| format!("{ptr}/{key} must be an array of strings"))
}

#[cfg(test)]
mod tests;
