// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Type checking, polarity-directed model witness binding (`0`
//! `Classical.choice`), Mode-A/B `#[anneal::pure]` elaboration, recursive `wd`
//! with `True`-absorption, and lowering to Lean terms.

use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, BTreeSet},
};

use proc_macro2::Span;

use crate::{
    ast::{
        BinOp, Clause, ClosureBinder, Effect, Expr, ExprKind, IntConst, IntTy, ModelCard,
        ModelItem, Param, Pat, PatKind, PureFn, RustAdtShape, SpecFn, Ty, UnOp,
    },
    diag::Diagnostic,
    resolve::{
        lean_binder_ident, lean_field_ident, mangle_canon_path, reserved_param_name as res_param,
        resolve_known_path, rustc_enum_id,
    },
};

#[derive(Clone, Copy, Debug)]
struct IntLit {
    neg: bool,
    mag: u128,
}

impl IntLit {
    fn new(neg: bool, mag: u128) -> Self {
        Self { neg: neg && mag != 0, mag }
    }

    fn negate(self) -> Self {
        Self::new(!self.neg, self.mag)
    }

    fn to_lean(self) -> String {
        if self.neg {
            format!("({INT_NEG} {})", self.mag)
        } else {
            format!("({} : {INT})", self.mag)
        }
    }

    fn in_range(self, t: IntTy) -> bool {
        let (lo, hi) = t.range();
        if self.neg {
            t.signed && self.mag <= lo.unsigned_abs()
        } else {
            self.mag <= hi
        }
    }
}

impl std::fmt::Display for IntLit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.neg {
            write!(f, "-{}", self.mag)
        } else {
            write!(f, "{}", self.mag)
        }
    }
}

/// Polarity of the enclosing logical position for constructive witness binding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Polarity {
    /// Entry precondition (`requires` / `safety_requires`): existential
    /// witness.
    Precondition,
    /// Conclusion (`ensures`, `==>` consequent, `#[anneal::invariant]`):
    /// existential for active memory, universal for `old(...)`.
    Positive,
    /// Antecedent (`==>` left-hand side, inside `!`): universal witness.
    Negative,
}

impl Polarity {
    fn flip(self) -> Self {
        match self {
            Polarity::Precondition | Polarity::Positive => Polarity::Negative,
            Polarity::Negative => Polarity::Positive,
        }
    }
}

/// One hoisted partial projection (`e@`, `old(e)@`, or `*e`) bound at the
/// enclosing atomic predicate boundary.
#[derive(Clone, Debug)]
struct HoistedStep {
    binder: String,
    lean_ty: String,
    opt_expr: String,
    is_old: bool,
}

/// A lowered expression with its semantic [`Ty`].
#[derive(Clone, Debug)]
enum Low {
    Prop(String),
    Int(String, Ty),
    Unit(String),
    Char(String),
    /// Lowered value of a composite or modeled type (`Seq`, `Option`, `Result`,
    /// `Tuple`, `Array`, or `Ty::Adt` model carrier).
    Term(String, Ty),
    /// Raw concrete MIR `Val` expression (prior to `@` or `*` projection).
    RawVal {
        val_lean: String,
        ty: Ty,
        is_old: bool,
    },
    /// An integer literal whose type is fixed by context.
    Lit(IntLit, Span),
    /// An integer-valued `if` whose branches are all untyped literals, such
    /// as `if c { 1 } else { 0 }`: the lowered term, and each literal leaf
    /// to range-check once context fixes the type.
    UntypedIf(String, Vec<(IntLit, Span)>),
}

/// Which runtime helpers, binders, and models the lowered text referenced.
#[derive(Default)]
pub struct Uses {
    pub q: Cell<bool>,
    pub out: Cell<bool>,
    pub val_int: Cell<bool>,
    pub val_nat: Cell<bool>,
    pub val_bool: Cell<bool>,
    pub arg: Cell<bool>,
    pub deref_v2: Cell<bool>,
    pub decode_int: Cell<bool>,
    pub decode_bool: Cell<bool>,
    pub decode_char: Cell<bool>,
    pub decode_unit: Cell<bool>,
    pub decode_option: Cell<bool>,
    pub decode_pair: Cell<bool>,
    pub ptr_of: Cell<bool>,
    pub alloc_id_of: Cell<bool>,
    pub offset_of: Cell<bool>,
    pub ptr_is_null: Cell<bool>,
    pub ptr_is_aligned: Cell<bool>,
    pub neg_ptr_is_aligned: Cell<bool>,
    pub slice_len: Cell<bool>,
    pub tuple_elem: Cell<bool>,
    pub mut_spans: Cell<bool>,
    pub after_expiry_frame: Cell<bool>,
    pub decode_array: Cell<bool>,
    pub decode_slice: Cell<bool>,
    pub seq_index: Cell<bool>,
    pub seq_subslice: Cell<bool>,
    pub int_cmp_bool: Cell<bool>,
    pub models: RefCell<BTreeSet<String>>,
    pub next_witness: Cell<usize>,
    undecidable: RefCell<Option<(Span, String)>>,
}

impl Uses {
    pub fn merge_from(&self, other: &Uses) {
        self.val_int.set(self.val_int.get() | other.val_int.get());
        self.val_nat.set(self.val_nat.get() | other.val_nat.get());
        self.val_bool.set(self.val_bool.get() | other.val_bool.get());
        self.arg.set(self.arg.get() | other.arg.get());
        self.deref_v2.set(self.deref_v2.get() | other.deref_v2.get());
        self.decode_int.set(self.decode_int.get() | other.decode_int.get());
        self.decode_bool.set(self.decode_bool.get() | other.decode_bool.get());
        self.decode_char.set(self.decode_char.get() | other.decode_char.get());
        self.decode_unit.set(self.decode_unit.get() | other.decode_unit.get());
        self.decode_option.set(self.decode_option.get() | other.decode_option.get());
        self.decode_pair.set(self.decode_pair.get() | other.decode_pair.get());
        self.ptr_of.set(self.ptr_of.get() | other.ptr_of.get());
        self.alloc_id_of.set(self.alloc_id_of.get() | other.alloc_id_of.get());
        self.offset_of.set(self.offset_of.get() | other.offset_of.get());
        self.ptr_is_null.set(self.ptr_is_null.get() | other.ptr_is_null.get());
        self.ptr_is_aligned.set(self.ptr_is_aligned.get() | other.ptr_is_aligned.get());
        self.neg_ptr_is_aligned.set(self.neg_ptr_is_aligned.get() | other.neg_ptr_is_aligned.get());
        self.slice_len.set(self.slice_len.get() | other.slice_len.get());
        self.tuple_elem.set(self.tuple_elem.get() | other.tuple_elem.get());
        self.mut_spans.set(self.mut_spans.get() | other.mut_spans.get());
        self.after_expiry_frame.set(self.after_expiry_frame.get() | other.after_expiry_frame.get());
        self.decode_array.set(self.decode_array.get() | other.decode_array.get());
        self.decode_slice.set(self.decode_slice.get() | other.decode_slice.get());
        self.seq_index.set(self.seq_index.get() | other.seq_index.get());
        self.seq_subslice.set(self.seq_subslice.get() | other.seq_subslice.get());
        self.int_cmp_bool.set(self.int_cmp_bool.get() | other.int_cmp_bool.get());
        self.models.borrow_mut().extend(other.models.borrow().iter().cloned());
    }

    fn fresh_id(&self) -> usize {
        let id = self.next_witness.get();
        self.next_witness.set(id + 1);
        id
    }

    fn set_undecidable(&self, span: Span, reason: impl Into<String>) {
        let mut slot = self.undecidable.borrow_mut();
        if slot.is_none() {
            *slot = Some((span, reason.into()));
        }
    }
}

/// Lean declaration shape of `Model_<canon>`.
#[derive(Clone, Debug)]
pub enum ModelCarrier {
    Abbrev(Ty),
    Unit,
    Empty,
    FieldlessEnum(Vec<(String, u128)>),
    PayloadEnum(Vec<(String, Vec<Ty>)>),
    Struct(Vec<(String, Ty)>),
}

/// Checked and elaborated `#[anneal::model]` item ready for `emit.rs`.
#[derive(Clone, Debug)]
pub struct CheckedModel {
    pub path: String,
    pub name: String,
    pub canon: String,
    pub card: ModelCard,
    pub carrier: ModelCarrier,
    pub mir_ty_lean: String,
    pub decode_body_lean: String,
    pub inv_body_lean: String,
    pub inv_wd_lean: Option<String>,
    pub has_nontrivial_inv: bool,
    pub total_dec: bool,
    pub vacuous_ok: Option<String>,
    pub file: usize,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct HelperSig {
    pub decl_suffix: String,
    pub lean_name: String,
    pub lean_pre_name: Option<String>,
    pub params: Vec<Ty>,
    pub ret: Ty,
    pub inline_exec: bool,
}

#[derive(Clone, Debug)]
pub struct LoweredHelper {
    pub decl_suffix: String,
    pub body_lean: String,
    pub pre_lean: Option<String>,
    pub verified_entry: Option<(SpecFn, LoweredFn)>,
}

#[derive(Clone, Debug)]
enum Binding {
    /// The `i`-th MIR argument of the specified function (`Val` in
    /// `_q__anneal`).
    Arg(usize, Ty),
    /// The MIR return value bound by `ensures(|ret| ...)`
    /// (`_ret__anneal : Val`).
    Ret(Ty),
    /// A `#[anneal::pure]` helper parameter (`bool` parameters lower to
    /// `Prop` without `Decidable`).
    HelperParam(String, Ty),
    /// A projected MIR `Val` expression (e.g.
    /// `specTupleElem _ret__anneal idx`).
    RawExpr(String, Ty),
    /// An already-decoded specification/model value (`let`, `match` pattern
    /// binder, quantifier binder, or `self` in `invariant`).
    Value(String, Ty),
    /// Raw `Val` / `CallerMemory` parameter inside a custom
    /// `decode(|v, cm| ...)` closure.
    RawValParam(String),
    RawCmParam(String),
}

pub struct Env<'a> {
    pub namespace: &'a str,
    pub module: &'a [String],
    pub crate_slug: Option<&'a str>,
    pub models: &'a BTreeMap<String, CheckedModel>,
    pub helpers: &'a BTreeMap<String, HelperSig>,
    names: BTreeMap<String, Binding>,
    pub uses: &'a Uses,
    in_requires: bool,
    in_old: bool,
    in_neg_or_iff: bool,
    mode_a: bool,
    active_cm: &'static str,
}

/// Lean identifier for an arbitrary Rust identifier; guillemets escape Lean
/// syntax keywords while renaming ambient `Init.*` globals to `«u_<name>»`.
pub fn lean_ident(name: &str) -> String {
    lean_binder_ident(name)
}

pub const INT: &str = "Int";
const INT_NEG: &str = "Int.neg";
const TRUE: &str = "True";
const FALSE: &str = "False";
pub const VAL: &str = "Trusted.MirSemantics.Val";
const VAL_UNIT: &str = "Trusted.MirSemantics.Val.unit";
const INT_TDIV: &str = "Trusted.MirSemantics.intTdiv";
const INT_TMOD: &str = "Trusted.MirSemantics.intTmod";
const INT_EMOD: &str = "Trusted.MirSemantics.intEmod";
const INT_SHL: &str = "Trusted.MirSemantics.intShiftLeft";
const INT_SHR: &str = "Trusted.MirSemantics.intShiftRight";
const INT_NOT: &str = "Trusted.MirSemantics.intNot";
const BV_OF_INT: &str = "Trusted.MirSemantics.bvOfInt";
const BV_TO_INT: &str = "Trusted.MirSemantics.bvToInt";
pub const SPEC_NAMESPACE: &str = "Spec";
pub const SPECS_ROOT: &str = "Specs";

pub fn helper_decl_suffix(h: &PureFn) -> String {
    if h.module.is_empty() && !h.path.contains("::") {
        h.name.clone()
    } else {
        mangle_canon_path(&h.path)
    }
}

pub fn helper_lean_name(namespace: &str, suffix: &str) -> String {
    format!("{namespace}.pure_{suffix}")
}

pub fn reserved_param_name(name: &str) -> bool {
    res_param(name)
}

const INTRINSICS: &[&str] = &[
    "math",
    "Some",
    "None",
    "Ok",
    "Err",
    "wrapping_add",
    "wrapping_sub",
    "wrapping_mul",
    "no_overflow_add",
    "no_overflow_sub",
    "no_overflow_mul",
];

fn modulus(t: IntTy) -> String {
    if t.bits == 128 {
        "340282366920938463463374607431768211456".into()
    } else {
        (1u128 << t.bits).to_string()
    }
}

fn half_modulus(t: IntTy) -> u128 {
    1u128 << (t.bits - 1)
}

fn int_lit(v: IntLit) -> String {
    v.to_lean()
}

fn int_const(t: IntTy, c: IntConst) -> (IntLit, IntTy) {
    let (lo, hi) = t.range();
    match c {
        IntConst::Min => (IntLit::new(lo < 0, lo.unsigned_abs()), t),
        IntConst::Max => (IntLit::new(false, hi), t),
        IntConst::Bits => (
            IntLit::new(false, u128::from(t.bits)),
            IntTy { bits: 32, signed: false, pointer_sized: false },
        ),
    }
}

fn type_error(span: Span, msg: impl Into<String>) -> Diagnostic {
    Diagnostic::new("E_ANNEAL_SPEC_TYPE_MISMATCH", span, msg)
}

fn levenshtein(a: &str, b: &str) -> usize {
    let b: Vec<char> = b.chars().collect();
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    for (i, ca) in a.chars().enumerate() {
        let mut cur = vec![i + 1];
        for (j, cb) in b.iter().enumerate() {
            cur.push((prev[j] + usize::from(ca != *cb)).min(prev[j + 1] + 1).min(cur[j] + 1));
        }
        prev = cur;
    }
    prev[b.len()]
}

fn suggest<'b>(name: &str, candidates: impl Iterator<Item = &'b String>) -> Option<String> {
    candidates
        .map(|c| (levenshtein(name, c), c))
        .filter(|(d, _)| *d <= 2)
        .min()
        .map(|(_, c)| c.clone())
}

/// Syntactic `True`-absorbing conjunction (`True ∧ P ⇝ P`, `P ∧ True ⇝ P`).
pub fn conj_true_absorb(parts: &[String]) -> String {
    let filtered: Vec<&String> = parts.iter().filter(|p| p.as_str() != TRUE).collect();
    match filtered.as_slice() {
        [] => TRUE.to_string(),
        [one] => (*one).clone(),
        many => format!("({})", many.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(" ∧ ")),
    }
}

fn imp_true_absorb(lhs: &str, rhs: &str) -> String {
    if rhs == TRUE {
        TRUE.to_string()
    } else if lhs == TRUE {
        rhs.to_string()
    } else {
        format!("({lhs} → {rhs})")
    }
}

/// Resolves all `Ty::Adt` paths inside `ty` against `known_models`, failing
/// closed with `E_ANNEAL_UNSUPPORTED_TYPE` if an unknown type is named.
pub fn resolve_ty(
    ty: &Ty,
    module: &[String],
    crate_slug: Option<&str>,
    known_models: &BTreeSet<String>,
    span: Span,
) -> Result<Ty, Diagnostic> {
    match ty {
        Ty::Bool | Ty::Unit | Ty::Char | Ty::Int(_) | Ty::Math | Ty::Never => Ok(ty.clone()),
        Ty::Seq(inner) => {
            Ok(Ty::Seq(Box::new(resolve_ty(inner, module, crate_slug, known_models, span)?)))
        }
        Ty::Option(inner) => {
            Ok(Ty::Option(Box::new(resolve_ty(inner, module, crate_slug, known_models, span)?)))
        }
        Ty::Result(ok, err) => Ok(Ty::Result(
            Box::new(resolve_ty(ok, module, crate_slug, known_models, span)?),
            Box::new(resolve_ty(err, module, crate_slug, known_models, span)?),
        )),
        Ty::Tuple(ts) => {
            let mut out = Vec::with_capacity(ts.len());
            for t in ts {
                out.push(resolve_ty(t, module, crate_slug, known_models, span)?);
            }
            Ok(Ty::Tuple(out))
        }
        Ty::Array(elem, n) => {
            Ok(Ty::Array(Box::new(resolve_ty(elem, module, crate_slug, known_models, span)?), *n))
        }
        Ty::Slice(elem) => {
            Ok(Ty::Slice(Box::new(resolve_ty(elem, module, crate_slug, known_models, span)?)))
        }
        Ty::Ref { mutable, inner } => Ok(Ty::Ref {
            mutable: *mutable,
            inner: Box::new(resolve_ty(inner, module, crate_slug, known_models, span)?),
        }),
        Ty::RawPtr { mutable, inner } => Ok(Ty::RawPtr {
            mutable: *mutable,
            inner: Box::new(resolve_ty(inner, module, crate_slug, known_models, span)?),
        }),
        Ty::Adt { path, args } => {
            if !args.is_empty() {
                return Err(Diagnostic::new(
                    "E_ANNEAL_UNSUPPORTED_TYPE",
                    span,
                    format!("generic ADT `{}` requires closed instantiation", ty.describe()),
                ));
            }
            let Some(resolved) = resolve_known_path(path, module, crate_slug, known_models) else {
                return Err(Diagnostic::new(
                    "E_ANNEAL_UNSUPPORTED_TYPE",
                    span,
                    format!(
                        "type `{path}` is not a supported primitive or `#[anneal::model]` type"
                    ),
                )
                .help("annotate nominal structs and enums with `#[anneal::model]`"));
            };
            Ok(Ty::Adt { path: resolved, args: Vec::new() })
        }
    }
}

/// Lean `Type 0` representation of `ty` when used as a model carrier, field,
/// container element, or quantifier domain.
pub fn model_lean_ty(ty: &Ty, namespace: &str, models: &BTreeMap<String, CheckedModel>) -> String {
    match ty {
        Ty::Bool => "Bool".into(),
        Ty::Unit => "Unit".into(),
        Ty::Char => "Char".into(),
        Ty::Int(_) | Ty::Math => INT.into(),
        Ty::Never => "Empty".into(),
        Ty::Seq(inner) | Ty::Slice(inner) | Ty::Array(inner, _) => {
            format!("(List {})", model_lean_ty(inner, namespace, models))
        }
        Ty::Option(inner) => format!("(Option {})", model_lean_ty(inner, namespace, models)),
        Ty::Result(ok, err) => format!(
            "(Except {} {})",
            model_lean_ty(err, namespace, models),
            model_lean_ty(ok, namespace, models)
        ),
        Ty::Tuple(ts) => {
            let mut it = ts.iter().rev();
            let last = model_lean_ty(it.next().expect("non-empty tuple"), namespace, models);
            it.fold(last, |acc, t| format!("({} × {acc})", model_lean_ty(t, namespace, models)))
        }
        Ty::Ref { inner, .. } => model_lean_ty(inner, namespace, models),
        Ty::RawPtr { .. } => "Trusted.MirModel.PtrVal".into(),
        Ty::Adt { path, .. } => {
            let m = &models[path];
            format!("{namespace}.Model_{}", m.canon)
        }
    }
}

/// Lean `MirTy` expression for `ty`.
pub fn mir_ty_expr(ty: &Ty, namespace: &str, models: &BTreeMap<String, CheckedModel>) -> String {
    match ty {
        Ty::Bool => ".bool".into(),
        Ty::Unit => ".unit".into(),
        Ty::Char => ".char".into(),
        Ty::Never => ".never".into(),
        Ty::Int(t) => format!(".int {} {}", t.lean_width(), t.signed),
        Ty::Option(inner) => format!(".option ({})", mir_ty_expr(inner, namespace, models)),
        Ty::Tuple(ts) => {
            let elems: Vec<String> = ts.iter().map(|t| mir_ty_expr(t, namespace, models)).collect();
            format!(".tuple [{}]", elems.join(", "))
        }
        Ty::Array(elem, n) => format!(".array ({}) {n}", mir_ty_expr(elem, namespace, models)),
        Ty::Slice(elem) => format!(".slice ({})", mir_ty_expr(elem, namespace, models)),
        Ty::Ref { mutable, inner } => {
            let m = if *mutable { ".mut" } else { ".shared" };
            let inner_s = mir_ty_expr(inner, namespace, models);
            if inner_s.contains(' ') {
                format!(".ref {m} ({inner_s})")
            } else {
                format!(".ref {m} {inner_s}")
            }
        }
        Ty::RawPtr { mutable, inner } => {
            let m = if *mutable { ".mut" } else { ".shared" };
            let inner_s = mir_ty_expr(inner, namespace, models);
            if inner_s.contains(' ') {
                format!(".rawPtr {m} ({inner_s})")
            } else {
                format!(".rawPtr {m} {inner_s}")
            }
        }
        Ty::Adt { path, .. } => {
            let m = &models[path];
            format!("{namespace}.ty_{}", m.canon)
        }
        Ty::Math | Ty::Seq(_) | Ty::Result(_, _) => {
            unreachable!("ghost-only type `{}` in concrete MIR signature", ty.describe())
        }
    }
}

/// Canonical decoder expression (`Val → CallerMemory → Option M`) emitted in
/// `{namespace}`.
fn elem_decoder_expr(
    ty: &Ty,
    namespace: &str,
    models: &BTreeMap<String, CheckedModel>,
    uses: &Uses,
) -> Result<String, &'static str> {
    match ty {
        Ty::Int(it) => {
            uses.decode_int.set(true);
            Ok(format!("({namespace}.specDecodeInt {} {})", it.lean_width(), it.signed))
        }
        Ty::Bool => {
            uses.decode_bool.set(true);
            Ok(format!("{namespace}.specDecodeBool"))
        }
        Ty::Char => {
            uses.decode_char.set(true);
            Ok(format!("{namespace}.specDecodeChar"))
        }
        Ty::Unit => {
            uses.decode_unit.set(true);
            Ok(format!("{namespace}.specDecodeUnit"))
        }
        Ty::Option(inner) => {
            uses.decode_option.set(true);
            let sub = elem_decoder_expr(inner, namespace, models, uses)?;
            Ok(format!("({namespace}.specDecodeOption {sub})"))
        }
        Ty::Tuple(ts) if ts.len() == 2 => {
            uses.decode_pair.set(true);
            let d0 = elem_decoder_expr(&ts[0], namespace, models, uses)?;
            let d1 = elem_decoder_expr(&ts[1], namespace, models, uses)?;
            Ok(format!("({namespace}.specDecodePair {d0} {d1})"))
        }
        Ty::Array(elem, n) => {
            uses.decode_array.set(true);
            let d = elem_decoder_expr(elem, namespace, models, uses)?;
            Ok(format!("({namespace}.specDecodeArray {d} {n})"))
        }
        Ty::Ref { inner, .. } => match inner.as_ref() {
            Ty::Slice(elem) => {
                uses.decode_slice.set(true);
                let elem_mir = mir_ty_expr(elem, namespace, models);
                let d = elem_decoder_expr(elem, namespace, models, uses)?;
                Ok(format!("({namespace}.specDecodeSlice ({elem_mir}) {d})"))
            }
            _ => Err("unsupported reference element type in decoder"),
        },
        Ty::Adt { path, .. } => {
            uses.models.borrow_mut().insert(path.clone());
            let m = &models[path];
            Ok(format!("(Trusted.Framework.ModelView.decodeAt {namespace}.view_{})", m.canon))
        }
        _ => Err("unsupported container element type in decoder"),
    }
}

/// Checks and elaborates all `#[anneal::model]` items in topological order.
pub fn check_models(
    raw_models: &[ModelItem],
    crate_slug: Option<&str>,
    namespace: &str,
    helpers: &BTreeMap<String, HelperSig>,
    runtime: &Uses,
) -> Result<BTreeMap<String, CheckedModel>, Vec<(usize, Diagnostic)>> {
    let mut errors = Vec::new();
    let mut known_paths = BTreeSet::new();
    for m in raw_models {
        if m.name.contains("__anneal") || res_param(&m.name) {
            errors.push((
                m.file,
                Diagnostic::new(
                    "E_ANNEAL_RESERVED_PARAM_NAME",
                    m.span,
                    format!("`{}` cannot name a modeled type", m.name),
                ),
            ));
            continue;
        }
        if !known_paths.insert(m.path.clone()) {
            errors.push((
                m.file,
                Diagnostic::new(
                    "E_ANNEAL_DUPLICATE_TARGET",
                    m.span,
                    format!("model for `{}` is defined more than once", m.path),
                ),
            ));
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }

    // First pass: build carrier & MirTy signatures so mutually referencing or
    // nested model fields resolve deterministically.
    fn resolve_one(
        t: &Ty,
        s: Span,
        module: &[String],
        crate_slug: Option<&str>,
        known_paths: &BTreeSet<String>,
        file: usize,
        errors: &mut Vec<(usize, Diagnostic)>,
    ) -> Option<Ty> {
        match resolve_ty(t, module, crate_slug, known_paths, s) {
            Ok(rt) => Some(rt),
            Err(d) => {
                errors.push((file, d));
                None
            }
        }
    }
    let mut map: BTreeMap<String, CheckedModel> = BTreeMap::new();
    for m in raw_models {
        let canon = mangle_canon_path(&m.path);
        let ty_ov = m.model.ty_override.as_ref().and_then(|t| {
            resolve_one(
                t,
                m.model.attr_span,
                &m.module,
                crate_slug,
                &known_paths,
                m.file,
                &mut errors,
            )
        });
        let fields_ov: Option<Vec<(String, Ty)>> = m.model.fields_override.as_ref().map(|fs| {
            let mut out = Vec::new();
            for f in fs {
                if f.name.contains("__anneal") {
                    errors.push((
                        m.file,
                        Diagnostic::new(
                            "E_ANNEAL_RESERVED_PARAM_NAME",
                            f.span,
                            format!("`{}` cannot name a model field", f.name),
                        ),
                    ));
                }
                if let Some(rt) = resolve_one(
                    &f.ty,
                    f.span,
                    &m.module,
                    crate_slug,
                    &known_paths,
                    m.file,
                    &mut errors,
                ) {
                    out.push((f.name.clone(), rt));
                }
            }
            out
        });

        let resolved_shape = match &m.shape {
            RustAdtShape::UnitStruct => RustAdtShape::UnitStruct,
            RustAdtShape::TupleStruct(ts) => {
                let mut rts = Vec::new();
                for t in ts {
                    if let Some(rt) = resolve_one(
                        t,
                        m.span,
                        &m.module,
                        crate_slug,
                        &known_paths,
                        m.file,
                        &mut errors,
                    ) {
                        rts.push(rt);
                    }
                }
                RustAdtShape::TupleStruct(rts)
            }
            RustAdtShape::NamedStruct(fs) => {
                let mut rfs = Vec::new();
                for f in fs {
                    if f.name.contains("__anneal") {
                        errors.push((
                            m.file,
                            Diagnostic::new(
                                "E_ANNEAL_RESERVED_PARAM_NAME",
                                f.span,
                                format!("`{}` cannot name a struct field", f.name),
                            ),
                        ));
                    }
                    if let Some(rt) = resolve_one(
                        &f.ty,
                        f.span,
                        &m.module,
                        crate_slug,
                        &known_paths,
                        m.file,
                        &mut errors,
                    ) {
                        rfs.push(crate::ast::ModelField {
                            name: f.name.clone(),
                            ty: rt,
                            span: f.span,
                        });
                    }
                }
                RustAdtShape::NamedStruct(rfs)
            }
            RustAdtShape::FieldlessEnum { repr_int, variants } => {
                for (vname, _) in variants {
                    if vname.contains("__anneal") {
                        errors.push((
                            m.file,
                            Diagnostic::new(
                                "E_ANNEAL_RESERVED_PARAM_NAME",
                                m.span,
                                format!("`{vname}` cannot name an enum variant"),
                            ),
                        ));
                    }
                }
                RustAdtShape::FieldlessEnum { repr_int: *repr_int, variants: variants.clone() }
            }
            RustAdtShape::PayloadEnum { variants } => {
                let mut rvs = Vec::new();
                for (vname, vtys) in variants {
                    let mut rvtys = Vec::new();
                    for vt in vtys {
                        if let Some(rt) = resolve_one(
                            vt,
                            m.span,
                            &m.module,
                            crate_slug,
                            &known_paths,
                            m.file,
                            &mut errors,
                        ) {
                            rvtys.push(rt);
                        }
                    }
                    rvs.push((vname.clone(), rvtys));
                }
                RustAdtShape::PayloadEnum { variants: rvs }
            }
        };

        let card = m.model.card.unwrap_or_else(|| {
            if let Some(Ty::Unit) = &ty_ov {
                return ModelCard::Singleton;
            }
            if let Some(Ty::Never) = &ty_ov {
                return ModelCard::Empty;
            }
            match &resolved_shape {
                RustAdtShape::UnitStruct => ModelCard::Singleton,
                RustAdtShape::NamedStruct(fs) if fs.is_empty() && fields_ov.is_none() => {
                    ModelCard::Singleton
                }
                RustAdtShape::TupleStruct(ts) if ts.is_empty() && fields_ov.is_none() => {
                    ModelCard::Singleton
                }
                RustAdtShape::FieldlessEnum { variants, .. } => match variants.len() {
                    0 => ModelCard::Empty,
                    1 => ModelCard::Singleton,
                    _ => ModelCard::Multi,
                },
                RustAdtShape::PayloadEnum { variants } if variants.is_empty() => ModelCard::Empty,
                _ => ModelCard::Multi,
            }
        });

        let carrier = if let Some(t) = ty_ov {
            ModelCarrier::Abbrev(t)
        } else if let Some(fs) = fields_ov {
            if fs.is_empty() {
                ModelCarrier::Unit
            } else {
                ModelCarrier::Struct(fs)
            }
        } else {
            match &resolved_shape {
                RustAdtShape::UnitStruct => ModelCarrier::Unit,
                RustAdtShape::TupleStruct(ts) if ts.is_empty() => ModelCarrier::Unit,
                RustAdtShape::TupleStruct(ts) if ts.len() == 1 => {
                    ModelCarrier::Abbrev(ts[0].clone())
                }
                RustAdtShape::TupleStruct(ts) => ModelCarrier::Struct(
                    ts.iter().enumerate().map(|(idx, t)| (format!("f{idx}"), t.clone())).collect(),
                ),
                RustAdtShape::NamedStruct(fs) if fs.is_empty() => ModelCarrier::Unit,
                RustAdtShape::NamedStruct(fs) => ModelCarrier::Struct(
                    fs.iter().map(|f| (f.name.clone(), f.ty.clone())).collect(),
                ),
                RustAdtShape::FieldlessEnum { variants, .. } if variants.is_empty() => {
                    ModelCarrier::Empty
                }
                RustAdtShape::FieldlessEnum { variants, .. } => {
                    let mut next_d = 0u128;
                    let mut out = Vec::with_capacity(variants.len());
                    for (vn, explicit) in variants {
                        let d = explicit.unwrap_or(next_d);
                        next_d = d + 1;
                        out.push((vn.clone(), d));
                    }
                    ModelCarrier::FieldlessEnum(out)
                }
                RustAdtShape::PayloadEnum { variants } if variants.is_empty() => {
                    ModelCarrier::Empty
                }
                RustAdtShape::PayloadEnum { variants } => {
                    ModelCarrier::PayloadEnum(variants.clone())
                }
            }
        };

        map.insert(
            m.path.clone(),
            CheckedModel {
                path: m.path.clone(),
                name: m.name.clone(),
                canon,
                card,
                carrier,
                mir_ty_lean: String::new(),
                decode_body_lean: String::new(),
                inv_body_lean: TRUE.into(),
                inv_wd_lean: None,
                has_nontrivial_inv: !m.invariants.is_empty(),
                total_dec: true,
                vacuous_ok: m.vacuous_ok.clone(),
                file: m.file,
                span: m.span,
            },
        );
    }
    if !errors.is_empty() {
        return Err(errors);
    }

    // Second pass: synthesize `mir_ty_lean`, `decode_body_lean`, and
    // `inv_body_lean`.
    let snapshot = map.clone();
    for m in raw_models {
        let cm = map.get_mut(&m.path).unwrap();
        // 1. Concrete `MirTy`
        cm.mir_ty_lean = match &m.shape {
            RustAdtShape::UnitStruct => ".unit".into(),
            RustAdtShape::TupleStruct(ts) => {
                let rts: Vec<String> = ts
                    .iter()
                    .map(|t| {
                        let rt =
                            resolve_ty(t, &m.module, crate_slug, &known_paths, m.span).unwrap();
                        mir_ty_expr(&rt, namespace, &snapshot)
                    })
                    .collect();
                match rts.as_slice() {
                    [] => ".unit".into(),
                    [single] => single.clone(),
                    many => format!(".tuple [{}]", many.join(", ")),
                }
            }
            RustAdtShape::NamedStruct(fs) => {
                let rts: Vec<String> = fs
                    .iter()
                    .map(|f| {
                        let rt =
                            resolve_ty(&f.ty, &m.module, crate_slug, &known_paths, f.span).unwrap();
                        mir_ty_expr(&rt, namespace, &snapshot)
                    })
                    .collect();
                match rts.as_slice() {
                    [] => ".unit".into(),
                    [single] => single.clone(),
                    many => format!(".tuple [{}]", many.join(", ")),
                }
            }
            RustAdtShape::FieldlessEnum { repr_int, variants } => {
                if variants.is_empty() {
                    ".never".into()
                } else {
                    let id = rustc_enum_id(&m.path);
                    let (dw, ds) = match repr_int {
                        Some(it) => (it.lean_width(), it.signed),
                        None => (".isize", true),
                    };
                    let mut next_d = 0u128;
                    let mut discrs = Vec::with_capacity(variants.len());
                    let mut max_d = 0u128;
                    for (_, exp) in variants {
                        let d = exp.unwrap_or(next_d);
                        next_d = d + 1;
                        max_d = max_d.max(d);
                        discrs.push(d.to_string());
                    }
                    let tag_repr = if variants.len() <= 1 {
                        ".zeroSized".to_string()
                    } else if let Some(it) = repr_int {
                        format!(".scalar {} {}", it.lean_width(), it.signed)
                    } else if max_d <= u8::MAX as u128 {
                        ".scalar .i8 false".to_string()
                    } else if max_d <= u16::MAX as u128 {
                        ".scalar .i16 false".to_string()
                    } else if max_d <= u32::MAX as u128 {
                        ".scalar .i32 false".to_string()
                    } else if max_d <= u64::MAX as u128 {
                        ".scalar .i64 false".to_string()
                    } else {
                        ".scalar .i128 false".to_string()
                    };
                    format!(
                        ".enum {{\n    id := {id}\n    discrWidth := {dw}\n    discrSigned := {ds}\n    tagRepr := {tag_repr}\n    discriminants := [{}]\n  }}",
                        discrs.join(", ")
                    )
                }
            }
            RustAdtShape::PayloadEnum { variants } => {
                if variants.is_empty() {
                    ".never".into()
                } else {
                    ".unit".into()
                }
            }
        };

        // 2. Decoder body (`_v__anneal : Val`, `_cm__anneal : CallerMemory`)
        if let Some(dec) = &m.model.decode {
            cm.total_dec = !dec.is_opt;
            if cm.card == ModelCard::Singleton && !cm.total_dec && cm.vacuous_ok.is_none() {
                errors.push((
                    m.file,
                    Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        dec.span,
                        "`card = singleton` with partial `decode_opt` requires \
                         `#[anneal::vacuous_ok(reason = \"...\")]` disclosure",
                    ),
                ));
            }
            let mut names = BTreeMap::new();
            if dec.val_param != "_" {
                if dec.val_param.contains("__anneal") || res_param(&dec.val_param) {
                    errors.push((
                        m.file,
                        Diagnostic::new(
                            "E_ANNEAL_RESERVED_PARAM_NAME",
                            dec.span,
                            format!("`{}` cannot name a decode parameter", dec.val_param),
                        ),
                    ));
                }
                names.insert(dec.val_param.clone(), Binding::RawValParam("_v__anneal".into()));
            }
            if let Some(cmp) = &dec.cm_param {
                if cmp != "_" {
                    if cmp.contains("__anneal") || res_param(cmp) {
                        errors.push((
                            m.file,
                            Diagnostic::new(
                                "E_ANNEAL_RESERVED_PARAM_NAME",
                                dec.span,
                                format!("`{cmp}` cannot name a decode parameter"),
                            ),
                        ));
                    }
                    names.insert(cmp.clone(), Binding::RawCmParam("_cm__anneal".into()));
                }
            }
            let target_ty = match &cm.carrier {
                ModelCarrier::Abbrev(t) => t.clone(),
                ModelCarrier::Unit => Ty::Unit,
                ModelCarrier::Empty => Ty::Never,
                _ => Ty::Adt { path: m.path.clone(), args: Vec::new() },
            };
            let expected = if dec.is_opt { Ty::Option(Box::new(target_ty)) } else { target_ty };
            let env = Env {
                namespace,
                module: &m.module,
                crate_slug,
                models: &snapshot,
                helpers,
                names,
                uses: runtime,
                in_requires: false,
                in_old: false,
                in_neg_or_iff: false,
                mode_a: true,
                active_cm: "_cm__anneal",
            };
            match env.lower_typed_value(&dec.body, &expected) {
                Ok((term, _)) => {
                    cm.decode_body_lean = if dec.is_opt { term } else { format!("(some {term})") };
                }
                Err(d) => errors.push((m.file, d)),
            }
        } else {
            cm.total_dec = true;
            match (&cm.carrier, &m.shape) {
                (ModelCarrier::Empty, _) => {
                    cm.decode_body_lean = "none".into();
                }
                (ModelCarrier::Unit, _) => {
                    runtime.decode_unit.set(true);
                    cm.decode_body_lean =
                        format!("{namespace}.specDecodeUnit _v__anneal _cm__anneal");
                }
                (ModelCarrier::FieldlessEnum(vars), _) => {
                    let mut arms = Vec::new();
                    for (idx, (vname, _)) in vars.iter().enumerate() {
                        arms.push(format!(
                            "  | .enumVal _ {idx} => some {namespace}.Model_{}.{}",
                            cm.canon,
                            lean_field_ident(vname)
                        ));
                    }
                    arms.push("  | _ => none".into());
                    cm.decode_body_lean = format!("match _v__anneal with\n{}", arms.join("\n"));
                }
                (ModelCarrier::Abbrev(inner_ty), _) => {
                    match elem_decoder_expr(inner_ty, namespace, &snapshot, runtime) {
                        Ok(dec_fn) => {
                            cm.decode_body_lean = format!("{dec_fn} _v__anneal _cm__anneal");
                        }
                        Err(msg) => errors.push((
                            m.file,
                            Diagnostic::new("E_ANNEAL_UNSUPPORTED_TYPE", m.span, msg),
                        )),
                    }
                }
                (ModelCarrier::Struct(fields), _) => {
                    if fields.len() == 1 {
                        let (fname, fty) = &fields[0];
                        match elem_decoder_expr(fty, namespace, &snapshot, runtime) {
                            Ok(dec_fn) => {
                                cm.decode_body_lean = format!(
                                    "match {dec_fn} _v__anneal _cm__anneal with\n  \
                                     | some _f0__anneal => some {{ {} := _f0__anneal }}\n  \
                                     | none => none",
                                    lean_field_ident(fname)
                                );
                            }
                            Err(msg) => errors.push((
                                m.file,
                                Diagnostic::new("E_ANNEAL_UNSUPPORTED_TYPE", m.span, msg),
                            )),
                        }
                    } else {
                        let pats: Vec<String> =
                            (0..fields.len()).map(|i| format!("_v{i}__anneal")).collect();
                        let mut body = format!(
                            "some {{ {} }}",
                            fields
                                .iter()
                                .enumerate()
                                .map(|(i, (fnm, _))| format!(
                                    "{} := _m{i}__anneal",
                                    lean_field_ident(fnm)
                                ))
                                .collect::<Vec<_>>()
                                .join(", ")
                        );
                        for (i, (_, fty)) in fields.iter().enumerate().rev() {
                            match elem_decoder_expr(fty, namespace, &snapshot, runtime) {
                                Ok(dec_fn) => {
                                    body = format!(
                                        "(match {dec_fn} _v{i}__anneal _cm__anneal with\n    \
                                         | some _m{i}__anneal => {body}\n    \
                                         | none => none)"
                                    );
                                }
                                Err(msg) => errors.push((
                                    m.file,
                                    Diagnostic::new("E_ANNEAL_UNSUPPORTED_TYPE", m.span, msg),
                                )),
                            }
                        }
                        cm.decode_body_lean = format!(
                            "match _v__anneal with\n  | .tuple [{}] =>\n    {body}\n  | _ => none",
                            pats.join(", ")
                        );
                    }
                }
                (ModelCarrier::PayloadEnum(_), _) => {
                    errors.push((
                        m.file,
                        Diagnostic::new(
                            "E_ANNEAL_SPEC_SYNTAX",
                            m.span,
                            "payload enums require an explicit `decode(...)` or `decode_opt(...)` axis",
                        ),
                    ));
                }
            }
        }

        // 3. Invariant body (`inv_<canon>`).
        if !m.invariants.is_empty() {
            let self_ty = match &cm.carrier {
                ModelCarrier::Abbrev(t) => t.clone(),
                ModelCarrier::Unit => Ty::Unit,
                ModelCarrier::Empty => Ty::Never,
                _ => Ty::Adt { path: m.path.clone(), args: Vec::new() },
            };
            let mut names = BTreeMap::new();
            names.insert("self".to_string(), Binding::Value("_self__anneal".into(), self_ty));
            let env = Env {
                namespace,
                module: &m.module,
                crate_slug,
                models: &snapshot,
                helpers,
                names,
                uses: runtime,
                in_requires: false,
                in_old: false,
                in_neg_or_iff: false,
                mode_a: false,
                active_cm: "_cm__anneal",
            };
            let mut inv_parts = Vec::new();
            let mut inv_wds = Vec::new();
            let mut facts = Vec::new();
            for (inv_expr, _) in &m.invariants {
                match env.lower_prop_with_wd(inv_expr, Polarity::Positive, &mut facts) {
                    Ok((p, wd)) => {
                        inv_parts.push(p);
                        if wd != TRUE {
                            inv_wds.push(wd);
                        }
                    }
                    Err(d) => errors.push((m.file, d)),
                }
            }
            cm.inv_body_lean = conj_true_absorb(&inv_parts);
            let wd_all = conj_true_absorb(&inv_wds);
            if wd_all != TRUE {
                cm.inv_wd_lean = Some(wd_all);
            }
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    Ok(map)
}

impl<'a> Env<'a> {
    #[allow(clippy::too_many_arguments)]
    pub fn for_fn(
        f: &'a SpecFn,
        namespace: &'a str,
        crate_slug: Option<&'a str>,
        models: &'a BTreeMap<String, CheckedModel>,
        helpers: &'a BTreeMap<String, HelperSig>,
        uses: &'a Uses,
        active_cm: &'static str,
    ) -> Self {
        let names = f
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| (p.name.clone(), Binding::Arg(i, p.ty.clone())))
            .collect();
        Env {
            namespace,
            module: &f.module,
            crate_slug,
            models,
            helpers,
            names,
            uses,
            in_requires: false,
            in_old: false,
            in_neg_or_iff: false,
            mode_a: false,
            active_cm,
        }
    }

    pub fn for_helper(
        h: &'a PureFn,
        namespace: &'a str,
        crate_slug: Option<&'a str>,
        models: &'a BTreeMap<String, CheckedModel>,
        helpers: &'a BTreeMap<String, HelperSig>,
        uses: &'a Uses,
    ) -> Self {
        let names = h
            .params
            .iter()
            .map(|p| (p.name.clone(), Binding::HelperParam(lean_ident(&p.name), p.ty.clone())))
            .collect();
        Env {
            namespace,
            module: &h.module,
            crate_slug,
            models,
            helpers,
            names,
            uses,
            in_requires: false,
            in_old: false,
            in_neg_or_iff: true,
            mode_a: h.inline_exec,
            active_cm: "_cm__anneal",
        }
    }

    fn with_neg_or_iff(&self) -> Self {
        Env { names: self.names.clone(), in_neg_or_iff: true, ..*self }
    }

    fn record_ty_models(&self, ty: &Ty) {
        match ty {
            Ty::Adt { path, args } => {
                self.uses.models.borrow_mut().insert(path.clone());
                for a in args {
                    self.record_ty_models(a);
                }
            }
            Ty::Seq(i)
            | Ty::Option(i)
            | Ty::Array(i, _)
            | Ty::Slice(i)
            | Ty::Ref { inner: i, .. }
            | Ty::RawPtr { inner: i, .. } => self.record_ty_models(i),
            Ty::Result(ok, err) => {
                self.record_ty_models(ok);
                self.record_ty_models(err);
            }
            Ty::Tuple(ts) => {
                for t in ts {
                    self.record_ty_models(t);
                }
            }
            _ => {}
        }
    }

    fn ident(&self, name: &str, span: Span, math: bool) -> Result<Low, Diagnostic> {
        if name == "None" {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_TYPE_ANNOTATION_NEEDED",
                span,
                "cannot infer element type of bare `None` without an expected `Option<T>` context",
            ));
        }
        let Some(b) = self.names.get(name) else {
            // Rust requires `Enum::Variant` unless imported; suggest similar
            // bindings.
            let mut d = Diagnostic::new(
                "E_ANNEAL_SPEC_UNKNOWN_IDENT",
                span,
                format!("cannot find `{name}` in this specification"),
            );
            if let Some(s) = suggest(name, self.names.keys()) {
                d = d.help(format!("a binding with a similar name exists: `{s}`"));
            } else if self.in_requires && name == "ret" {
                d = d.help("the return value is only in scope inside `ensures(|ret| ...)`");
            }
            return Err(d);
        };
        let lift = |t: &Ty| if math && t.is_integer() { Ty::Math } else { t.clone() };
        match b {
            Binding::RawValParam(v) => Ok(Low::Term(v.clone(), Ty::Unit)),
            Binding::RawCmParam(c) => Ok(Low::Term(c.clone(), Ty::Unit)),
            Binding::HelperParam(lean, ty) => {
                self.record_ty_models(ty);
                Ok(match ty {
                    Ty::Bool => {
                        self.uses.set_undecidable(
                            span,
                            format!(
                                "`{name}` is a `bool` helper parameter, which lowers to a `Prop`"
                            ),
                        );
                        Low::Prop(lean.clone())
                    }
                    Ty::Unit => Low::Unit(lean.clone()),
                    Ty::Char => Low::Char(lean.clone()),
                    Ty::Int(_) | Ty::Math => Low::Int(lean.clone(), lift(ty)),
                    other => Low::Term(lean.clone(), other.clone()),
                })
            }
            Binding::Value(lean, ty) => {
                self.record_ty_models(ty);
                Ok(match ty {
                    Ty::Bool => Low::Prop(lean.clone()),
                    Ty::Unit => Low::Unit(lean.clone()),
                    Ty::Char => Low::Char(lean.clone()),
                    Ty::Int(_) | Ty::Math => Low::Int(lean.clone(), lift(ty)),
                    other => Low::Term(lean.clone(), other.clone()),
                })
            }
            Binding::Arg(i, ty) => {
                if self.in_old {
                    // `old(x)` on a non-reference scalar parameter is rejected
                    // (`E_ANNEAL_UNSUPPORTED_OLD`), whereas `old(r)` on `&mut`,
                    // `&`, or modeled ADTs evaluates at entry
                    // `_q__anneal.callerMem`.
                    if ty.is_scalar_v1() {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_UNSUPPORTED_OLD",
                            span,
                            format!(
                                "`old({name})` on by-value scalar `{}` is redundant: by-value \
                                 parameters already denote their entry value",
                                ty.describe()
                            ),
                        ));
                    }
                }
                self.uses.q.set(true);
                self.uses.arg.set(true);
                self.record_ty_models(ty);
                let term = format!("(specArg _q__anneal {i})");
                self.project_mir_val(term, ty, span, math)
            }
            Binding::Ret(ty) => {
                if self.in_old {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_OLD_IN_PRECONDITION",
                        span,
                        "`old(...)` cannot reference the return value",
                    ));
                }
                self.uses.out.set(true);
                self.record_ty_models(ty);
                let term = "_ret__anneal".to_string();
                self.project_mir_val(term, ty, span, math)
            }
            Binding::RawExpr(expr_lean, ty) => {
                if self.in_old {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_OLD_IN_PRECONDITION",
                        span,
                        "`old(...)` cannot reference the return value",
                    ));
                }
                self.uses.out.set(true);
                self.record_ty_models(ty);
                self.project_mir_val(expr_lean.clone(), ty, span, math)
            }
        }
    }

    fn project_mir_val(
        &self,
        term: String,
        ty: &Ty,
        span: Span,
        math: bool,
    ) -> Result<Low, Diagnostic> {
        let lift = |t: &Ty| if math && t.is_integer() { Ty::Math } else { t.clone() };
        Ok(match ty {
            Ty::Bool => {
                self.uses.val_bool.set(true);
                Low::Prop(format!("(specBool {term} = true)"))
            }
            Ty::Unit => Low::Unit(term),
            Ty::Int(_) | Ty::Math => {
                self.uses.val_int.set(true);
                Low::Int(format!("(specInt {term})"), lift(ty))
            }
            Ty::Never => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_UNSUPPORTED_TYPE",
                    span,
                    "`-> !` functions never return normally",
                ));
            }
            other => Low::RawVal { val_lean: term, ty: other.clone(), is_old: self.in_old },
        })
    }

    /// Hoists a constructive witness for `e@` (`View`), returning the lowered
    /// model value and pushing the `Option` step into `hoisted`.
    fn hoist_view(
        &self,
        inner: &Expr,
        view_span: Span,
        math: bool,
        facts: &mut Vec<String>,
        hoisted: &mut Vec<HoistedStep>,
        wd_out: &mut Vec<String>,
    ) -> Result<Low, Diagnostic> {
        let raw = self.lower_inner(inner, math, facts, hoisted, wd_out)?;
        match raw {
            // Idempotent `@` on an already-decoded model/primitive value
            // (`self@` inside `#[anneal::invariant]` or `x@` on a
            // `#[anneal::pure]` param).
            Low::Prop(_)
            | Low::Int(_, _)
            | Low::Unit(_)
            | Low::Char(_)
            | Low::Lit(_, _)
            | Low::UntypedIf(_, _) => Ok(raw),
            Low::Term(t, ty) => {
                let effective = match &ty {
                    Ty::Adt { path, .. } => match &self.models[path].carrier {
                        ModelCarrier::Abbrev(ab) => ab.clone(),
                        ModelCarrier::Unit => Ty::Unit,
                        ModelCarrier::Empty => Ty::Never,
                        _ => ty,
                    },
                    _ => ty,
                };
                Ok(match effective {
                    Ty::Bool => Low::Prop(format!("({t} = true)")),
                    Ty::Int(it) => Low::Int(t, if math { Ty::Math } else { Ty::Int(it) }),
                    Ty::Math => Low::Int(t, Ty::Math),
                    Ty::Unit => Low::Unit("()".into()),
                    other => Low::Term(t, other),
                })
            }
            Low::RawVal { val_lean, ty, is_old } => {
                let cm = if is_old || self.in_old || self.in_requires {
                    self.uses.q.set(true);
                    "_q__anneal.callerMem"
                } else {
                    self.active_cm
                };
                self.hoist_decode_from_val(
                    val_lean,
                    &ty,
                    cm,
                    is_old || self.in_old,
                    view_span,
                    math,
                    hoisted,
                )
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn hoist_decode_from_val(
        &self,
        val_lean: String,
        ty: &Ty,
        cm: &str,
        is_old: bool,
        span: Span,
        math: bool,
        hoisted: &mut Vec<HoistedStep>,
    ) -> Result<Low, Diagnostic> {
        match ty {
            Ty::Ref { inner, .. } => {
                // Multi-level references (`&&T`, `&mut &T`, `&mut &[T]`) MUST
                // disambiguate `(*r)@` vs `(**r)@` (`O-5`).
                if matches!(inner.as_ref(), Ty::Ref { .. }) {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_AMBIGUOUS_NESTED_REF_VIEW",
                        span,
                        format!(
                            "bare `@` on multi-level reference `{}` is ambiguous",
                            ty.describe()
                        ),
                    )
                    .help("write `(*r)@` for the outer reference target or `(**r)@` for the inner pointee"));
                }
                if let Ty::Slice(elem) = inner.as_ref() {
                    self.uses.decode_slice.set(true);
                    let elem_mir = mir_ty_expr(elem, self.namespace, self.models);
                    let elem_dec = elem_decoder_expr(elem, self.namespace, self.models, self.uses)
                        .map_err(|msg| Diagnostic::new("E_ANNEAL_UNSUPPORTED_TYPE", span, msg))?;
                    let wid = self.uses.fresh_id();
                    let binder = format!("_m{wid}__anneal");
                    let lean_ty =
                        model_lean_ty(&Ty::Seq(elem.clone()), self.namespace, self.models);
                    let opt_expr = format!(
                        "({}.specDecodeSlice ({elem_mir}) {elem_dec} {val_lean} {cm})",
                        self.namespace
                    );
                    hoisted.push(HoistedStep { binder: binder.clone(), lean_ty, opt_expr, is_old });
                    return Ok(Low::Term(binder, Ty::Seq(elem.clone())));
                }
                // 1-level thin reference `&S` / `&mut S`: dereference 1 level
                // via `specDerefV2`, then decode `S`.
                self.uses.deref_v2.set(true);
                let pointee_mir = mir_ty_expr(inner, self.namespace, self.models);
                let did = self.uses.fresh_id();
                let dbinder = format!("_d{did}__anneal");
                hoisted.push(HoistedStep {
                    binder: dbinder.clone(),
                    lean_ty: VAL.into(),
                    opt_expr: format!(
                        "({}.specDerefV2 {cm} ({pointee_mir}) {val_lean})",
                        self.namespace
                    ),
                    is_old,
                });
                match inner.as_ref() {
                    Ty::Bool => {
                        self.uses.val_bool.set(true);
                        Ok(Low::Prop(format!("(specBool {dbinder} = true)")))
                    }
                    Ty::Int(it) => {
                        self.uses.val_int.set(true);
                        Ok(Low::Int(
                            format!("(specInt {dbinder})"),
                            if math { Ty::Math } else { Ty::Int(*it) },
                        ))
                    }
                    Ty::Unit => Ok(Low::Unit(VAL_UNIT.into())),
                    other => {
                        self.hoist_decode_from_val(dbinder, other, cm, is_old, span, math, hoisted)
                    }
                }
            }
            Ty::Adt { path, .. } => {
                self.uses.models.borrow_mut().insert(path.clone());
                let m = &self.models[path];
                let wid = self.uses.fresh_id();
                let binder = format!("_m{wid}__anneal");
                let lean_ty = format!("{}.Model_{}", self.namespace, m.canon);
                let opt_expr = format!(
                    "(Trusted.Framework.ModelView.decodeAt {}.view_{} {val_lean} {cm})",
                    self.namespace, m.canon
                );
                hoisted.push(HoistedStep { binder: binder.clone(), lean_ty, opt_expr, is_old });
                Ok(match &m.carrier {
                    ModelCarrier::Abbrev(Ty::Bool) => Low::Prop(format!("({binder} = true)")),
                    ModelCarrier::Abbrev(Ty::Int(it)) => {
                        Low::Int(binder, if math { Ty::Math } else { Ty::Int(*it) })
                    }
                    ModelCarrier::Abbrev(Ty::Math) => Low::Int(binder, Ty::Math),
                    ModelCarrier::Abbrev(other) => Low::Term(binder, other.clone()),
                    ModelCarrier::Unit => Low::Term(binder, Ty::Unit),
                    _ => Low::Term(binder, ty.clone()),
                })
            }
            Ty::Array(elem, n) => {
                self.uses.decode_array.set(true);
                let elem_dec = elem_decoder_expr(elem, self.namespace, self.models, self.uses)
                    .map_err(|msg| Diagnostic::new("E_ANNEAL_UNSUPPORTED_TYPE", span, msg))?;
                let wid = self.uses.fresh_id();
                let binder = format!("_m{wid}__anneal");
                let lean_ty = model_lean_ty(&Ty::Seq(elem.clone()), self.namespace, self.models);
                let opt_expr =
                    format!("({}.specDecodeArray {elem_dec} {n} {val_lean} {cm})", self.namespace);
                hoisted.push(HoistedStep { binder: binder.clone(), lean_ty, opt_expr, is_old });
                Ok(Low::Term(binder, Ty::Seq(elem.clone())))
            }
            Ty::Option(_) | Ty::Tuple(_) => {
                let dec_fn = elem_decoder_expr(ty, self.namespace, self.models, self.uses)
                    .map_err(|msg| Diagnostic::new("E_ANNEAL_UNSUPPORTED_TYPE", span, msg))?;
                let wid = self.uses.fresh_id();
                let binder = format!("_m{wid}__anneal");
                let lean_ty = model_lean_ty(ty, self.namespace, self.models);
                let opt_expr = format!("({dec_fn} {val_lean} {cm})");
                hoisted.push(HoistedStep { binder: binder.clone(), lean_ty, opt_expr, is_old });
                Ok(Low::Term(binder, ty.clone()))
            }
            _ => Err(type_error(
                span,
                format!("`@` model view projection is not applicable to `{}`", ty.describe()),
            )),
        }
    }

    pub fn lower_prop(&self, e: &Expr, facts: &mut Vec<String>) -> Result<String, Diagnostic> {
        let pol = if self.in_requires { Polarity::Precondition } else { Polarity::Positive };
        let (p, wd) = self.lower_prop_with_wd(e, pol, facts)?;
        Ok(conj_true_absorb(&[wd, p]))
    }

    /// Lowers a `Prop`-typed expression under polarity `pol`, returning
    /// `(lowered_prop, wd_prop)` with `True`-absorption applied at every node.
    pub fn lower_prop_with_wd(
        &self,
        e: &Expr,
        pol: Polarity,
        facts: &mut Vec<String>,
    ) -> Result<(String, String), Diagnostic> {
        let mut e = e;
        while let ExprKind::Paren(inner) = &e.kind {
            e = inner;
        }
        match &e.kind {
            ExprKind::Paren(_) => unreachable!(),
            ExprKind::Unary(UnOp::Not, inner) => {
                let neg_env = self.with_neg_or_iff();
                let (sub_p, sub_wd) = neg_env.lower_prop_with_wd(inner, pol.flip(), facts)?;
                Ok((format!("(¬ {sub_p})"), sub_wd))
            }
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or | BinOp::Implies | BinOp::Iff), l, r) => {
                if *op == BinOp::Iff {
                    let iff_env = self.with_neg_or_iff();
                    // Check whether either side hoists witnesses; if neither
                    // does, preserve exact `(a ↔ b)` shape for scalar specs!
                    let mut hl = Vec::new();
                    let mut wl = Vec::new();
                    let mut hr = Vec::new();
                    let mut wr = Vec::new();
                    let lp = iff_env.lower_inner(l, false, facts, &mut hl, &mut wl)?;
                    let rp = iff_env.lower_inner(r, false, facts, &mut hr, &mut wr)?;
                    let Low::Prop(la) = lp else {
                        return Err(type_error(
                            l.span,
                            format!("expected `bool`, found {}", describe(&lp)),
                        ));
                    };
                    let Low::Prop(rb) = rp else {
                        return Err(type_error(
                            r.span,
                            format!("expected `bool`, found {}", describe(&rp)),
                        ));
                    };
                    if hl.is_empty() && hr.is_empty() {
                        let mut all_wd = wl;
                        all_wd.extend(wr);
                        return Ok((format!("({la} ↔ {rb})"), conj_true_absorb(&all_wd)));
                    }
                    let (fwd_l, wd1) = iff_env.lower_prop_with_wd(l, pol.flip(), facts)?;
                    let (fwd_r, wd2) = iff_env.lower_prop_with_wd(r, pol, facts)?;
                    let (bwd_r, _) = iff_env.lower_prop_with_wd(r, pol.flip(), facts)?;
                    let (bwd_l, _) = iff_env.lower_prop_with_wd(l, pol, facts)?;
                    return Ok((
                        format!("(({fwd_l} → {fwd_r}) ∧ ({bwd_r} → {bwd_l}))"),
                        conj_true_absorb(&[wd1, wd2]),
                    ));
                }
                let l_pol = if *op == BinOp::Implies { pol.flip() } else { pol };
                let lhs_env = Env {
                    names: self.names.clone(),
                    in_neg_or_iff: self.in_neg_or_iff || *op == BinOp::Implies,
                    ..*self
                };
                let (la, wd_l) = lhs_env.lower_prop_with_wd(l, l_pol, facts)?;
                let mark = facts.len();
                if matches!(op, BinOp::And | BinOp::Implies) {
                    self.collect_facts(l, facts);
                }
                let r_res = self.lower_prop_with_wd(r, pol, facts);
                facts.truncate(mark);
                let (rb, wd_r) = r_res?;
                let wd_guarded_r = match op {
                    BinOp::And | BinOp::Implies => imp_true_absorb(&la, &wd_r),
                    BinOp::Or => imp_true_absorb(&format!("(¬ {la})"), &wd_r),
                    _ => unreachable!(),
                };
                let sym = match op {
                    BinOp::And => "∧",
                    BinOp::Or => "∨",
                    BinOp::Implies => "→",
                    _ => unreachable!(),
                };
                Ok((format!("({la} {sym} {rb})"), conj_true_absorb(&[wd_l, wd_guarded_r])))
            }
            ExprKind::If { cond, then_br, else_br } => {
                let (c_prop, wd_c) =
                    self.with_neg_or_iff().lower_prop_with_wd(cond, Polarity::Positive, facts)?;
                let mark = facts.len();
                self.collect_facts_branch(cond, true, facts);
                let then_res = self.lower_prop_with_wd(then_br, pol, facts);
                facts.truncate(mark);
                let (t_prop, wd_t) = then_res?;
                let mark_e = facts.len();
                self.collect_facts_branch(cond, false, facts);
                let else_res = self.lower_prop_with_wd(else_br, pol, facts);
                facts.truncate(mark_e);
                let (e_prop, wd_e) = else_res?;
                let wd = conj_true_absorb(&[
                    wd_c,
                    imp_true_absorb(&c_prop, &wd_t),
                    imp_true_absorb(&format!("(¬ {c_prop})"), &wd_e),
                ]);
                Ok((format!("(({c_prop} → {t_prop}) ∧ (¬ {c_prop} → {e_prop}))"), wd))
            }
            ExprKind::Let { name, name_span, ty, val, body } => {
                self.lower_let_prop(name, *name_span, ty.as_ref(), val, body, pol, facts)
            }
            ExprKind::Quantifier { is_forall, binders, body } => {
                self.lower_quantifier_prop(*is_forall, binders, body, e.span, pol, facts)
            }
            _ => {
                let mut hoisted = Vec::new();
                let mut wd_out = Vec::new();
                match self.lower_inner(e, false, facts, &mut hoisted, &mut wd_out)? {
                    Low::Prop(p) => {
                        if !hoisted.is_empty() {
                            self.uses.set_undecidable(
                                e.span,
                                "memory/model view projections have no decidable truth value",
                            );
                        }
                        let wrapped = wrap_steps(p, &hoisted, pol);
                        let raw_wd = conj_true_absorb(&wd_out);
                        let closed_wd = if raw_wd == TRUE {
                            TRUE.into()
                        } else {
                            wrap_steps(raw_wd, &hoisted, Polarity::Negative)
                        };
                        Ok((wrapped, closed_wd))
                    }
                    other => Err(type_error(
                        e.span,
                        format!("expected `bool`, found {}", describe(&other)),
                    )),
                }
            }
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn lower_let_prop(
        &self,
        name: &str,
        name_span: Span,
        ty: Option<&Ty>,
        val: &Expr,
        body: &Expr,
        pol: Polarity,
        facts: &mut Vec<String>,
    ) -> Result<(String, String), Diagnostic> {
        if res_param(name) {
            return Err(Diagnostic::new(
                "E_ANNEAL_RESERVED_PARAM_NAME",
                name_span,
                format!("`{name}` cannot name a `let` binding"),
            ));
        }
        let known: BTreeSet<String> = self.models.keys().cloned().collect();
        let resolved_ann = match ty {
            Some(t) => Some(resolve_ty(t, self.module, self.crate_slug, &known, name_span)?),
            None => None,
        };
        let mut h_val = Vec::new();
        let mut wd_val = Vec::new();
        let val_env = self.with_neg_or_iff();
        let low_v = match &resolved_ann {
            Some(exp_ty) => {
                let (term, wds) = val_env.lower_typed_value_inner(val, exp_ty, &mut h_val)?;
                wd_val.extend(wds);
                match exp_ty {
                    Ty::Bool => Low::Prop(format!("({term} = true)")),
                    Ty::Int(_) | Ty::Math => Low::Int(term, exp_ty.clone()),
                    Ty::Unit => Low::Unit(term),
                    Ty::Char => Low::Char(term),
                    other => Low::Term(term, other.clone()),
                }
            }
            None => val_env.lower_inner(val, false, facts, &mut h_val, &mut wd_val)?,
        };
        let lean_b = lean_ident(name);
        let (let_rhs, bind_ty) = match low_v {
            Low::Prop(p) => (p, Ty::Bool),
            Low::Int(t, ity) => (t, ity),
            Low::Lit(lit, _) => (int_lit(lit), Ty::Math),
            Low::UntypedIf(t, _) => (t, Ty::Math),
            Low::Unit(u) => (u, Ty::Unit),
            Low::Char(c) => (c, Ty::Char),
            Low::Term(t, tty) => (t, tty),
            Low::RawVal { ty: rty, .. } => {
                return Err(type_error(
                    val.span,
                    format!("bind the model view `{}` with `@` in `let`", rty.describe()),
                ));
            }
        };
        let mut sub_names = self.names.clone();
        sub_names.insert(name.to_string(), Binding::Value(lean_b.clone(), bind_ty));
        let sub_env = Env { names: sub_names, ..*self };
        let (b_prop, b_wd) = sub_env.lower_prop_with_wd(body, pol, facts)?;
        let wrapped_body = format!("(let {lean_b} := {let_rhs}; {b_prop})");
        let wrapped_all = wrap_steps(wrapped_body, &h_val, pol);
        let wd_let_body =
            if b_wd == TRUE { TRUE.into() } else { format!("(let {lean_b} := {let_rhs}; {b_wd})") };
        let mut all_wd = wd_val;
        all_wd.push(wd_let_body);
        let wd_closed = {
            let raw_wd = conj_true_absorb(&all_wd);
            if raw_wd == TRUE {
                TRUE.into()
            } else {
                wrap_steps(raw_wd, &h_val, Polarity::Negative)
            }
        };
        Ok((wrapped_all, wd_closed))
    }

    #[inline(never)]
    fn lower_quantifier_prop(
        &self,
        is_forall: bool,
        binders: &[Param],
        body: &Expr,
        span: Span,
        pol: Polarity,
        facts: &mut Vec<String>,
    ) -> Result<(String, String), Diagnostic> {
        self.uses.set_undecidable(span, "quantifiers have no decidable truth value");
        let known: BTreeSet<String> = self.models.keys().cloned().collect();
        let mut sub_names = self.names.clone();
        let mut lean_binders = Vec::new();
        let mut dom_guards = Vec::new();
        for b in binders {
            if res_param(&b.name) {
                return Err(Diagnostic::new(
                    "E_ANNEAL_RESERVED_PARAM_NAME",
                    b.span,
                    format!("`{}` cannot name a quantifier binder", b.name),
                ));
            }
            let rty = resolve_ty(&b.ty, self.module, self.crate_slug, &known, b.span)?;
            self.record_ty_models(&rty);
            let lb = lean_ident(&b.name);
            let lty = if rty == Ty::Bool {
                "Prop".to_string()
            } else {
                model_lean_ty(&rty, self.namespace, self.models)
            };
            lean_binders.push(format!("({lb} : {lty})"));
            if let Ty::Int(it) = rty {
                let (lo, hi) = int_bounds_lean(it);
                dom_guards.push(format!("({lo} ≤ {lb} ∧ {lb} < {hi})"));
            } else if let Ty::Adt { path, .. } = &rty {
                let cm = &self.models[path];
                if cm.has_nontrivial_inv {
                    dom_guards.push(format!("({}.inv_{} {lb})", self.namespace, cm.canon));
                }
            }
            sub_names.insert(b.name.clone(), Binding::Value(lb, rty));
        }
        let sub_env = Env { names: sub_names, ..*self };
        let (b_prop, b_wd) = sub_env.lower_prop_with_wd(body, pol, facts)?;
        let dom = conj_true_absorb(&dom_guards);
        let b_joined = lean_binders.join(" ");
        let q_prop = if is_forall {
            format!("(∀ {b_joined}, {})", imp_true_absorb(&dom, &b_prop))
        } else if dom == TRUE {
            format!("(∃ {b_joined}, {b_prop})")
        } else {
            format!("(∃ {b_joined}, {dom} ∧ {b_prop})")
        };
        let q_wd = if b_wd == TRUE {
            TRUE.into()
        } else {
            format!("(∀ {b_joined}, {})", imp_true_absorb(&dom, &b_wd))
        };
        Ok((q_prop, q_wd))
    }

    /// Lowers an expression to a typed non-`Prop` value (used for Mode-A/B
    /// helpers, `let` initializers, struct/variant constructors, and custom
    /// `decode` closures).
    fn lower_typed_value(
        &self,
        e: &Expr,
        expected: &Ty,
    ) -> Result<(String, Vec<String>), Diagnostic> {
        let mut hoisted = Vec::new();
        let res = self.lower_typed_value_inner(e, expected, &mut hoisted)?;
        if !hoisted.is_empty() {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                e.span,
                "partial `@` / `*` dereference projections may only appear inside `bool` predicates",
            ));
        }
        Ok(res)
    }

    fn lower_typed_value_inner(
        &self,
        e: &Expr,
        expected: &Ty,
        hoisted: &mut Vec<HoistedStep>,
    ) -> Result<(String, Vec<String>), Diagnostic> {
        if *expected == Ty::Bool && !self.in_neg_or_iff {
            return self.with_neg_or_iff().lower_typed_value_inner(e, expected, hoisted);
        }
        if let ExprKind::Paren(inner) = &e.kind {
            return self.lower_typed_value_inner(inner, expected, hoisted);
        }
        if let ExprKind::Unreachable = &e.kind {
            if !self.mode_a {
                return Err(Diagnostic::new(
                    "E_ANNEAL_IMPURE_SPEC_EXPR",
                    e.span,
                    "`unreachable!` / `panic!` is only allowed in inline `#[anneal::pure]` functions",
                ));
            }
            let dummy = default_lean_value(expected, self.namespace, self.models);
            return Ok((dummy, vec![FALSE.to_string()]));
        }
        if let ExprKind::Assert { cond, body, .. } = &e.kind {
            let mut facts = Vec::new();
            let (c_prop, wd_c) = self.lower_prop_with_wd(cond, Polarity::Positive, &mut facts)?;
            let (b_val, mut wd_b) = self.lower_typed_value_inner(body, expected, hoisted)?;
            let mut wds = Vec::new();
            if wd_c != TRUE {
                wds.push(wd_c);
            }
            wds.push(c_prop.clone());
            let b_conj = conj_true_absorb(&wd_b);
            if b_conj != TRUE {
                wds.push(imp_true_absorb(&c_prop, &b_conj));
            }
            wd_b.clear();
            return Ok((b_val, wds));
        }
        if let ExprKind::Let { name, name_span, ty, val, body } = &e.kind {
            if res_param(name) {
                return Err(Diagnostic::new(
                    "E_ANNEAL_RESERVED_PARAM_NAME",
                    *name_span,
                    format!("`{name}` cannot name a `let` binding"),
                ));
            }
            let known: BTreeSet<String> = self.models.keys().cloned().collect();
            let mut wds = Vec::new();
            let val_env = self.with_neg_or_iff();
            let (let_rhs, bind_ty) = if let Some(ann) = ty {
                let rty = resolve_ty(ann, self.module, self.crate_slug, &known, *name_span)?;
                let (v_term, vwds) = val_env.lower_typed_value_inner(val, &rty, hoisted)?;
                wds.extend(vwds);
                (v_term, rty)
            } else {
                let mut facts = Vec::new();
                let low_v = val_env.lower_inner(val, false, &mut facts, hoisted, &mut wds)?;
                match low_v {
                    Low::Prop(p) => (p, Ty::Bool),
                    Low::Int(t, ity) => (t, ity),
                    Low::Lit(lit, _) => (int_lit(lit), Ty::Math),
                    Low::UntypedIf(t, _) => (t, Ty::Math),
                    Low::Unit(u) => (u, Ty::Unit),
                    Low::Char(c) => (c, Ty::Char),
                    Low::Term(t, tty) => (t, tty),
                    Low::RawVal { ty: rty, .. } => {
                        return Err(type_error(
                            val.span,
                            format!("cannot bind raw `{}` without `@`", rty.describe()),
                        ));
                    }
                }
            };
            let lean_b = lean_ident(name);
            let mut sub_names = self.names.clone();
            sub_names.insert(name.clone(), Binding::Value(lean_b.clone(), bind_ty));
            let sub_env = Env { names: sub_names, ..*self };
            let (b_term, bwds) = sub_env.lower_typed_value_inner(body, expected, hoisted)?;
            let b_wd = conj_true_absorb(&bwds);
            if b_wd != TRUE {
                wds.push(format!("(let {lean_b} := {let_rhs}; {b_wd})"));
            }
            return Ok((format!("(let {lean_b} := {let_rhs}; {b_term})"), wds));
        }
        if let ExprKind::If { cond, then_br, else_br } = &e.kind {
            if *expected == Ty::Bool {
                let mut facts = Vec::new();
                let (p, wd) = self.lower_prop_with_wd(e, Polarity::Positive, &mut facts)?;
                let wds = if wd == TRUE { Vec::new() } else { vec![wd] };
                return Ok((p, wds));
            }
            let mut wds = Vec::new();
            let c_bool = self.with_neg_or_iff().lower_computable_bool(cond, hoisted, &mut wds)?;
            let (t_val, twds) = self.lower_typed_value_inner(then_br, expected, hoisted)?;
            let (e_val, ewds) = self.lower_typed_value_inner(else_br, expected, hoisted)?;
            let twd = conj_true_absorb(&twds);
            let ewd = conj_true_absorb(&ewds);
            if twd != TRUE {
                wds.push(imp_true_absorb(&format!("({c_bool} = true)"), &twd));
            }
            if ewd != TRUE {
                wds.push(imp_true_absorb(&format!("({c_bool} = false)"), &ewd));
            }
            return Ok((format!("(cond {c_bool} {t_val} {e_val})"), wds));
        }
        if let (ExprKind::Ident(n), Ty::Option(_)) = (&e.kind, expected) {
            if n == "None" {
                return Ok(("none".into(), Vec::new()));
            }
        }
        if let (ExprKind::Path(segs), Ty::Option(_)) = (&e.kind, expected) {
            if segs.last().is_some_and(|s| s == "None") {
                return Ok(("none".into(), Vec::new()));
            }
        }
        let mut facts = Vec::new();
        let mut wds = Vec::new();
        let low = self.lower_inner(e, *expected == Ty::Math, &mut facts, hoisted, &mut wds)?;
        match (low, expected) {
            (Low::Prop(p), Ty::Bool) => Ok((p, wds)),
            (Low::Int(t, Ty::Int(a)), Ty::Int(b)) if a == *b => Ok((t, wds)),
            (Low::Int(t, _), Ty::Math) => Ok((t, wds)),
            (Low::Lit(v, s), Ty::Int(b)) => {
                check_range(v, *b, s)?;
                Ok((int_lit(v), wds))
            }
            (Low::Lit(v, _), Ty::Math) => Ok((int_lit(v), wds)),
            (Low::UntypedIf(t, leaves), Ty::Int(b)) => {
                for (v, s) in leaves {
                    check_range(v, *b, s)?;
                }
                Ok((t, wds))
            }
            (Low::UntypedIf(t, _), Ty::Math) => Ok((t, wds)),
            (Low::Unit(u), Ty::Unit) => Ok((u, wds)),
            (Low::Char(c), Ty::Char) => Ok((c, wds)),
            (Low::Term(t, got), exp) if &got == exp => Ok((t, wds)),
            (low, exp) => Err(type_error(
                e.span,
                format!("expected `{}`, found {}", exp.describe(), describe(&low)),
            )),
        }
    }

    /// Lowers a boolean condition to a computable `Bool` Lean term (`0`
    /// `Classical.choice`!) for value-returning `if c { t } else { e }`.
    fn lower_computable_bool(
        &self,
        e: &Expr,
        hoisted: &mut Vec<HoistedStep>,
        wds: &mut Vec<String>,
    ) -> Result<String, Diagnostic> {
        match &e.kind {
            ExprKind::Paren(inner) => self.lower_computable_bool(inner, hoisted, wds),
            ExprKind::Bool(b) => Ok(b.to_string()),
            ExprKind::Unary(UnOp::Not, inner) => {
                let sub = self.lower_computable_bool(inner, hoisted, wds)?;
                Ok(format!("(!{sub})"))
            }
            ExprKind::Binary(BinOp::And, l, r) => {
                let a = self.lower_computable_bool(l, hoisted, wds)?;
                let b = self.lower_computable_bool(r, hoisted, wds)?;
                Ok(format!("({a} && {b})"))
            }
            ExprKind::Binary(BinOp::Or, l, r) => {
                let a = self.lower_computable_bool(l, hoisted, wds)?;
                let b = self.lower_computable_bool(r, hoisted, wds)?;
                Ok(format!("({a} || {b})"))
            }
            ExprKind::Binary(op, l, r) if op.is_comparison() => {
                let mut facts = Vec::new();
                let (a, b) = self.lower_pair(l, r, false, &mut facts, hoisted, wds)?;
                match (a, b) {
                    (Low::Int(x, _), Low::Int(y, _)) => {
                        self.uses.int_cmp_bool.set(true);
                        let ns = self.namespace;
                        Ok(match op {
                            BinOp::Eq => format!("({ns}.specIntEq {x} {y})"),
                            BinOp::Ne => format!("(!({ns}.specIntEq {x} {y}))"),
                            BinOp::Lt => format!("({ns}.specIntLt {x} {y})"),
                            BinOp::Le => format!("({ns}.specIntLe {x} {y})"),
                            BinOp::Gt => format!("({ns}.specIntLt {y} {x})"),
                            _ => format!("({ns}.specIntLe {y} {x})"),
                        })
                    }
                    _ => Err(type_error(
                        e.span,
                        "value-branch `if` condition must compare integers or `bool`s",
                    )),
                }
            }
            ExprKind::Ident(name) => match self.names.get(name) {
                Some(Binding::Arg(i, Ty::Bool)) => {
                    self.uses.q.set(true);
                    self.uses.arg.set(true);
                    self.uses.val_bool.set(true);
                    Ok(format!("(specBool (specArg _q__anneal {i}))"))
                }
                _ => Err(type_error(
                    e.span,
                    "value-branch `if` condition must be a computable `bool` comparison",
                )),
            },
            _ => Err(type_error(
                e.span,
                "value-branch `if` condition must be a computable `bool` expression",
            )),
        }
    }

    /// Type-checks and lowers a `max_steps` expression to a non-negative `Nat`.
    pub fn lower_nat(&self, e: &Expr, facts: &mut Vec<String>) -> Result<String, Diagnostic> {
        match &e.kind {
            ExprKind::Int(v, suffix) => {
                let lit = IntLit::new(false, *v);
                if let Some(t) = suffix {
                    check_range(lit, *t, e.span)?;
                    if t.signed {
                        return Err(type_error(
                            e.span,
                            format!(
                                "`max_steps` requires a non-negative integer, found signed `{}`",
                                t.rust_name()
                            ),
                        )
                        .help("use an unsuffixed or unsigned integer literal"));
                    }
                }
                Ok(format!("({v} : Nat)"))
            }
            ExprKind::IntConst(t, c) => {
                let (lit, ty) = int_const(*t, *c);
                if ty.signed {
                    return Err(type_error(
                        e.span,
                        format!(
                            "`max_steps` requires a non-negative integer, found signed `{}::{}`",
                            t.rust_name(),
                            c.rust_name()
                        ),
                    )
                    .help("use an unsigned integer constant or literal"));
                }
                Ok(format!("({} : Nat)", lit.mag))
            }
            ExprKind::Ident(name) => {
                let Some(b) = self.names.get(name) else {
                    let mut d = Diagnostic::new(
                        "E_ANNEAL_SPEC_UNKNOWN_IDENT",
                        e.span,
                        format!("cannot find `{name}` in this specification"),
                    );
                    if let Some(s) = suggest(name, self.names.keys()) {
                        d = d.help(format!("a binding with a similar name exists: `{s}`"));
                    } else if name == "ret" {
                        d = d.help("the return value is only in scope inside `ensures(|ret| ...)`");
                    }
                    return Err(d);
                };
                match b {
                    Binding::Arg(i, Ty::Int(t)) if !t.signed => {
                        self.uses.q.set(true);
                        self.uses.arg.set(true);
                        self.uses.val_nat.set(true);
                        Ok(format!("(specNat (specArg _q__anneal {i}))"))
                    }
                    Binding::Arg(_, ty @ Ty::Int(_)) => Err(type_error(
                        e.span,
                        format!(
                            "`max_steps` requires a non-negative integer, but `{name}` has signed \
                             type `{}`",
                            ty.describe()
                        ),
                    )
                    .help("step bounds may only depend on unsigned integer parameters")),
                    Binding::Arg(_, ty)
                    | Binding::Ret(ty)
                    | Binding::HelperParam(_, ty)
                    | Binding::Value(_, ty)
                    | Binding::RawExpr(_, ty) => Err(type_error(
                        e.span,
                        format!(
                            "`max_steps` expects a non-negative integer, found `{}`",
                            ty.describe()
                        ),
                    )),
                    Binding::RawValParam(_) | Binding::RawCmParam(_) => {
                        Err(type_error(e.span, "`max_steps` expects a non-negative integer"))
                    }
                }
            }
            ExprKind::Paren(inner) | ExprKind::Math(inner) => self.lower_nat(inner, facts),
            ExprKind::If { cond, then_br, else_br } => {
                let outer_undec = self.uses.undecidable.take();
                let cond_res = self.lower_prop_with_wd(cond, Polarity::Positive, facts);
                let cond_undec = self.uses.undecidable.take();
                *self.uses.undecidable.borrow_mut() = outer_undec;
                let (c_prop, wd_c) = cond_res?;
                if wd_c != TRUE {
                    return Err(type_error(
                        cond.span,
                        "partial operations in `max_steps` `if` conditions are not supported",
                    ));
                }
                require_decidable_reason(cond_undec.as_ref())?;
                let mut then_facts = facts.clone();
                self.collect_facts_branch(cond, true, &mut then_facts);
                let mut else_facts = facts.clone();
                self.collect_facts_branch(cond, false, &mut else_facts);
                let a = self.lower_nat(then_br, &mut then_facts)?;
                let b = self.lower_nat(else_br, &mut else_facts)?;
                Ok(format!("(if {c_prop} then {a} else {b})"))
            }
            ExprKind::Old(_) => Err(Diagnostic::new(
                "E_ANNEAL_OLD_IN_PRECONDITION",
                e.span,
                "`old(...)` is meaningless in `max_steps`, which is already evaluated in the \
                 entry state",
            )),
            ExprKind::Bool(_) => Err(type_error(
                e.span,
                "expected a non-negative integer for `max_steps`, found `bool`",
            )),
            ExprKind::Unit => Err(type_error(
                e.span,
                "expected a non-negative integer for `max_steps`, found `()`",
            )),
            ExprKind::Unary(UnOp::Neg, _) => Err(type_error(
                e.span,
                "unary `-` is not allowed in `max_steps`: step bounds must be non-negative",
            )),
            ExprKind::Unary(UnOp::Not, _) => {
                let mut h = Vec::new();
                let mut w = Vec::new();
                let _ = self.lower_inner(e, false, facts, &mut h, &mut w)?;
                Err(type_error(
                    e.span,
                    "expected a non-negative integer for `max_steps`, found `bool`",
                ))
            }
            ExprKind::Binary(op, l, r) => match op {
                BinOp::Add | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                    let a = self.lower_nat(l, facts)?;
                    let b = self.lower_nat(r, facts)?;
                    if matches!(op, BinOp::Div | BinOp::Rem) {
                        let guarded = is_nonzero_nat_lit(r) || {
                            let mut scratch = Vec::new();
                            let mut h = Vec::new();
                            let mut w = Vec::new();
                            matches!(
                                self.lower_inner(r, true, &mut scratch, &mut h, &mut w),
                                Ok(Low::Int(t, _)) if facts.contains(&t)
                            )
                        };
                        if !guarded {
                            return Err(Diagnostic::new(
                                "E_ANNEAL_UNGUARDED_SPEC_DIV",
                                r.span,
                                format!("the divisor of `{}` may be zero", op.rust()),
                            )
                            .help("guard it in `requires`, e.g. `requires(d != 0usize)`"));
                        }
                    }
                    Ok(match op {
                        BinOp::Add => format!("({a} + {b})"),
                        BinOp::Mul => format!("({a} * {b})"),
                        BinOp::Div => format!("(Nat.div {a} {b})"),
                        _ => format!("(Nat.mod {a} {b})"),
                    })
                }
                BinOp::Sub => {
                    let _ = self.lower_nat(l, facts)?;
                    let _ = self.lower_nat(r, facts)?;
                    Err(type_error(
                        e.span,
                        "subtraction `-` is not allowed in `max_steps`: step bounds must be \
                         syntactically non-negative",
                    )
                    .help("rewrite the bound using `+`, `*`, `/`, and `%` over non-negative terms"))
                }
                _ => {
                    let mut h = Vec::new();
                    let mut w = Vec::new();
                    let _ = self.binary(*op, l, r, e.span, false, facts, &mut h, &mut w)?;
                    Err(type_error(e.span, "expected a non-negative integer for `max_steps`"))
                }
            },
            ExprKind::Call(name, args) => {
                let mut h = Vec::new();
                let mut w = Vec::new();
                match self.call(name, args, e.span, false, facts, &mut h, &mut w)? {
                    Low::Int(term, Ty::Int(t)) if !t.signed => Ok(format!("(Int.toNat {term})")),
                    Low::Int(_, Ty::Int(t)) => Err(type_error(
                        e.span,
                        format!(
                            "`max_steps` requires a non-negative integer, but `{name}` returns signed \
                             `{}`",
                            t.rust_name()
                        ),
                    )),
                    other => Err(type_error(
                        e.span,
                        format!(
                            "`max_steps` expects a non-negative integer, found {}",
                            describe(&other)
                        ),
                    )),
                }
            }
            _ => Err(type_error(e.span, "unsupported expression in `max_steps`")),
        }
    }

    fn lower_inner(
        &self,
        e: &Expr,
        math: bool,
        facts: &mut Vec<String>,
        hoisted: &mut Vec<HoistedStep>,
        wd_out: &mut Vec<String>,
    ) -> Result<Low, Diagnostic> {
        let mut e = e;
        while let ExprKind::Paren(inner) = &e.kind {
            e = inner;
        }
        match &e.kind {
            ExprKind::Paren(_) => unreachable!(),
            ExprKind::Bool(b) => Ok(Low::Prop((if *b { TRUE } else { FALSE }).into())),
            ExprKind::Unit => Ok(Low::Unit(VAL_UNIT.into())),
            ExprKind::Char(c) => Ok(Low::Char(format!("(Char.ofNat {})", *c as u32))),
            ExprKind::Int(v, suffix) => {
                let lit = IntLit::new(false, *v);
                match suffix {
                    Some(t) => {
                        check_range(lit, *t, e.span)?;
                        Ok(Low::Int(int_lit(lit), if math { Ty::Math } else { Ty::Int(*t) }))
                    }
                    None => Ok(Low::Lit(lit, e.span)),
                }
            }
            ExprKind::IntConst(t, c) => {
                let (lit, ty) = int_const(*t, *c);
                Ok(Low::Int(int_lit(lit), if math { Ty::Math } else { Ty::Int(ty) }))
            }
            ExprKind::Ident(name) => self.ident(name, e.span, math),
            ExprKind::Math(inner) => {
                let low = self.lower_inner(inner, true, facts, hoisted, wd_out)?;
                Ok(match low {
                    Low::Lit(v, _) => Low::Int(int_lit(v), Ty::Math),
                    Low::Int(t, _) | Low::UntypedIf(t, _) => Low::Int(t, Ty::Math),
                    other => other,
                })
            }
            ExprKind::Old(inner) => {
                if self.in_requires {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_OLD_IN_PRECONDITION",
                        e.span,
                        "`old(...)` is meaningless in a precondition, which is already evaluated \
                         in the entry state",
                    ));
                }
                let old_env = Env { names: self.names.clone(), in_old: true, ..*self };
                old_env.lower_inner(inner, math, facts, hoisted, wd_out)
            }
            ExprKind::View(inner) => self.hoist_view(inner, e.span, math, facts, hoisted, wd_out),
            ExprKind::Unary(op, inner) => {
                self.lower_unary(*op, inner, e.span, math, facts, hoisted, wd_out)
            }
            ExprKind::Cast(inner, dst_ty) => {
                self.lower_cast(inner, dst_ty, e.span, math, facts, hoisted, wd_out)
            }
            ExprKind::Tuple(elems) => self.lower_tuple(elems, math, facts, hoisted, wd_out),
            ExprKind::Path(segs) => self.lower_path(segs, e.span),
            ExprKind::PathCall(segs, args) => {
                self.lower_path_call(segs, args, e.span, math, facts, hoisted, wd_out)
            }
            ExprKind::StructLit { path, fields } => {
                self.lower_struct_lit(path, fields, e.span, hoisted, wd_out)
            }
            ExprKind::Field(recv, field) => {
                self.lower_field(recv, field, e.span, math, facts, hoisted, wd_out)
            }
            ExprKind::MethodCall { recv, method, args, method_span } => {
                self.lower_method(recv, method, args, *method_span, e.span, math, facts, hoisted, wd_out)
            }
            ExprKind::Index(recv, idx) => {
                self.lower_index(recv, idx, e.span, math, facts, hoisted, wd_out)
            }
            ExprKind::Subslice(recv, lo, hi) => {
                self.lower_subslice(recv, lo, hi, e.span, facts, hoisted, wd_out)
            }
            ExprKind::Match { scrutinee, arms } => {
                self.lower_match(scrutinee, arms, e.span, math, facts, hoisted, wd_out)
            }
            ExprKind::If { cond, then_br, else_br } => {
                self.lower_if(cond, then_br, else_br, math, facts, hoisted, wd_out)
            }
            ExprKind::Let { .. } | ExprKind::Quantifier { .. } => {
                let (p, wd) = self.lower_prop_with_wd(e, Polarity::Positive, facts)?;
                if wd != TRUE {
                    wd_out.push(wd);
                }
                Ok(Low::Prop(p))
            }
            ExprKind::Binary(op, l, r) => {
                self.binary(*op, l, r, e.span, math, facts, hoisted, wd_out)
            }
            ExprKind::Call(name, args) => {
                self.call(name, args, e.span, math, facts, hoisted, wd_out)
            }
            ExprKind::Assert { .. } | ExprKind::Unreachable => Err(Diagnostic::new(
                "E_ANNEAL_IMPURE_SPEC_EXPR",
                e.span,
                "assertions and `unreachable!` are only allowed at statement/arm level in Mode-A `#[anneal::pure]`",
            )),
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn lower_unary(
        &self,
        op: UnOp,
        inner: &Expr,
        span: Span,
        math: bool,
        facts: &mut Vec<String>,
        hoisted: &mut Vec<HoistedStep>,
        wd_out: &mut Vec<String>,
    ) -> Result<Low, Diagnostic> {
        match op {
            UnOp::Deref => {
                let sub = self.lower_inner(inner, math, facts, hoisted, wd_out)?;
                match sub {
                    Low::RawVal {
                        val_lean,
                        ty: Ty::Ref { inner: pt, .. } | Ty::RawPtr { inner: pt, .. },
                        is_old,
                    } => {
                        if matches!(pt.as_ref(), Ty::Slice(_)) {
                            return Err(type_error(
                                span,
                                format!(
                                    "cannot dereference unsized slice `{}` by value; write `s@`",
                                    pt.describe()
                                ),
                            ));
                        }
                        self.uses.deref_v2.set(true);
                        let cm = if is_old || self.in_old || self.in_requires {
                            self.uses.q.set(true);
                            "_q__anneal.callerMem"
                        } else {
                            self.active_cm
                        };
                        let pt_mir = mir_ty_expr(&pt, self.namespace, self.models);
                        let did = self.uses.fresh_id();
                        let dbinder = format!("_d{did}__anneal");
                        hoisted.push(HoistedStep {
                            binder: dbinder.clone(),
                            lean_ty: VAL.into(),
                            opt_expr: format!(
                                "({}.specDerefV2 {cm} ({pt_mir}) {val_lean})",
                                self.namespace
                            ),
                            is_old: is_old || self.in_old,
                        });
                        self.project_mir_val(dbinder, &pt, span, math)
                    }
                    other => Err(type_error(
                        inner.span,
                        format!("cannot dereference {}", describe(&other)),
                    )),
                }
            }
            UnOp::Not => {
                let sub =
                    self.with_neg_or_iff().lower_inner(inner, math, facts, hoisted, wd_out)?;
                match sub {
                    Low::Prop(p) => Ok(Low::Prop(format!("(¬ {p})"))),
                    Low::Int(x, Ty::Int(t)) => {
                        let term = if t.signed {
                            format!("({INT_NOT} {x})")
                        } else {
                            format!("(({} : Int) - 1 - {x})", modulus(t))
                        };
                        Ok(Low::Int(term, if math { Ty::Math } else { Ty::Int(t) }))
                    }
                    other => Err(type_error(
                        inner.span,
                        format!(
                            "`!` expects `bool` or a fixed-width integer, found {}",
                            describe(&other)
                        ),
                    )),
                }
            }
            UnOp::Neg => {
                if let ExprKind::Int(mag, Some(t)) = inner.kind {
                    if !t.signed {
                        return Err(if math {
                            type_error(
                                span,
                                format!("cannot apply unary `-` to unsigned `{}`", t.rust_name()),
                            )
                        } else {
                            ambiguous_arith(span, "-", &Ty::Int(t))
                        });
                    }
                    let lit = IntLit::new(true, mag);
                    check_range(lit, t, span)?;
                    return Ok(Low::Int(int_lit(lit), if math { Ty::Math } else { Ty::Int(t) }));
                }
                let low = self.lower_inner(inner, math, facts, hoisted, wd_out)?;
                match low {
                    Low::Lit(v, s) => Ok(Low::Lit(v.negate(), s)),
                    Low::UntypedIf(t, leaves) => Ok(Low::UntypedIf(
                        format!("({INT_NEG} {t})"),
                        leaves.into_iter().map(|(v, s)| (v.negate(), s)).collect(),
                    )),
                    Low::Int(t, Ty::Math) => Ok(Low::Int(format!("({INT_NEG} {t})"), Ty::Math)),
                    Low::Int(t, Ty::Int(it)) if self.mode_a && it.signed => {
                        let neg_t = format!("({INT_NEG} {t})");
                        let (lo, hi) = int_bounds_lean(it);
                        wd_out.push(format!("({lo} ≤ {neg_t} ∧ {neg_t} < {hi})"));
                        Ok(Low::Int(neg_t, Ty::Int(it)))
                    }
                    Low::Int(_, ty) => Err(ambiguous_arith(span, "-", &ty)),
                    other => Err(type_error(
                        inner.span,
                        format!("`-` expects an integer, found {}", describe(&other)),
                    )),
                }
            }
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn lower_cast(
        &self,
        inner: &Expr,
        dst_ty: &Ty,
        span: Span,
        math: bool,
        facts: &mut Vec<String>,
        hoisted: &mut Vec<HoistedStep>,
        wd_out: &mut Vec<String>,
    ) -> Result<Low, Diagnostic> {
        let sub = self.lower_inner(inner, false, facts, hoisted, wd_out)?;
        let src_int = match sub {
            Low::Int(t, _) | Low::UntypedIf(t, _) => t,
            Low::Lit(lit, _) => int_lit(lit),
            Low::Prop(p) => {
                return Err(type_error(
                    inner.span,
                    format!("use `if {p} {{ 1 }} else {{ 0 }}` to cast `bool` in specifications"),
                ));
            }
            other => {
                return Err(type_error(
                    inner.span,
                    format!("cannot cast {} to `{}`", describe(&other), dst_ty.describe()),
                ));
            }
        };
        match dst_ty {
            Ty::Math => Ok(Low::Int(src_int, Ty::Math)),
            Ty::Int(it) => {
                let term = if it.signed {
                    format!("({BV_TO_INT} ({BV_OF_INT} {} {src_int}))", it.bits)
                } else {
                    format!("(Int.ofNat ({BV_OF_INT} {} {src_int}).toNat)", it.bits)
                };
                Ok(Low::Int(term, if math { Ty::Math } else { Ty::Int(*it) }))
            }
            _ => Err(type_error(span, format!("unsupported cast target `{}`", dst_ty.describe()))),
        }
    }

    #[inline(never)]
    fn lower_tuple(
        &self,
        elems: &[Expr],
        math: bool,
        facts: &mut Vec<String>,
        hoisted: &mut Vec<HoistedStep>,
        wd_out: &mut Vec<String>,
    ) -> Result<Low, Diagnostic> {
        let mut terms = Vec::with_capacity(elems.len());
        let mut tys = Vec::with_capacity(elems.len());
        for el in elems {
            let low = self.lower_inner(el, math, facts, hoisted, wd_out)?;
            let (t, ty) = low_to_value_term(low, el.span)?;
            terms.push(t);
            tys.push(ty);
        }
        let mut it = terms.iter().rev();
        let last = it.next().unwrap().clone();
        let prod_lean = it.fold(last, |acc, item| format!("({item}, {acc})"));
        Ok(Low::Term(prod_lean, Ty::Tuple(tys)))
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_if(
        &self,
        c: &Expr,
        t: &Expr,
        f: &Expr,
        math: bool,
        facts: &mut Vec<String>,
        hoisted: &mut Vec<HoistedStep>,
        wd_out: &mut Vec<String>,
    ) -> Result<Low, Diagnostic> {
        let outer_undec = self.uses.undecidable.take();
        let cond_res = self.with_neg_or_iff().lower_prop_with_wd(c, Polarity::Positive, facts);
        let cond_undec = self.uses.undecidable.take();
        let (c_prop, wd_c) = match cond_res {
            Ok(v) => v,
            Err(d) => {
                *self.uses.undecidable.borrow_mut() = outer_undec;
                return Err(d);
            }
        };
        let mut then_facts = facts.clone();
        self.collect_facts_branch(c, true, &mut then_facts);
        let mut else_facts = facts.clone();
        self.collect_facts_branch(c, false, &mut else_facts);
        let mut wd_t = Vec::new();
        let a_res = self.lower_inner(t, math, &mut then_facts, hoisted, &mut wd_t);
        let t_undec = self.uses.undecidable.take();
        let a = match a_res {
            Ok(v) => v,
            Err(d) => {
                *self.uses.undecidable.borrow_mut() = outer_undec;
                return Err(d);
            }
        };
        let mut wd_e = Vec::new();
        let b_res = self.lower_inner(f, math, &mut else_facts, hoisted, &mut wd_e);
        let f_undec = self.uses.undecidable.take();
        *self.uses.undecidable.borrow_mut() = outer_undec;
        let b = b_res?;
        if wd_c != TRUE {
            wd_out.push(wd_c);
        }
        let wt = conj_true_absorb(&wd_t);
        if wt != TRUE {
            wd_out.push(imp_true_absorb(&c_prop, &wt));
        }
        let we = conj_true_absorb(&wd_e);
        if we != TRUE {
            wd_out.push(imp_true_absorb(&format!("(¬ {c_prop})"), &we));
        }
        let ite = |x: &str, y: &str| format!("(if {c_prop} then {x} else {y})");
        let (a, b) = match (a, b) {
            (Low::Prop(x), Low::Prop(y)) => {
                if let Some((s, r)) = cond_undec.or(t_undec).or(f_undec) {
                    self.uses.set_undecidable(s, r);
                }
                return Ok(Low::Prop(format!("(({c_prop} → {x}) ∧ (¬ {c_prop} → {y}))")));
            }
            (x, y) if is_untyped(&x) && is_untyped(&y) => {
                require_decidable_reason(cond_undec.as_ref())?;
                let (xt, mut leaves) = untyped_parts(x);
                let (yt, more) = untyped_parts(y);
                leaves.extend(more);
                return Ok(if math {
                    Low::Int(ite(&xt, &yt), Ty::Math)
                } else {
                    Low::UntypedIf(ite(&xt, &yt), leaves)
                });
            }
            (x, Low::Int(yt, ty)) if is_untyped(&x) => {
                let sx = settle(x, &ty)?;
                (sx, Low::Int(yt, ty))
            }
            (Low::Int(xt, ty), y) if is_untyped(&y) => {
                let sy = settle(y, &ty)?;
                (Low::Int(xt, ty), sy)
            }
            pair => pair,
        };
        match (a, b) {
            (Low::Int(x, tx), Low::Int(y, ty)) => {
                if tx != ty {
                    return Err(type_error(
                        f.span,
                        format!(
                            "`if` and `else` have mismatched types `{}` and `{}`",
                            tx.describe(),
                            ty.describe()
                        ),
                    )
                    .help("give both branches one type, e.g. by wrapping both in `math(..)`"));
                }
                require_decidable_reason(cond_undec.as_ref())?;
                Ok(Low::Int(ite(&x, &y), tx))
            }
            (Low::Unit(x), Low::Unit(y)) => {
                require_decidable_reason(cond_undec.as_ref())?;
                Ok(Low::Unit(ite(&x, &y)))
            }
            (Low::Char(x), Low::Char(y)) => {
                require_decidable_reason(cond_undec.as_ref())?;
                Ok(Low::Char(ite(&x, &y)))
            }
            (Low::Term(x, tx), Low::Term(y, ty)) if tx == ty => {
                require_decidable_reason(cond_undec.as_ref())?;
                Ok(Low::Term(ite(&x, &y), tx))
            }
            (a, b) => Err(type_error(
                f.span,
                format!(
                    "`if` and `else` have incompatible types: {} and {}",
                    describe(&a),
                    describe(&b)
                ),
            )),
        }
    }

    fn lower_path(&self, segs: &[String], span: Span) -> Result<Low, Diagnostic> {
        if segs.len() >= 2 {
            let type_part = segs[..segs.len() - 1].join("::");
            let variant = &segs[segs.len() - 1];
            let known: BTreeSet<String> = self.models.keys().cloned().collect();
            let resolved = if type_part == "Self" {
                self.names.get("self").and_then(|b| match b {
                    Binding::Value(_, Ty::Adt { path, .. })
                    | Binding::Arg(_, Ty::Adt { path, .. }) => Some(path.clone()),
                    Binding::Arg(_, Ty::Ref { inner, .. }) => match inner.as_ref() {
                        Ty::Adt { path, .. } => Some(path.clone()),
                        _ => None,
                    },
                    _ => None,
                })
            } else {
                resolve_known_path(&type_part, self.module, self.crate_slug, &known)
            };
            if let Some(mpath) = resolved {
                let m = &self.models[&mpath];
                if let ModelCarrier::FieldlessEnum(vars) = &m.carrier {
                    if vars.iter().any(|(vn, _)| vn == variant) {
                        self.uses.models.borrow_mut().insert(mpath.clone());
                        return Ok(Low::Term(
                            format!(
                                "{}.Model_{}.{}",
                                self.namespace,
                                m.canon,
                                lean_field_ident(variant)
                            ),
                            Ty::Adt { path: mpath, args: Vec::new() },
                        ));
                    }
                }
            }
        }
        Err(Diagnostic::new(
            "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
            span,
            format!("unsupported or unknown path `{}` in specification", segs.join("::")),
        )
        .help("the only paths a specification may name are modeled variants, `#[anneal::pure]` helpers, and integer constants `T::MIN`, `T::MAX`, and `T::BITS`"))
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_path_call(
        &self,
        segs: &[String],
        args: &[Expr],
        span: Span,
        math: bool,
        facts: &mut Vec<String>,
        hoisted: &mut Vec<HoistedStep>,
        wd_out: &mut Vec<String>,
    ) -> Result<Low, Diagnostic> {
        let joined = segs.join("::");
        if matches!(joined.as_str(), "Option::Some" | "core::option::Option::Some") {
            return self.call("Some", args, span, math, facts, hoisted, wd_out);
        }
        // Qualified `#[anneal::pure]` helper call (`m::helper(...)` or
        // `Type::helper(...)`).
        let known_helpers: BTreeSet<String> = self.helpers.keys().cloned().collect();
        if let Some(hkey) =
            resolve_known_path(&joined, self.module, self.crate_slug, &known_helpers)
        {
            return self.call(&hkey, args, span, math, facts, hoisted, wd_out);
        }
        Err(Diagnostic::new(
            "E_ANNEAL_SPEC_UNKNOWN_FN",
            span,
            format!("unknown path call `{joined}`"),
        ))
    }

    fn lower_struct_lit(
        &self,
        path: &[String],
        fields: &[(String, Expr, Span)],
        span: Span,
        hoisted: &mut Vec<HoistedStep>,
        wd_out: &mut Vec<String>,
    ) -> Result<Low, Diagnostic> {
        let raw_p = path.join("::");
        let known: BTreeSet<String> = self.models.keys().cloned().collect();
        let resolved = if raw_p == "Self" {
            self.names.get("self").and_then(|b| match b {
                Binding::Value(_, Ty::Adt { path, .. }) => Some(path.clone()),
                _ => None,
            })
        } else {
            resolve_known_path(&raw_p, self.module, self.crate_slug, &known)
        };
        let Some(mpath) = resolved else {
            return Err(Diagnostic::new(
                "E_ANNEAL_UNSUPPORTED_TYPE",
                span,
                format!("`{raw_p}` is not a `#[anneal::model]` struct"),
            ));
        };
        self.uses.models.borrow_mut().insert(mpath.clone());
        let m = &self.models[&mpath];
        let ModelCarrier::Struct(expected_fields) = &m.carrier else {
            return Err(type_error(span, format!("`{raw_p}` does not have named model fields")));
        };
        if fields.len() != expected_fields.len() {
            return Err(type_error(
                span,
                format!(
                    "`{raw_p}` has {} field(s), but {} were provided",
                    expected_fields.len(),
                    fields.len()
                ),
            ));
        }
        let mut by_name: BTreeMap<&str, (&Expr, Span)> = BTreeMap::new();
        for (fnm, fexpr, fspan) in fields {
            if by_name.insert(fnm.as_str(), (fexpr, *fspan)).is_some() {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    *fspan,
                    format!("duplicate field `{fnm}` in `{raw_p}` literal"),
                ));
            }
        }
        let mut assignments = Vec::with_capacity(expected_fields.len());
        for (ef_name, ef_ty) in expected_fields {
            let Some((fexpr, _)) = by_name.get(ef_name.as_str()) else {
                return Err(type_error(
                    span,
                    format!("missing field `{ef_name}` in `{raw_p}` literal"),
                ));
            };
            let (val_lean, fwds) = self.lower_typed_value_inner(fexpr, ef_ty, hoisted)?;
            wd_out.extend(fwds);
            assignments.push(format!("{} := {val_lean}", lean_field_ident(ef_name)));
        }
        Ok(Low::Term(
            format!("({{ {} }} : {}.Model_{})", assignments.join(", "), self.namespace, m.canon),
            Ty::Adt { path: mpath, args: Vec::new() },
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_field(
        &self,
        recv: &Expr,
        field: &str,
        span: Span,
        math: bool,
        facts: &mut Vec<String>,
        hoisted: &mut Vec<HoistedStep>,
        wd_out: &mut Vec<String>,
    ) -> Result<Low, Diagnostic> {
        let low = self.lower_inner(recv, false, facts, hoisted, wd_out)?;
        match low {
            Low::Term(t, Ty::Adt { path, .. }) => {
                let m = &self.models[&path];
                let ModelCarrier::Struct(fs) = &m.carrier else {
                    return Err(type_error(span, format!("`{path}` has no field `{field}`")));
                };
                let target_name = if field.chars().all(|c| c.is_ascii_digit()) {
                    format!("f{field}")
                } else {
                    field.to_string()
                };
                let Some((_, fty)) = fs.iter().find(|(n, _)| n == &target_name || n == field)
                else {
                    return Err(type_error(span, format!("unknown field `{field}` on `{path}`")));
                };
                let actual_field =
                    fs.iter().find(|(n, _)| n == &target_name || n == field).unwrap().0.as_str();
                let proj = format!("({t}.{})", lean_field_ident(actual_field));
                Ok(term_to_low(proj, fty, math))
            }
            Low::Term(t, Ty::Tuple(ts)) => {
                let Ok(idx) = field.parse::<usize>() else {
                    return Err(type_error(span, format!("invalid tuple index `.{field}`")));
                };
                if idx >= ts.len() {
                    return Err(type_error(
                        span,
                        format!(
                            "tuple index `.{idx}` out of bounds for `{}`",
                            Ty::Tuple(ts).describe()
                        ),
                    ));
                }
                let mut cur = t;
                for _ in 0..idx {
                    cur = format!("{cur}.2");
                }
                if idx + 1 < ts.len() {
                    cur = format!("{cur}.1");
                }
                Ok(term_to_low(format!("({cur})"), &ts[idx], math))
            }
            Low::RawVal { val_lean, ty: Ty::Tuple(ts), is_old } => {
                let Ok(idx) = field.parse::<usize>() else {
                    return Err(type_error(span, format!("invalid tuple index `.{field}`")));
                };
                if idx >= ts.len() {
                    return Err(type_error(
                        span,
                        format!(
                            "tuple index `.{idx}` out of bounds for `{}`",
                            Ty::Tuple(ts).describe()
                        ),
                    ));
                }
                self.uses.tuple_elem.set(true);
                let elem_val = format!("({}.specTupleElem {val_lean} {idx})", self.namespace);
                let env_proj =
                    Env { names: self.names.clone(), in_old: is_old || self.in_old, ..*self };
                env_proj.project_mir_val(elem_val, &ts[idx], span, math)
            }
            Low::RawVal { ty, .. } => Err(Diagnostic::new(
                "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                span,
                format!("access fields on `{}` via its model view (`x@.{field}`)", ty.describe()),
            )),
            other => Err(type_error(
                span,
                format!("field `.{field}` is not supported on {}", describe(&other)),
            )),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_method(
        &self,
        recv: &Expr,
        method: &str,
        args: &[Expr],
        _method_span: Span,
        span: Span,
        math: bool,
        facts: &mut Vec<String>,
        hoisted: &mut Vec<HoistedStep>,
        wd_out: &mut Vec<String>,
    ) -> Result<Low, Diagnostic> {
        match method {
            "wf" if args.is_empty() => {
                // `x.wf()` hoists `x@` if `x` is a `RawVal` and evaluates
                // `inv_<canon>`.
                let viewed = self.hoist_view(recv, span, false, facts, hoisted, wd_out)?;
                match viewed {
                    Low::Term(t, Ty::Adt { path, .. }) => {
                        let m = &self.models[&path];
                        if let Some(inv_wd) = &m.inv_wd_lean {
                            let _ = inv_wd;
                            wd_out.push(format!("({}.inv_wd_{} {t})", self.namespace, m.canon));
                        }
                        Ok(Low::Prop(format!("({}.inv_{} {t})", self.namespace, m.canon)))
                    }
                    other => Err(type_error(
                        span,
                        format!("`.wf()` expects a modeled type, found {}", describe(&other)),
                    )),
                }
            }
            "len" if args.is_empty() => {
                let low = self.lower_inner(recv, false, facts, hoisted, wd_out)?;
                match low {
                    Low::Term(t, Ty::Seq(_)) => {
                        let len_int = format!("(Int.ofNat (List.length {t}))");
                        let u_usize = IntTy { bits: 64, signed: false, pointer_sized: true };
                        Ok(Low::Int(len_int, if math { Ty::Math } else { Ty::Int(u_usize) }))
                    }
                    Low::RawVal {
                        val_lean,
                        ty: Ty::Ref { inner, .. } | Ty::RawPtr { inner, .. },
                        ..
                    } if matches!(inner.as_ref(), Ty::Slice(_)) => {
                        self.uses.slice_len.set(true);
                        let len_int =
                            format!("(Int.ofNat ({}.specSliceLen {val_lean}))", self.namespace);
                        let u_usize = IntTy { bits: 64, signed: false, pointer_sized: true };
                        Ok(Low::Int(len_int, if math { Ty::Math } else { Ty::Int(u_usize) }))
                    }
                    other => Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                        span,
                        format!("`.len()` is not supported on {}", describe(&other)),
                    )),
                }
            }
            "concat" => {
                if args.len() != 1 {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_ARITY",
                        span,
                        format!("`.concat(...)` takes 1 argument, but {} were given", args.len()),
                    ));
                }
                self.binary(BinOp::Concat, recv, &args[0], span, math, facts, hoisted, wd_out)
            }
            "alloc_id" | "offset_in_alloc" | "is_null" | "is_aligned" => {
                let exp_arity = usize::from(method == "is_aligned");
                if args.len() != exp_arity {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_ARITY",
                        span,
                        format!(
                            "`.{method}(...)` takes {exp_arity} argument(s), but {} were given",
                            args.len()
                        ),
                    ));
                }
                let rlow = self.lower_inner(recv, false, facts, hoisted, wd_out)?;
                let (pv_lean, is_old) = match rlow {
                    Low::RawVal { val_lean, ty: Ty::Ref { .. } | Ty::RawPtr { .. }, is_old } => {
                        self.uses.ptr_of.set(true);
                        (format!("({}.specPtrOf {val_lean})", self.namespace), is_old)
                    }
                    Low::Term(pv, Ty::RawPtr { .. }) => (pv, self.in_old),
                    other => {
                        return Err(type_error(
                            recv.span,
                            format!(
                                "`.{method}(...)` expects a reference or raw pointer, found {}",
                                describe(&other)
                            ),
                        ));
                    }
                };
                match method {
                    "alloc_id" => {
                        self.uses.alloc_id_of.set(true);
                        Ok(Low::Term(
                            format!("({}.specAllocIdOf {pv_lean})", self.namespace),
                            Ty::Option(Box::new(Ty::Math)),
                        ))
                    }
                    "offset_in_alloc" => {
                        self.uses.offset_of.set(true);
                        let u_usize = IntTy { bits: 64, signed: false, pointer_sized: true };
                        Ok(Low::Int(
                            format!("({}.specOffsetOf {pv_lean})", self.namespace),
                            if math { Ty::Math } else { Ty::Int(u_usize) },
                        ))
                    }
                    "is_null" => {
                        self.uses.ptr_is_null.set(true);
                        Ok(Low::Prop(format!(
                            "({}.specPtrIsNull {pv_lean} = true)",
                            self.namespace
                        )))
                    }
                    _ => {
                        let Some(lit) = const_int_lit(&args[0]) else {
                            return Err(type_error(
                                args[0].span,
                                "`.is_aligned(align)` requires a constant power-of-two integer literal",
                            ));
                        };
                        if lit.neg || lit.mag == 0 || !lit.mag.is_power_of_two() {
                            return Err(type_error(
                                args[0].span,
                                format!(
                                    "alignment `{lit}` in `.is_aligned(...)` must be a positive power of two"
                                ),
                            ));
                        }
                        let k = lit.mag.trailing_zeros();
                        self.uses.ptr_is_aligned.set(true);
                        if !self.in_requires && self.in_neg_or_iff {
                            self.uses.neg_ptr_is_aligned.set(true);
                        }
                        let cm = if is_old || self.in_old || self.in_requires {
                            self.uses.q.set(true);
                            "_q__anneal.callerMem"
                        } else {
                            self.active_cm
                        };
                        Ok(Low::Prop(format!(
                            "({}.specPtrIsAligned {cm} {pv_lean} {k} = true)",
                            self.namespace
                        )))
                    }
                }
            }
            "wrapping_add" | "wrapping_sub" | "wrapping_mul" if args.len() == 1 => {
                let mut call_args = vec![recv.clone()];
                call_args.push(args[0].clone());
                self.call(method, &call_args, span, math, facts, hoisted, wd_out)
            }
            "count_ones" if args.is_empty() => {
                let low = self.lower_inner(recv, false, facts, hoisted, wd_out)?;
                match low {
                    Low::Int(_, Ty::Int(_)) => Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                        span,
                        "`count_ones()` requires a `#[anneal::pure]` helper or bitwise fold",
                    )),
                    other => {
                        Err(type_error(span, format!("unexpected receiver {}", describe(&other))))
                    }
                }
            }
            _ => Err(Diagnostic::new(
                "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                span,
                format!("method `.{method}(...)` is not supported in specifications"),
            )),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_index(
        &self,
        recv: &Expr,
        idx: &Expr,
        _span: Span,
        math: bool,
        facts: &mut Vec<String>,
        hoisted: &mut Vec<HoistedStep>,
        wd_out: &mut Vec<String>,
    ) -> Result<Low, Diagnostic> {
        let rlow = self.lower_inner(recv, false, facts, hoisted, wd_out)?;
        let (seq_term, elem_ty) = match rlow {
            Low::Term(t, Ty::Seq(el)) => (t, *el),
            Low::RawVal { ty: Ty::Array(_, _), .. } => {
                let viewed = self.hoist_view(recv, recv.span, false, facts, hoisted, wd_out)?;
                let Low::Term(t, Ty::Seq(el)) = viewed else { unreachable!() };
                (t, *el)
            }
            other => {
                return Err(type_error(
                    recv.span,
                    format!("cannot index into {}", describe(&other)),
                ));
            }
        };
        let ilow = self.lower_inner(idx, true, facts, hoisted, wd_out)?;
        let idx_int = match ilow {
            Low::Int(t, _) => t,
            Low::Lit(v, _) => int_lit(v),
            other => {
                return Err(type_error(
                    idx.span,
                    format!("sequence index must be an integer, found {}", describe(&other)),
                ));
            }
        };
        self.uses.seq_index.set(true);
        wd_out.push(format!(
            "((0 : Int) ≤ {idx_int} ∧ {idx_int} < (Int.ofNat (List.length {seq_term})))"
        ));
        let dflt = default_lean_value(&elem_ty, self.namespace, self.models);
        let elem_lean =
            format!("({}.specSeqGet {seq_term} (Int.toNat {idx_int}) {dflt})", self.namespace);
        Ok(term_to_low(elem_lean, &elem_ty, math))
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_subslice(
        &self,
        recv: &Expr,
        lo: &Expr,
        hi: &Expr,
        _span: Span,
        facts: &mut Vec<String>,
        hoisted: &mut Vec<HoistedStep>,
        wd_out: &mut Vec<String>,
    ) -> Result<Low, Diagnostic> {
        let rlow = self.lower_inner(recv, false, facts, hoisted, wd_out)?;
        let (seq_term, elem_ty) = match rlow {
            Low::Term(t, Ty::Seq(el)) => (t, *el),
            other => {
                return Err(type_error(recv.span, format!("cannot slice {}", describe(&other))));
            }
        };
        let l_low = self.lower_inner(lo, true, facts, hoisted, wd_out)?;
        let h_low = self.lower_inner(hi, true, facts, hoisted, wd_out)?;
        let lo_int = match l_low {
            Low::Int(t, _) => t,
            Low::Lit(v, _) => int_lit(v),
            other => {
                return Err(type_error(
                    lo.span,
                    format!("expected integer, found {}", describe(&other)),
                ))
            }
        };
        let hi_int = match h_low {
            Low::Int(t, _) => t,
            Low::Lit(v, _) => int_lit(v),
            other => {
                return Err(type_error(
                    hi.span,
                    format!("expected integer, found {}", describe(&other)),
                ))
            }
        };
        self.uses.seq_subslice.set(true);
        wd_out.push(format!(
            "((0 : Int) ≤ {lo_int} ∧ {lo_int} ≤ {hi_int} ∧ {hi_int} ≤ (Int.ofNat (List.length {seq_term})))"
        ));
        let sub_lean = format!(
            "({}.specSeqSlice {seq_term} (Int.toNat {lo_int}) (Int.toNat {hi_int}))",
            self.namespace
        );
        Ok(Low::Term(sub_lean, Ty::Seq(Box::new(elem_ty))))
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_match(
        &self,
        scrutinee: &Expr,
        arms: &[(Pat, Expr)],
        span: Span,
        math: bool,
        facts: &mut Vec<String>,
        hoisted: &mut Vec<HoistedStep>,
        wd_out: &mut Vec<String>,
    ) -> Result<Low, Diagnostic> {
        let scr_low =
            self.with_neg_or_iff().lower_inner(scrutinee, false, facts, hoisted, wd_out)?;
        let (scr_term, scr_ty) = low_to_value_term(scr_low, scrutinee.span)?;
        let mut lean_arms = Vec::with_capacity(arms.len());
        let mut arm_ty: Option<Ty> = None;
        let mut is_prop_match = false;

        for (pat, body) in arms {
            let mut arm_names = self.names.clone();
            let pat_lean = self.lower_pat(pat, &scr_ty, &mut arm_names)?;
            let arm_env = Env { names: arm_names, ..*self };
            if matches!(body.kind, ExprKind::Unreachable) {
                if !self.mode_a {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_IMPURE_SPEC_EXPR",
                        body.span,
                        "`unreachable!` is only allowed in Mode-A `#[anneal::pure]` functions",
                    ));
                }
                // Guard hoisted: scrutinee must NOT match this diverging arm!
                wd_out.push(format!("(match {scr_term} with | {pat_lean} => False | _ => True)"));
                lean_arms.push((pat_lean, None));
                continue;
            }
            let mut arm_wds = Vec::new();
            let b_low = arm_env.lower_inner(body, math, facts, hoisted, &mut arm_wds)?;
            let arm_wd = conj_true_absorb(&arm_wds);
            if arm_wd != TRUE {
                wd_out
                    .push(format!("(match {scr_term} with | {pat_lean} => {arm_wd} | _ => True)"));
            }
            match b_low {
                Low::Prop(p) => {
                    is_prop_match = true;
                    arm_ty = Some(Ty::Bool);
                    lean_arms.push((pat_lean, Some(p)));
                }
                other => {
                    let (t, bty) = low_to_value_term(other, body.span)?;
                    if let Some(prev) = &arm_ty {
                        if prev != &bty {
                            return Err(type_error(
                                body.span,
                                format!(
                                    "`match` arms have incompatible types `{}` and `{}`",
                                    prev.describe(),
                                    bty.describe()
                                ),
                            ));
                        }
                    } else {
                        arm_ty = Some(bty);
                    }
                    lean_arms.push((pat_lean, Some(t)));
                }
            }
        }
        let final_ty = arm_ty
            .ok_or_else(|| type_error(span, "at least one `match` arm must return a value"))?;
        let dflt = if is_prop_match {
            FALSE.to_string()
        } else {
            default_lean_value(&final_ty, self.namespace, self.models)
        };
        let rendered_arms: Vec<String> = lean_arms
            .into_iter()
            .map(|(p, v)| format!("| {p} => {}", v.unwrap_or_else(|| dflt.clone())))
            .collect();
        let match_lean = format!("(match {scr_term} with {})", rendered_arms.join(" "));
        if is_prop_match {
            Ok(Low::Prop(match_lean))
        } else {
            Ok(term_to_low(match_lean, &final_ty, math))
        }
    }

    fn lower_pat(
        &self,
        pat: &Pat,
        scr_ty: &Ty,
        names: &mut BTreeMap<String, Binding>,
    ) -> Result<String, Diagnostic> {
        match (&pat.kind, scr_ty) {
            (PatKind::Wildcard, _) => Ok("_".into()),
            (PatKind::Unit, Ty::Unit) => Ok("()".into()),
            (PatKind::Bool(b), Ty::Bool) => Ok(b.to_string()),
            (PatKind::Ident(id), Ty::Option(_)) if id == "None" => Ok("none".into()),
            (PatKind::Ident(id), _) => {
                if res_param(id) {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_RESERVED_PARAM_NAME",
                        pat.span,
                        format!("`{id}` cannot name a pattern binder"),
                    ));
                }
                let lb = lean_ident(id);
                names.insert(id.clone(), Binding::Value(lb.clone(), scr_ty.clone()));
                Ok(lb)
            }
            (PatKind::Tuple(ps), Ty::Tuple(ts)) if ps.len() == ts.len() => {
                let mut subs = Vec::with_capacity(ps.len());
                for (p, t) in ps.iter().zip(ts) {
                    subs.push(self.lower_pat(p, t, names)?);
                }
                let mut it = subs.iter().rev();
                let last = it.next().unwrap().clone();
                Ok(it.fold(last, |acc, s| format!("({s}, {acc})")))
            }
            (PatKind::Variant { path, args }, Ty::Option(inner)) => {
                let last = path.last().map(String::as_str).unwrap_or("");
                match (last, args.as_slice()) {
                    ("None", []) => Ok("none".into()),
                    ("Some", [sub]) => {
                        let sp = self.lower_pat(sub, inner, names)?;
                        Ok(format!("(some {sp})"))
                    }
                    _ => Err(type_error(pat.span, "expected `Some(x)` or `None` pattern")),
                }
            }
            (PatKind::Variant { path, args }, Ty::Adt { path: mpath, .. }) if args.is_empty() => {
                let m = &self.models[mpath];
                let vname = path.last().expect("non-empty variant path");
                if let ModelCarrier::FieldlessEnum(vars) = &m.carrier {
                    if vars.iter().any(|(vn, _)| vn == vname) {
                        return Ok(format!(
                            "{}.Model_{}.{}",
                            self.namespace,
                            m.canon,
                            lean_field_ident(vname)
                        ));
                    }
                }
                Err(type_error(pat.span, format!("unknown variant `{vname}` on `{mpath}`")))
            }
            _ => Err(type_error(
                pat.span,
                format!("pattern does not match scrutinee of type `{}`", scr_ty.describe()),
            )),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn binary(
        &self,
        op: BinOp,
        l: &Expr,
        r: &Expr,
        span: Span,
        math: bool,
        facts: &mut Vec<String>,
        hoisted: &mut Vec<HoistedStep>,
        wd_out: &mut Vec<String>,
    ) -> Result<Low, Diagnostic> {
        match op {
            BinOp::And | BinOp::Or | BinOp::Implies | BinOp::Iff => {
                let (p, wd) = self.lower_prop_with_wd(
                    &Expr {
                        kind: ExprKind::Binary(op, Box::new(l.clone()), Box::new(r.clone())),
                        span,
                    },
                    Polarity::Positive,
                    facts,
                )?;
                if wd != TRUE {
                    wd_out.push(wd);
                }
                Ok(Low::Prop(p))
            }
            BinOp::Concat => {
                let mut a = self.lower_inner(l, false, facts, hoisted, wd_out)?;
                if let Low::RawVal { val_lean, ty, is_old } = a {
                    let cm = if is_old || self.in_old || self.in_requires {
                        self.uses.q.set(true);
                        "_q__anneal.callerMem"
                    } else {
                        self.active_cm
                    };
                    a = self
                        .hoist_decode_from_val(val_lean, &ty, cm, is_old, l.span, false, hoisted)?;
                }
                let mut b = self.lower_inner(r, false, facts, hoisted, wd_out)?;
                if let Low::RawVal { val_lean, ty, is_old } = b {
                    let cm = if is_old || self.in_old || self.in_requires {
                        self.uses.q.set(true);
                        "_q__anneal.callerMem"
                    } else {
                        self.active_cm
                    };
                    b = self
                        .hoist_decode_from_val(val_lean, &ty, cm, is_old, r.span, false, hoisted)?;
                }
                match (a, b) {
                    (Low::Term(x, Ty::Seq(ta)), Low::Term(y, Ty::Seq(tb))) if ta == tb => {
                        Ok(Low::Term(format!("(List.append {x} {y})"), Ty::Seq(ta)))
                    }
                    (a, b) => Err(type_error(
                        span,
                        format!(
                            "`++` expects matching `Seq<T>`, found {} and {}",
                            describe(&a),
                            describe(&b)
                        ),
                    )),
                }
            }
            _ if op.is_comparison() => {
                let (a, b) = if matches!(op, BinOp::Eq | BinOp::Ne) {
                    self.with_neg_or_iff().lower_pair(l, r, math, facts, hoisted, wd_out)?
                } else {
                    self.lower_pair(l, r, math, facts, hoisted, wd_out)?
                };
                self.compare(op, a, b, span)
            }
            _ => self.binary_bits_or_arith(op, l, r, span, math, facts, hoisted, wd_out),
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn binary_bits_or_arith(
        &self,
        op: BinOp,
        l: &Expr,
        r: &Expr,
        span: Span,
        math: bool,
        facts: &mut Vec<String>,
        hoisted: &mut Vec<HoistedStep>,
        wd_out: &mut Vec<String>,
    ) -> Result<Low, Diagnostic> {
        match op {
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                let a = self.lower_inner(l, false, facts, hoisted, wd_out)?;
                if matches!(a, Low::Prop(_)) {
                    let d = match op {
                        BinOp::BitAnd => Diagnostic::new(
                            "E_ANNEAL_EAGER_CLAUSE_JOIN",
                            span,
                            "`&` evaluates both operands eagerly",
                        )
                        .help(
                            "use `&&` so the right operand is only evaluated when the left holds",
                        ),
                        BinOp::BitOr => Diagnostic::new(
                            "E_ANNEAL_EAGER_CLAUSE_JOIN",
                            span,
                            "`|` evaluates both operands eagerly",
                        )
                        .help("use `||`"),
                        _ => Diagnostic::new(
                            "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                            span,
                            "`^` on `bool` is not supported",
                        )
                        .help("use `!=`"),
                    };
                    return Err(d);
                }
                let (a, b) = self.lower_pair(l, r, false, facts, hoisted, wd_out)?;
                let (Low::Int(xa, Ty::Int(it)), Low::Int(xb, Ty::Int(_))) = (a, b) else {
                    return Err(type_error(
                        span,
                        format!("`{}` expects two matching fixed-width integers", op.rust()),
                    ));
                };
                let nat_op = match op {
                    BinOp::BitAnd => "Nat.land",
                    BinOp::BitOr => "Nat.lor",
                    _ => "Nat.xor",
                };
                let raw_nat = format!(
                    "({nat_op} ({BV_OF_INT} {} {xa}).toNat ({BV_OF_INT} {} {xb}).toNat)",
                    it.bits, it.bits
                );
                let term = if it.signed {
                    format!("({BV_TO_INT} ({BV_OF_INT} {} (Int.ofNat {raw_nat})))", it.bits)
                } else {
                    format!("(Int.ofNat {raw_nat})")
                };
                Ok(Low::Int(term, if math { Ty::Math } else { Ty::Int(it) }))
            }
            BinOp::Shl | BinOp::Shr => {
                let lhs_low = self.lower_inner(l, math, facts, hoisted, wd_out)?;
                let rhs_low = self.lower_inner(r, true, facts, hoisted, wd_out)?;
                let rhs_int = match rhs_low {
                    Low::Int(t, _) => t,
                    Low::Lit(v, _) => int_lit(v),
                    other => {
                        return Err(type_error(
                            r.span,
                            format!("shift amount must be an integer, found {}", describe(&other)),
                        ));
                    }
                };
                match lhs_low {
                    Low::Int(_, ty @ Ty::Int(_)) if op == BinOp::Shl && !math && !self.mode_a => {
                        Err(ambiguous_arith(span, "<<", &ty))
                    }
                    Low::Int(x, Ty::Int(it)) => {
                        wd_out.push(format!(
                            "((0 : Int) ≤ {rhs_int} ∧ {rhs_int} < ({} : Int))",
                            it.bits
                        ));
                        let sh_fn = if op == BinOp::Shl { INT_SHL } else { INT_SHR };
                        let shifted = format!("({sh_fn} {x} (Int.toNat {rhs_int}))");
                        let term = if op == BinOp::Shl {
                            if it.signed {
                                format!("({BV_TO_INT} ({BV_OF_INT} {} {shifted}))", it.bits)
                            } else {
                                format!("(Int.ofNat ({BV_OF_INT} {} {shifted}).toNat)", it.bits)
                            }
                        } else {
                            shifted
                        };
                        Ok(Low::Int(term, if math { Ty::Math } else { Ty::Int(it) }))
                    }
                    Low::Int(x, Ty::Math) => {
                        wd_out.push(format!("((0 : Int) ≤ {rhs_int})"));
                        let sh_fn = if op == BinOp::Shl { INT_SHL } else { INT_SHR };
                        Ok(Low::Int(format!("({sh_fn} {x} (Int.toNat {rhs_int}))"), Ty::Math))
                    }
                    Low::Lit(v, _) if math => {
                        let x = int_lit(v);
                        wd_out.push(format!("((0 : Int) ≤ {rhs_int})"));
                        let sh_fn = if op == BinOp::Shl { INT_SHL } else { INT_SHR };
                        Ok(Low::Int(format!("({sh_fn} {x} (Int.toNat {rhs_int}))"), Ty::Math))
                    }
                    other => Err(type_error(
                        l.span,
                        format!("`{}` expects an integer, found {}", op.rust(), describe(&other)),
                    )),
                }
            }
            _ => {
                let (a, b) = self.lower_pair(l, r, math, facts, hoisted, wd_out)?;
                let machine = [&a, &b].into_iter().find_map(|x| match x {
                    Low::Int(_, t @ Ty::Int(_)) => Some(t.clone()),
                    _ => None,
                });
                if let Some(ty) = machine {
                    if !self.mode_a {
                        return Err(ambiguous_arith(span, op.rust(), &ty));
                    }
                    // Mode-A executable inline `#[anneal::pure]`: checked Rust
                    // arithmetic lifts range/div-by-zero guards into `wd_out`!
                    let Ty::Int(it) = ty else { unreachable!() };
                    let a_s = int_term(a, l.span, op)?;
                    let b_s = int_term(b, r.span, op)?;
                    if matches!(op, BinOp::Div | BinOp::Rem) {
                        wd_out.push(format!("({b_s} ≠ (0 : Int))"));
                        if it.signed {
                            let (lo, _) = int_bounds_lean(it);
                            wd_out.push(format!("(¬ ({a_s} = {lo} ∧ {b_s} = (Int.neg 1)))"));
                        }
                    }
                    let term = match op {
                        BinOp::Add => format!("({a_s} + {b_s})"),
                        BinOp::Sub => format!("({a_s} - {b_s})"),
                        BinOp::Mul => format!("({a_s} * {b_s})"),
                        BinOp::Div => format!("({INT_TDIV} {a_s} {b_s})"),
                        _ => format!("({INT_TMOD} {a_s} {b_s})"),
                    };
                    if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
                        let (lo, hi) = int_bounds_lean(it);
                        wd_out.push(format!("({lo} ≤ {term} ∧ {term} < {hi})"));
                    }
                    return Ok(Low::Int(term, Ty::Int(it)));
                }
                let a = int_term(a, l.span, op)?;
                let b = int_term(b, r.span, op)?;
                if matches!(op, BinOp::Div | BinOp::Rem) {
                    let nonzero_lit = const_int_lit(r).is_some_and(|v| v.mag != 0);
                    if !nonzero_lit && !facts.contains(&b) {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_UNGUARDED_SPEC_DIV",
                            r.span,
                            format!("the divisor of `{}` may be zero", op.rust()),
                        )
                        .help("guard it, e.g. `d != 0 ==> math(a / d) == ...`"));
                    }
                }
                let term = match op {
                    BinOp::Add => format!("({a} + {b})"),
                    BinOp::Sub => format!("({a} - {b})"),
                    BinOp::Mul => format!("({a} * {b})"),
                    BinOp::Div => format!("({INT_TDIV} {a} {b})"),
                    _ => format!("({INT_TMOD} {a} {b})"),
                };
                Ok(Low::Int(term, Ty::Math))
            }
        }
    }

    /// Records integer terms that `e` (when true) proves nonzero.
    fn collect_facts(&self, e: &Expr, facts: &mut Vec<String>) {
        self.collect_facts_branch(e, true, facts);
    }

    /// Records integer terms that `e` proves nonzero when `e` evaluates to
    /// `want_true`.
    fn collect_facts_branch(&self, e: &Expr, want_true: bool, facts: &mut Vec<String>) {
        match &e.kind {
            ExprKind::Paren(inner) => self.collect_facts_branch(inner, want_true, facts),
            ExprKind::Unary(UnOp::Not, inner) => {
                self.collect_facts_branch(inner, !want_true, facts)
            }
            ExprKind::Binary(BinOp::And, l, r) if want_true => {
                self.collect_facts_branch(l, true, facts);
                self.collect_facts_branch(r, true, facts);
            }
            ExprKind::Binary(BinOp::Or, l, r) if !want_true => {
                self.collect_facts_branch(l, false, facts);
                self.collect_facts_branch(r, false, facts);
            }
            ExprKind::Binary(op, l, r) if op.is_comparison() => {
                let zero = |x: &Expr| const_int_lit(x).is_some_and(|v| v.mag == 0);
                let subject = if want_true {
                    match op {
                        BinOp::Ne if zero(r) => Some(l),
                        BinOp::Ne if zero(l) => Some(r),
                        BinOp::Gt if zero(r) => Some(l),
                        BinOp::Lt if zero(l) => Some(r),
                        _ => None,
                    }
                } else {
                    match op {
                        BinOp::Eq if zero(r) => Some(l),
                        BinOp::Eq if zero(l) => Some(r),
                        BinOp::Le if zero(r) => Some(l),
                        BinOp::Ge if zero(l) => Some(r),
                        _ => None,
                    }
                };
                if let Some(s) = subject.filter(|x| can_guard_divisor(x)) {
                    let mut scratch = Vec::new();
                    let mut h = Vec::new();
                    let mut w = Vec::new();
                    if let Ok(Low::Int(t, _)) =
                        self.lower_inner(s, true, &mut scratch, &mut h, &mut w)
                    {
                        facts.push(t);
                    }
                }
            }
            _ => {}
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_pair(
        &self,
        l: &Expr,
        r: &Expr,
        math: bool,
        facts: &mut Vec<String>,
        hoisted: &mut Vec<HoistedStep>,
        wd_out: &mut Vec<String>,
    ) -> Result<(Low, Low), Diagnostic> {
        // Contextual `None` resolution on `Option<T> == None` /
        // `None == Option<T>`.
        if matches!(&r.kind, ExprKind::Ident(n) if n == "None") {
            let a = self.lower_inner(l, math, facts, hoisted, wd_out)?;
            if let Low::Term(_, ty @ Ty::Option(_)) = &a {
                return Ok((a.clone(), Low::Term("none".into(), ty.clone())));
            }
        }
        if matches!(&l.kind, ExprKind::Ident(n) if n == "None") {
            let b = self.lower_inner(r, math, facts, hoisted, wd_out)?;
            if let Low::Term(_, ty @ Ty::Option(_)) = &b {
                return Ok((Low::Term("none".into(), ty.clone()), b));
            }
        }
        let a = self.lower_inner(l, math, facts, hoisted, wd_out)?;
        let b = self.lower_inner(r, math, facts, hoisted, wd_out)?;
        let (a, b) = match (a, b) {
            (x, Low::Int(t, ty)) if is_untyped(&x) => {
                let sx = settle(x, &ty)?;
                (sx, Low::Int(t, ty))
            }
            (Low::Int(t, ty), y) if is_untyped(&y) => {
                let sy = settle(y, &ty)?;
                (Low::Int(t, ty), sy)
            }
            (x, y) if math && is_untyped(&x) && is_untyped(&y) => {
                (settle(x, &Ty::Math)?, settle(y, &Ty::Math)?)
            }
            (x, y) if is_untyped(&x) && is_untyped(&y) => {
                let s = if let Low::Lit(_, s) = x { s } else { l.span };
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_TYPE_ANNOTATION_NEEDED",
                    s,
                    "the type of this integer literal cannot be inferred",
                )
                .help("add a suffix such as `5usize`, or use `math(...)`"));
            }
            pair => pair,
        };
        if let (Low::Int(_, ta), Low::Int(_, tb)) = (&a, &b) {
            if let (Ty::Int(x), Ty::Int(y)) = (ta, tb) {
                if x != y {
                    return Err(type_error(
                        r.span,
                        format!(
                            "mismatched integer types `{}` and `{}`",
                            ta.describe(),
                            tb.describe()
                        ),
                    )
                    .help("compare the mathematical values with `math(a) == math(b)`"));
                }
            }
        }
        Ok((a, b))
    }

    fn compare(&self, op: BinOp, a: Low, b: Low, span: Span) -> Result<Low, Diagnostic> {
        let sym = match op {
            BinOp::Eq => "=",
            BinOp::Ne => "≠",
            BinOp::Lt => "<",
            BinOp::Le => "≤",
            BinOp::Gt => ">",
            _ => "≥",
        };
        match (a, b) {
            (Low::Prop(x), Low::Prop(y)) => match op {
                BinOp::Eq => Ok(Low::Prop(format!("({x} ↔ {y})"))),
                BinOp::Ne => Ok(Low::Prop(format!("(¬ ({x} ↔ {y}))"))),
                _ => Err(type_error(span, "ordering comparisons on `bool` are not supported")),
            },
            (Low::Unit(x), Low::Unit(y)) if matches!(op, BinOp::Eq | BinOp::Ne) => {
                self.uses.set_undecidable(span, "`()` values have no decidable equality");
                Ok(Low::Prop(format!("({x} {sym} {y})")))
            }
            (Low::Term(x, Ty::Unit), Low::Unit(_)) if matches!(op, BinOp::Eq | BinOp::Ne) => {
                self.uses.set_undecidable(span, "`()` values have no decidable equality");
                Ok(Low::Prop(format!("({x} {sym} ())")))
            }
            (Low::Unit(_), Low::Term(y, Ty::Unit)) if matches!(op, BinOp::Eq | BinOp::Ne) => {
                self.uses.set_undecidable(span, "`()` values have no decidable equality");
                Ok(Low::Prop(format!("(() {sym} {y})")))
            }
            (Low::Char(x), Low::Char(y)) if matches!(op, BinOp::Eq | BinOp::Ne) => {
                Ok(Low::Prop(format!("({x} {sym} {y})")))
            }
            (Low::Int(x, _), Low::Int(y, _)) => Ok(Low::Prop(format!("({x} {sym} {y})"))),
            (Low::Term(x, ta), Low::Term(y, tb))
                if ta == tb && matches!(op, BinOp::Eq | BinOp::Ne) =>
            {
                self.uses.set_undecidable(
                    span,
                    format!("`{}` values have no decidable equality", ta.describe()),
                );
                Ok(Low::Prop(format!("({x} {sym} {y})")))
            }
            (a, b) => Err(type_error(
                span,
                format!("cannot compare {} with {}", describe(&a), describe(&b)),
            )),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn call(
        &self,
        name: &str,
        args: &[Expr],
        span: Span,
        math: bool,
        facts: &mut Vec<String>,
        hoisted: &mut Vec<HoistedStep>,
        wd_out: &mut Vec<String>,
    ) -> Result<Low, Diagnostic> {
        let arity = |n: usize| {
            if args.len() == n {
                Ok(())
            } else {
                Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_ARITY",
                    span,
                    format!("`{name}` takes {n} argument(s), but {} were given", args.len()),
                ))
            }
        };
        if name == "Some" {
            arity(1)?;
            let inner = self.lower_inner(&args[0], false, facts, hoisted, wd_out)?;
            let (term, ity) = low_to_value_term(inner, args[0].span)?;
            return Ok(Low::Term(format!("(some {term})"), Ty::Option(Box::new(ity))));
        }
        if let Some(kind) =
            name.strip_prefix("wrapping_").or_else(|| name.strip_prefix("no_overflow_"))
        {
            let sym = match kind {
                "add" => "+",
                "sub" => "-",
                "mul" => "*",
                _ => return Err(unknown_fn(name, span, self.helpers)),
            };
            arity(2)?;
            let (a, b) = self.lower_pair(&args[0], &args[1], false, facts, hoisted, wd_out)?;
            let t = match (&a, &b) {
                (Low::Int(_, Ty::Int(t)), Low::Int(_, Ty::Int(_))) => *t,
                _ => {
                    return Err(type_error(
                        span,
                        format!("`{name}` needs two operands of one fixed-width integer type"),
                    ))
                }
            };
            let (Low::Int(a, _), Low::Int(b, _)) = (a, b) else { unreachable!() };
            let sum = format!("{a} {sym} {b}");
            let m = modulus(t);
            let h = half_modulus(t);
            if name.starts_with("wrapping_") {
                let term = if t.signed {
                    format!("({INT_EMOD} ({sum} + {h}) {m} - {h})")
                } else {
                    format!("({INT_EMOD} ({sum}) {m})")
                };
                return Ok(Low::Int(term, if math { Ty::Math } else { Ty::Int(t) }));
            }
            let (lo, hi) = if t.signed {
                (format!("({INT_NEG} {h})"), h.to_string())
            } else {
                (format!("(0 : {INT})"), m)
            };
            return Ok(Low::Prop(format!("({lo} ≤ {sum} ∧ {sum} < {hi})")));
        }

        // Tuple-struct model constructor (`Wrapper(x)`).
        let known_models: BTreeSet<String> = self.models.keys().cloned().collect();
        if let Some(mpath) = resolve_known_path(name, self.module, self.crate_slug, &known_models) {
            let m = &self.models[&mpath];
            self.uses.models.borrow_mut().insert(mpath.clone());
            match &m.carrier {
                ModelCarrier::Abbrev(inner_ty) => {
                    arity(1)?;
                    let (v_term, vwds) =
                        self.lower_typed_value_inner(&args[0], inner_ty, hoisted)?;
                    wd_out.extend(vwds);
                    return Ok(term_to_low(v_term, inner_ty, math));
                }
                ModelCarrier::Struct(fs) => {
                    arity(fs.len())?;
                    let mut assigns = Vec::with_capacity(fs.len());
                    for (arg, (fnm, fty)) in args.iter().zip(fs) {
                        let (v_term, vwds) = self.lower_typed_value_inner(arg, fty, hoisted)?;
                        wd_out.extend(vwds);
                        assigns.push(format!("{} := {v_term}", lean_field_ident(fnm)));
                    }
                    return Ok(Low::Term(
                        format!(
                            "({{ {} }} : {}.Model_{})",
                            assigns.join(", "),
                            self.namespace,
                            m.canon
                        ),
                        Ty::Adt { path: mpath, args: Vec::new() },
                    ));
                }
                _ => {}
            }
        }

        let known_helpers: BTreeSet<String> = self.helpers.keys().cloned().collect();
        let resolved_helper = self.helpers.get(name).or_else(|| {
            resolve_known_path(name, self.module, self.crate_slug, &known_helpers)
                .and_then(|k| self.helpers.get(&k))
        });
        let Some(sig) = resolved_helper else {
            return Err(unknown_fn(name, span, self.helpers));
        };
        arity(sig.params.len())?;
        let mut lowered = Vec::new();
        for (arg, pty) in args.iter().zip(&sig.params) {
            let mut low = if *pty == Ty::Bool {
                self.with_neg_or_iff().lower_inner(arg, false, facts, hoisted, wd_out)?
            } else {
                self.lower_inner(arg, false, facts, hoisted, wd_out)?
            };
            if matches!(pty, Ty::Int(_) | Ty::Math) && is_untyped(&low) {
                low = settle(low, pty)?;
            }
            let term = match (low, pty) {
                (Low::Prop(p), Ty::Bool) => p,
                (Low::Int(t, Ty::Int(a)), Ty::Int(b)) if a == *b => t,
                (Low::Int(t, _), Ty::Math) => t,
                (Low::Lit(v, s), Ty::Int(b)) => {
                    check_range(v, *b, s)?;
                    int_lit(v)
                }
                (Low::Lit(v, _), Ty::Math) => int_lit(v),
                (Low::Char(c), Ty::Char) => c,
                (Low::Term(t, got), exp) if &got == exp => t,
                (Low::RawVal { val_lean, ty, is_old }, exp) if &ty == exp => {
                    let cm = if is_old || self.in_old || self.in_requires {
                        self.uses.q.set(true);
                        "_q__anneal.callerMem"
                    } else {
                        self.active_cm
                    };
                    let decoded = self.hoist_decode_from_val(
                        val_lean, &ty, cm, is_old, arg.span, false, hoisted,
                    )?;
                    let (t, _) = low_to_value_term(decoded, arg.span)?;
                    t
                }
                (low, pty) => {
                    return Err(type_error(
                        arg.span,
                        format!("expected `{}`, found {}", pty.describe(), describe(&low)),
                    ))
                }
            };
            lowered.push(term);
        }
        if let Some(pre_name) = &sig.lean_pre_name {
            let pre_app = if lowered.is_empty() {
                pre_name.clone()
            } else {
                format!("({pre_name} {})", lowered.join(" "))
            };
            wd_out.push(pre_app);
        }
        let app = if lowered.is_empty() {
            sig.lean_name.clone()
        } else {
            format!("({} {})", sig.lean_name, lowered.join(" "))
        };
        if sig.ret == Ty::Bool {
            self.uses.set_undecidable(
                span,
                format!("`{name}` is a `bool` helper, which lowers to a `Prop`"),
            );
        }
        Ok(term_to_low(app, &sig.ret, math))
    }
}

fn wrap_steps(mut acc: String, steps: &[HoistedStep], pol: Polarity) -> String {
    for st in steps.iter().rev() {
        let universal = match pol {
            Polarity::Precondition => false,
            Polarity::Positive => st.is_old,
            Polarity::Negative => true,
        };
        if universal {
            acc = format!(
                "(∀ ({} : {}), {} = some {} → {acc})",
                st.binder, st.lean_ty, st.opt_expr, st.binder
            );
        } else {
            acc = format!(
                "(∃ ({} : {}), {} = some {} ∧ {acc})",
                st.binder, st.lean_ty, st.opt_expr, st.binder
            );
        }
    }
    acc
}

fn int_bounds_lean(t: IntTy) -> (String, String) {
    let m = modulus(t);
    let h = half_modulus(t);
    if t.signed {
        (format!("({INT_NEG} {h})"), h.to_string())
    } else {
        (format!("(0 : {INT})"), m)
    }
}

fn term_to_low(term: String, ty: &Ty, math: bool) -> Low {
    match ty {
        Ty::Bool => Low::Prop(term),
        Ty::Unit => Low::Unit(term),
        Ty::Char => Low::Char(term),
        Ty::Int(it) => Low::Int(term, if math { Ty::Math } else { Ty::Int(*it) }),
        Ty::Math => Low::Int(term, Ty::Math),
        other => Low::Term(term, other.clone()),
    }
}

fn low_to_value_term(low: Low, span: Span) -> Result<(String, Ty), Diagnostic> {
    match low {
        Low::Int(t, ty) => Ok((t, ty)),
        Low::Lit(v, _) => Ok((int_lit(v), Ty::Math)),
        Low::UntypedIf(t, _) => Ok((t, Ty::Math)),
        Low::Unit(_) => Ok(("()".into(), Ty::Unit)),
        Low::Char(c) => Ok((c, Ty::Char)),
        Low::Term(t, ty) => Ok((t, ty)),
        Low::Prop(_) => Err(type_error(
            span,
            "`bool` proposition cannot be stored directly inside a data tuple/option without explicit conversion",
        )),
        Low::RawVal { ty, .. } => Err(type_error(
            span,
            format!("project `{}` via `@` before constructing a model value", ty.describe()),
        )),
    }
}

fn default_lean_value(ty: &Ty, namespace: &str, models: &BTreeMap<String, CheckedModel>) -> String {
    match ty {
        Ty::Bool => "false".into(),
        Ty::Unit => "()".into(),
        Ty::Char => "(Char.ofNat 0)".into(),
        Ty::Int(_) | Ty::Math => "(0 : Int)".into(),
        Ty::Seq(_) | Ty::Slice(_) | Ty::Array(_, _) => "[]".into(),
        Ty::Option(_) => "none".into(),
        Ty::Tuple(ts) => {
            let mut it = ts.iter().rev();
            let last = default_lean_value(it.next().unwrap(), namespace, models);
            it.fold(last, |acc, t| format!("({}, {acc})", default_lean_value(t, namespace, models)))
        }
        Ty::Adt { path, .. } => {
            let m = &models[path];
            match &m.carrier {
                ModelCarrier::Abbrev(inner) => default_lean_value(inner, namespace, models),
                ModelCarrier::Unit => "()".into(),
                ModelCarrier::FieldlessEnum(vars) if !vars.is_empty() => {
                    format!("{namespace}.Model_{}.{}", m.canon, lean_field_ident(&vars[0].0))
                }
                ModelCarrier::Struct(fs) => format!(
                    "({{ {} }} : {namespace}.Model_{})",
                    fs.iter()
                        .map(|(fnm, fty)| format!(
                            "{} := {}",
                            lean_field_ident(fnm),
                            default_lean_value(fty, namespace, models)
                        ))
                        .collect::<Vec<_>>()
                        .join(", "),
                    m.canon
                ),
                _ => "()".into(),
            }
        }
        _ => "()".into(),
    }
}

/// Rejects an `if` condition whose lowered proposition has no Lean
/// `Decidable` instance (arbitrary `Prop` from `bool` helpers, or `()`
/// equality).
fn require_decidable_reason(undecidable: Option<&(Span, String)>) -> Result<(), Diagnostic> {
    match undecidable {
        None => Ok(()),
        Some((span, why)) => Err(Diagnostic::new(
            "E_ANNEAL_UNDECIDABLE_SPEC_IF",
            *span,
            format!("an `if` that chooses a value needs a decidable condition, but {why}"),
        )
        .help(
            "choose between `bool` facts instead, as in `if c { ret == a } else { ret == b }`, \
             or test integer values in the condition",
        )),
    }
}

fn unknown_fn(name: &str, span: Span, helpers: &BTreeMap<String, HelperSig>) -> Diagnostic {
    let known: Vec<String> = helpers
        .keys()
        .map(|k| k.rsplit("::").next().unwrap_or(k).to_string())
        .chain(INTRINSICS.iter().map(|s| s.to_string()))
        .collect();
    let mut d = Diagnostic::new(
        "E_ANNEAL_SPEC_UNKNOWN_FN",
        span,
        format!("`{name}` is neither a `#[anneal::pure]` helper nor a built-in intrinsic"),
    );
    if let Some(s) = suggest(name, known.iter()) {
        d = d.help(format!("did you mean `{s}`?"));
    }
    d
}

fn ambiguous_arith(span: Span, op: &str, ty: &Ty) -> Diagnostic {
    Diagnostic::new(
        "E_ANNEAL_AMBIGUOUS_SPEC_ARITH",
        span,
        format!(
            "`{op}` on `{}` is ambiguous: Rust arithmetic wraps or panics, but a specification \
             may mean the mathematical result",
            ty.describe()
        ),
    )
    .help(
        "write `math(a) + math(b)` (or `math { ... }`) for unbounded arithmetic, or \
           `wrapping_add(a, b)` / `no_overflow_add(a, b)` for machine arithmetic",
    )
}

fn describe(l: &Low) -> String {
    match l {
        Low::Prop(_) => "`bool`".into(),
        Low::Int(_, t) => format!("`{}`", t.describe()),
        Low::Unit(_) => "`()`".into(),
        Low::Char(_) => "`char`".into(),
        Low::Term(_, t) | Low::RawVal { ty: t, .. } => format!("`{}`", t.describe()),
        Low::Lit(..) => "an integer literal".into(),
        Low::UntypedIf(..) => "an `if` of integer literals".into(),
    }
}

fn is_untyped(l: &Low) -> bool {
    matches!(l, Low::Lit(..) | Low::UntypedIf(..))
}

/// The term and the literal leaves of an untyped integer.
fn untyped_parts(l: Low) -> (String, Vec<(IntLit, Span)>) {
    match l {
        Low::Lit(v, s) => (int_lit(v), vec![(v, s)]),
        Low::UntypedIf(t, leaves) => (t, leaves),
        other => unreachable!("not an untyped integer: {other:?}"),
    }
}

/// Gives an untyped integer the type `ty`, range-checking its literals.
/// Every other lowered value is returned unchanged.
fn settle(l: Low, ty: &Ty) -> Result<Low, Diagnostic> {
    match l {
        Low::Lit(v, s) => lit_at(v, s, ty),
        Low::UntypedIf(t, leaves) => {
            if let Ty::Int(it) = ty {
                for (v, s) in leaves {
                    check_range(v, *it, s)?;
                }
            }
            Ok(Low::Int(t, ty.clone()))
        }
        other => Ok(other),
    }
}

fn check_range(v: IntLit, t: IntTy, span: Span) -> Result<(), Diagnostic> {
    if v.in_range(t) {
        Ok(())
    } else {
        Err(Diagnostic::new(
            "E_ANNEAL_SPEC_LITERAL_RANGE",
            span,
            format!("literal `{v}` is out of range for `{}`", t.rust_name()),
        ))
    }
}

fn lit_at(v: IntLit, span: Span, ty: &Ty) -> Result<Low, Diagnostic> {
    if let Ty::Int(t) = ty {
        check_range(v, *t, span)?;
    }
    Ok(Low::Int(int_lit(v), ty.clone()))
}

fn int_term(l: Low, span: Span, op: BinOp) -> Result<String, Diagnostic> {
    match l {
        Low::Int(t, _) => Ok(t),
        Low::Lit(v, _) => Ok(int_lit(v)),
        other => Err(type_error(
            span,
            format!("`{}` expects integers, found {}", op.rust(), describe(&other)),
        )),
    }
}

fn const_int_lit(e: &Expr) -> Option<IntLit> {
    match &e.kind {
        ExprKind::Int(v, _) => Some(IntLit::new(false, *v)),
        ExprKind::IntConst(t, c) => Some(int_const(*t, *c).0),
        ExprKind::Paren(inner) | ExprKind::Math(inner) => const_int_lit(inner),
        _ => None,
    }
}

fn is_nonzero_nat_lit(e: &Expr) -> bool {
    const_int_lit(e).is_some_and(|v| !v.neg && v.mag != 0)
}

fn can_guard_divisor(mut e: &Expr) -> bool {
    while let ExprKind::Paren(inner) | ExprKind::Math(inner) = &e.kind {
        e = inner;
    }
    !matches!(e.kind, ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Let { .. })
}

/// The lowered pieces of one specified function.
#[derive(Clone, Debug)]
pub struct LoweredFn {
    pub behavior_pre: Option<String>,
    pub safety_pre: Option<String>,
    pub post: Option<String>,
    pub max_steps: Option<String>,
    pub uses_pre_q: bool,
    pub uses_safety_q: bool,
    pub uses_post_q: bool,
    pub uses_post_out: bool,
    pub uses_max_steps_q: bool,
    pub terminates: bool,
    pub no_unwind: bool,
}

fn conj(parts: &[String]) -> Option<String> {
    match parts {
        [] => None,
        [one] => Some(one.clone()),
        many => Some(format!("({})", many.join(" ∧ "))),
    }
}

pub const DEFAULT_TERMINATES: bool = true;
pub const DEFAULT_NO_UNWIND: bool = true;

fn ty_has_nontrivial_invariant(ty: &Ty, models: &BTreeMap<String, CheckedModel>) -> bool {
    match ty {
        Ty::Adt { path, .. } => models.get(path).is_some_and(|m| m.has_nontrivial_inv),
        Ty::Ref { inner, .. } => ty_has_nontrivial_invariant(inner, models),
        Ty::Tuple(ts) => ts.iter().any(|t| ty_has_nontrivial_invariant(t, models)),
        Ty::Array(el, _) | Ty::Option(el) => ty_has_nontrivial_invariant(el, models),
        _ => false,
    }
}

fn auto_inv_prop_for_val(
    val_lean: &str,
    cm: &str,
    ty: &Ty,
    namespace: &str,
    models: &BTreeMap<String, CheckedModel>,
    uses: &Uses,
) -> Option<String> {
    match ty {
        Ty::Adt { path, .. } => {
            let m = models.get(path)?;
            if !m.has_nontrivial_inv {
                return None;
            }
            uses.models.borrow_mut().insert(path.clone());
            let wid = uses.fresh_id();
            let mb = format!("_inv{wid}__anneal");
            Some(format!(
                "(∃ ({mb} : {namespace}.Model_{}), \
                 Trusted.Framework.ModelView.decodeAt {namespace}.view_{} {val_lean} {cm} = some {mb} ∧ \
                 {namespace}.view_{}.inv {mb})",
                m.canon, m.canon, m.canon
            ))
        }
        Ty::Ref { inner, .. } => {
            let Ty::Adt { path, .. } = inner.as_ref() else { return None };
            let m = models.get(path)?;
            if !m.has_nontrivial_inv {
                return None;
            }
            uses.deref_v2.set(true);
            uses.models.borrow_mut().insert(path.clone());
            let did = uses.fresh_id();
            let wid = uses.fresh_id();
            let db = format!("_d{did}__anneal");
            let mb = format!("_inv{wid}__anneal");
            Some(format!(
                "(∃ ({db} : {VAL}), {namespace}.specDerefV2 {cm} {namespace}.ty_{} {val_lean} = some {db} ∧ \
                 (∃ ({mb} : {namespace}.Model_{}), \
                  Trusted.Framework.ModelView.decodeAt {namespace}.view_{} {db} {cm} = some {mb} ∧ \
                  {namespace}.view_{}.inv {mb}))",
                m.canon, m.canon, m.canon, m.canon
            ))
        }
        _ => None,
    }
}

fn ty_carries_mut_ref(ty: &Ty, models: &BTreeMap<String, CheckedModel>) -> bool {
    match ty {
        Ty::Ref { mutable: true, .. } => true,
        Ty::Ref { mutable: false, inner } => ty_carries_mut_ref(inner, models),
        Ty::Tuple(ts) => ts.iter().any(|t| ty_carries_mut_ref(t, models)),
        Ty::Array(el, _) | Ty::Option(el) => ty_carries_mut_ref(el, models),
        Ty::Adt { path, .. } => models.get(path).is_some_and(|m| match &m.carrier {
            ModelCarrier::Abbrev(inner) => ty_carries_mut_ref(inner, models),
            ModelCarrier::Struct(fs) => fs.iter().any(|(_, ft)| ty_carries_mut_ref(ft, models)),
            _ => false,
        }),
        _ => false,
    }
}

fn ty_has_drop_guard_adt(ty: &Ty) -> bool {
    match ty {
        Ty::Adt { .. } => true,
        Ty::Tuple(ts) => ts.iter().any(ty_has_drop_guard_adt),
        Ty::Array(el, _) | Ty::Option(el) => ty_has_drop_guard_adt(el),
        Ty::Result(ok, err) => ty_has_drop_guard_adt(ok) || ty_has_drop_guard_adt(err),
        // References (`&T` / `&mut T`) have trivial no-op drop glue even when
        // `T` is a modeled ADT.
        Ty::Ref { .. } | Ty::RawPtr { .. } => false,
        _ => false,
    }
}

fn record_uses_models_for_ty(ty: &Ty, uses: &Uses) {
    match ty {
        Ty::Adt { path, .. } => {
            uses.models.borrow_mut().insert(path.clone());
        }
        Ty::Ref { inner, .. }
        | Ty::RawPtr { inner, .. }
        | Ty::Slice(inner)
        | Ty::Array(inner, _)
        | Ty::Option(inner)
        | Ty::Seq(inner) => record_uses_models_for_ty(inner, uses),
        Ty::Tuple(ts) => ts.iter().for_each(|t| record_uses_models_for_ty(t, uses)),
        Ty::Result(a, b) => {
            record_uses_models_for_ty(a, uses);
            record_uses_models_for_ty(b, uses);
        }
        _ => {}
    }
}

fn lower_modifies_place(
    pl: &Expr,
    pspan: Span,
    f: &SpecFn,
    namespace: &str,
    models: &BTreeMap<String, CheckedModel>,
    uses: &Uses,
) -> Result<String, Diagnostic> {
    match &pl.kind {
        ExprKind::Ident(n) => {
            let Some((idx, p)) = f.params.iter().enumerate().find(|(_, p)| &p.name == n) else {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_UNKNOWN_IDENT",
                    pspan,
                    format!("cannot find parameter `{n}` in `modifies(...)`"),
                ));
            };
            if !ty_carries_mut_ref(&p.ty, models) {
                return Err(Diagnostic::new(
                    "E_ANNEAL_MODIFIES_NON_MUT_REF",
                    pspan,
                    format!("`modifies({n})` requires `{n}` to carry a `&mut` borrow"),
                ));
            }
            uses.q.set(true);
            uses.arg.set(true);
            uses.mut_spans.set(true);
            record_uses_models_for_ty(&p.ty, uses);
            Ok(format!(
                "({namespace}.specMutSpans ({}) (specArg _q__anneal {idx}))",
                mir_ty_expr(&p.ty, namespace, models)
            ))
        }
        ExprKind::Unary(UnOp::Deref, inner) | ExprKind::Paren(inner) => {
            lower_modifies_place(inner, pspan, f, namespace, models, uses)
        }
        ExprKind::Field(base, fld) => {
            if let ExprKind::Ident(n) = &base.kind {
                let Some((idx, p)) = f.params.iter().enumerate().find(|(_, p)| &p.name == n) else {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_UNKNOWN_IDENT",
                        pspan,
                        format!("cannot find parameter `{n}` in `modifies(...)`"),
                    ));
                };
                if let (Ty::Tuple(ts), Ok(fidx)) = (&p.ty, fld.parse::<usize>()) {
                    if fidx >= ts.len() {
                        return Err(type_error(
                            pspan,
                            format!(
                                "tuple index `.{fidx}` out of bounds for `{}`",
                                p.ty.describe()
                            ),
                        ));
                    }
                    let ety = &ts[fidx];
                    if !ty_carries_mut_ref(ety, models) {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_MODIFIES_NON_MUT_REF",
                            pspan,
                            format!(
                                "`modifies({n}.{fidx})` requires `.{fidx}` to carry a `&mut` borrow"
                            ),
                        ));
                    }
                    uses.q.set(true);
                    uses.arg.set(true);
                    uses.tuple_elem.set(true);
                    uses.mut_spans.set(true);
                    record_uses_models_for_ty(ety, uses);
                    return Ok(format!(
                        "({namespace}.specMutSpans ({}) \
                         ({namespace}.specTupleElem (specArg _q__anneal {idx}) {fidx}))",
                        mir_ty_expr(ety, namespace, models)
                    ));
                }
            }
            Err(Diagnostic::new(
                "E_ANNEAL_UNSUPPORTED_CLAUSE",
                pspan,
                "unsupported field place in `modifies(...)`",
            ))
        }
        _ => Err(Diagnostic::new(
            "E_ANNEAL_UNSUPPORTED_CLAUSE",
            pspan,
            "unsupported place expression in `modifies(...)`",
        )),
    }
}

fn bind_closure_return<'a>(
    binder: &ClosureBinder,
    ret_ty: &Ty,
    namespace: &str,
    span: Span,
    env: &mut Env<'a>,
) -> Result<Vec<String>, Diagnostic> {
    if *ret_ty == Ty::Never {
        return Err(Diagnostic::new(
            "E_ANNEAL_UNSUPPORTED_TYPE",
            span,
            "`-> !` functions never return normally, so return binders are unavailable",
        ));
    }
    let mut inserted = Vec::new();
    match binder {
        ClosureBinder::Single(b) => {
            if b.contains("__anneal") {
                return Err(Diagnostic::new(
                    "E_ANNEAL_RESERVED_PARAM_NAME",
                    span,
                    format!(
                        "`{b}` cannot name a return binder: identifiers containing `__anneal` \
                         are reserved by Anneal specification lowering"
                    ),
                )
                .help("rename the return binder"));
            }
            if b != "_" {
                if env.names.contains_key(b.as_str()) {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SHADOWING",
                        span,
                        format!("the return binder `{b}` shadows a parameter"),
                    ));
                }
                env.names.insert(b.clone(), Binding::Ret(ret_ty.clone()));
                inserted.push(b.clone());
            }
        }
        ClosureBinder::Tuple(bs) => {
            let Ty::Tuple(ts) = ret_ty else {
                return Err(type_error(
                    span,
                    format!(
                        "tuple return binder has {} elements, but function returns `{}`",
                        bs.len(),
                        ret_ty.describe()
                    ),
                ));
            };
            if ts.len() != bs.len() {
                return Err(type_error(
                    span,
                    format!(
                        "tuple return binder has {} elements, but function returns `{}`",
                        bs.len(),
                        ret_ty.describe()
                    ),
                ));
            }
            env.uses.out.set(true);
            env.uses.tuple_elem.set(true);
            let mut seen = BTreeSet::new();
            for (idx, (b_opt, ety)) in bs.iter().zip(ts.iter()).enumerate() {
                let Some(b) = b_opt else { continue };
                if b.contains("__anneal") {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_RESERVED_PARAM_NAME",
                        span,
                        format!(
                            "`{b}` cannot name a return binder: identifiers containing `__anneal` \
                             are reserved by Anneal specification lowering"
                        ),
                    )
                    .help("rename the return binder"));
                }
                if b == "_" {
                    continue;
                }
                if env.names.contains_key(b.as_str()) || !seen.insert(b.clone()) {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SHADOWING",
                        span,
                        format!("the return binder `{b}` shadows an existing parameter or binder"),
                    ));
                }
                env.names.insert(
                    b.clone(),
                    Binding::RawExpr(
                        format!("({namespace}.specTupleElem _ret__anneal {idx})"),
                        ety.clone(),
                    ),
                );
                inserted.push(b.clone());
            }
        }
    }
    Ok(inserted)
}

/// Checks and lowers one specified function.
pub fn lower_fn(
    f: &SpecFn,
    namespace: &str,
    crate_slug: Option<&str>,
    models: &BTreeMap<String, CheckedModel>,
    helpers: &BTreeMap<String, HelperSig>,
    runtime: &Uses,
) -> Result<LoweredFn, Vec<Diagnostic>> {
    let mut errors = Vec::new();
    let known_models: BTreeSet<String> = models.keys().cloned().collect();
    let mut resolved_params = Vec::with_capacity(f.params.len());
    for p in &f.params {
        if p.name.contains("__anneal") {
            errors.push(
                Diagnostic::new(
                    "E_ANNEAL_RESERVED_PARAM_NAME",
                    p.span,
                    format!(
                        "`{}` cannot name a specified parameter: identifiers containing \
                         `__anneal` are reserved by Anneal specification lowering",
                        p.name
                    ),
                )
                .help("rename the parameter"),
            );
        }
        match resolve_ty(&p.ty, &f.module, crate_slug, &known_models, p.span) {
            Ok(rty) => {
                let rp = Param { name: p.name.clone(), ty: rty, span: p.span };
                resolved_params.push(rp);
            }
            Err(d) => errors.push(d),
        }
    }
    let resolved_ret = match resolve_ty(&f.ret, &f.module, crate_slug, &known_models, f.sig_span) {
        Ok(rty) => rty,
        Err(d) => {
            errors.push(d);
            return Err(errors);
        }
    };
    if !errors.is_empty() {
        return Err(errors);
    }
    let mut f_resolved = f.clone();
    f_resolved.params = resolved_params;
    f_resolved.ret = resolved_ret;
    let f = &f_resolved;

    for p in &f.params {
        record_uses_models_for_ty(&p.ty, runtime);
    }
    record_uses_models_for_ty(&f.ret, runtime);

    let mut requires = Vec::new();
    let mut safety_only = Vec::new();
    let mut ensures = Vec::new();
    let mut modifies_places = Vec::new();
    let mut after_expiries = Vec::new();
    let mut no_auto_invariant = false;
    let (mut terminates, mut no_unwind) = (DEFAULT_TERMINATES, DEFAULT_NO_UNWIND);
    let mut terminates_claim: Option<&'static str> = None;
    let mut may_diverge_span: Option<Span> = None;
    let mut no_unwind_claim: Option<&'static str> = None;
    let mut may_unwind_claim: Option<(&'static str, Span)> = None;
    let mut max_steps: Option<(&Expr, Span)> = None;
    let mut targets = 0;
    let mut claims = 0;
    for c in &f.clauses {
        match &c.clause {
            Clause::Requires(e) => requires.push(e),
            Clause::SafetyRequires(e) => {
                if f.is_unsafe {
                    safety_only.push(e);
                } else {
                    errors.push(
                        Diagnostic::new(
                            "E_ANNEAL_SAFETY_REQUIRES_ON_SAFE_FN",
                            c.span,
                            "`safety_requires` on a safe function cannot excuse undefined \
                             behavior",
                        )
                        .help(
                            "a safe function must be free of undefined behavior on every \
                              input; use `requires` to restrict the behavioral domain",
                        ),
                    );
                }
            }
            Clause::Ensures { binder, body } => ensures.push((binder, body, c.span)),
            Clause::NoAutoInvariant => no_auto_invariant = true,
            Clause::Modifies(places) => {
                for (pl, pspan) in places {
                    modifies_places.push((pl, *pspan));
                }
            }
            Clause::AfterExpiry { binder, body } => after_expiries.push((binder, body, c.span)),
            Clause::MaxSteps(e) => {
                if max_steps.is_some() {
                    errors.push(Diagnostic::new(
                        "E_ANNEAL_DUPLICATE_CLAUSE",
                        c.span,
                        "at most one `max_steps` clause is allowed",
                    ));
                } else {
                    max_steps = Some((e, c.span));
                }
            }
            Clause::Effect(e) => match e {
                Effect::Total => {
                    (terminates, no_unwind) = (true, true);
                    terminates_claim.get_or_insert("total");
                    no_unwind_claim.get_or_insert("total");
                }
                Effect::Terminates => {
                    terminates = true;
                    terminates_claim.get_or_insert("terminates");
                }
                Effect::NoPanic => {
                    no_unwind = true;
                    no_unwind_claim.get_or_insert("no_panic");
                }
                Effect::NoUnwind => {
                    no_unwind = true;
                    no_unwind_claim.get_or_insert("no_unwind");
                }
                Effect::MayDiverge => {
                    terminates = false;
                    may_diverge_span.get_or_insert(c.span);
                }
                Effect::MayUnwind => {
                    no_unwind = false;
                    may_unwind_claim.get_or_insert(("may_unwind", c.span));
                }
                Effect::MayPanic => {
                    no_unwind = false;
                    may_unwind_claim.get_or_insert(("may_panic", c.span));
                }
            },
            Clause::Target(_) => {
                targets += 1;
                if targets > 1 {
                    errors.push(Diagnostic::new(
                        "E_ANNEAL_DUPLICATE_CLAUSE",
                        c.span,
                        "at most one `target` clause is allowed",
                    ));
                }
            }
            Clause::Claim(_) => {
                claims += 1;
                if claims > 1 {
                    errors.push(Diagnostic::new(
                        "E_ANNEAL_DUPLICATE_CLAUSE",
                        c.span,
                        "at most one `claim` clause is allowed",
                    ));
                }
            }
            Clause::Instantiate(_) => errors.push(Diagnostic::new(
                "E_ANNEAL_UNSUPPORTED_CLAUSE",
                c.span,
                "`instantiate` requires generic function lowering (`Phase 2a`)",
            )),
        }
    }
    let has_mut_inv_param = f.params.iter().any(|p| {
        matches!(&p.ty, Ty::Ref { mutable: true, inner } if ty_has_nontrivial_invariant(inner, models))
    });
    if has_mut_inv_param && !no_unwind {
        let span = may_unwind_claim.map_or(f.attr_span, |(_, s)| s);
        errors.push(Diagnostic::new(
            "E_ANNEAL_UNWIND_INVARIANT_UNSUPPORTED",
            span,
            "functions taking `&mut` parameters with type invariants require `no_unwind` (`--panic abort`)",
        ));
    }
    if let (Some(pos_name), Some(md_span)) = (terminates_claim, may_diverge_span) {
        errors.push(Diagnostic::new(
            "E_ANNEAL_CONFLICTING_EFFECTS",
            md_span,
            format!("`may_diverge` conflicts with `{pos_name}` in the same contract"),
        ));
    }
    if let (Some((_, ms_span)), Some(md_span)) = (max_steps, may_diverge_span) {
        let span = if terminates_claim.is_some() { ms_span } else { md_span };
        errors.push(Diagnostic::new(
            "E_ANNEAL_CONFLICTING_EFFECTS",
            span,
            "`max_steps` conflicts with `may_diverge` in the same contract",
        ));
    } else if max_steps.is_some() {
        terminates = true;
    }
    if let (Some(pos_name), Some((neg_name, mw_span))) = (no_unwind_claim, may_unwind_claim) {
        errors.push(Diagnostic::new(
            "E_ANNEAL_CONFLICTING_EFFECTS",
            mw_span,
            format!("`{neg_name}` conflicts with `{pos_name}` in the same contract"),
        ));
    }
    if f.ret == Ty::Never
        && terminates
        && no_unwind
        && requires.is_empty()
        && safety_only.is_empty()
    {
        errors.push(
            Diagnostic::new(
                "E_ANNEAL_UNSATISFIABLE_NEVER_EFFECTS",
                f.attr_span,
                "`-> !` function cannot return normally",
            )
            .help(
                "add `may_panic` (or `may_unwind`) for a panic sink, `may_diverge` for an \
                 infinite loop, or `requires`/`safety_requires` if entry is constrained",
            ),
        );
    }

    let mut facts = Vec::new();
    let pre_uses = Uses::default();
    let mut env =
        Env::for_fn(f, namespace, crate_slug, models, helpers, &pre_uses, "_q__anneal.callerMem");
    env.in_requires = true;
    let mut lower_all = |exprs: &[&Expr], env: &Env<'_>, facts: &mut Vec<String>| -> Vec<String> {
        let mut out = Vec::new();
        for e in exprs {
            match env.lower_prop(e, facts) {
                Ok(p) => {
                    env.collect_facts(e, facts);
                    out.push(p);
                }
                Err(d) => errors.push(d),
            }
        }
        out
    };
    let mut auto_entry_invs = Vec::new();
    if !no_auto_invariant {
        for (i, p) in f.params.iter().enumerate() {
            let arg_expr = format!("(specArg _q__anneal {i})");
            if let Some(inv_p) = auto_inv_prop_for_val(
                &arg_expr,
                "_q__anneal.callerMem",
                &p.ty,
                namespace,
                models,
                &pre_uses,
            ) {
                pre_uses.q.set(true);
                pre_uses.arg.set(true);
                auto_entry_invs.push(inv_p);
            }
        }
    }
    let safety_parts = lower_all(&safety_only, &env, &mut Vec::new());
    let safety_q = pre_uses.q.replace(false);
    let mut req_parts = auto_entry_invs;
    req_parts.extend(lower_all(&requires, &env, &mut facts));
    let pre_q = pre_uses.q.get();

    let post_uses = Uses::default();
    let mut post_env =
        Env::for_fn(f, namespace, crate_slug, models, helpers, &post_uses, "_mem__anneal");
    let mut post_parts = Vec::new();
    if !no_auto_invariant && f.ret != Ty::Never {
        if let Some(ret_inv) = auto_inv_prop_for_val(
            "_ret__anneal",
            "_mem__anneal",
            &f.ret,
            namespace,
            models,
            &post_uses,
        ) {
            post_uses.out.set(true);
            post_parts.push(ret_inv);
        }
        for (i, p) in f.params.iter().enumerate() {
            if matches!(p.ty, Ty::Ref { mutable: true, .. }) {
                let arg_expr = format!("(specArg _q__anneal {i})");
                if let Some(mut_inv) = auto_inv_prop_for_val(
                    &arg_expr,
                    "_mem__anneal",
                    &p.ty,
                    namespace,
                    models,
                    &post_uses,
                ) {
                    post_uses.q.set(true);
                    post_uses.arg.set(true);
                    post_parts.push(mut_inv);
                }
            }
        }
    }
    if !modifies_places.is_empty() {
        let mut mod_spans = Vec::with_capacity(modifies_places.len());
        for (pl, pspan) in &modifies_places {
            match lower_modifies_place(pl, *pspan, f, namespace, models, &post_uses) {
                Ok(sp) => mod_spans.push(sp),
                Err(d) => errors.push(d),
            }
        }
        if !mod_spans.is_empty() {
            let joined = mod_spans
                .into_iter()
                .reduce(|a, b| format!("(List.append {a} {b})"))
                .expect("non-empty modifies_places");
            post_parts.push(format!(
                "({namespace}.specCallerFrameOutside {joined} _q__anneal.callerMem _mem__anneal)"
            ));
        }
    }
    for (binder, body, span) in &ensures {
        let inserted = if let Some(b) = binder {
            match bind_closure_return(b, &f.ret, namespace, *span, &mut post_env) {
                Ok(ins) => ins,
                Err(d) => {
                    errors.push(d);
                    continue;
                }
            }
        } else {
            Vec::new()
        };
        match post_env.lower_prop(body, &mut facts.clone()) {
            Ok(p) => post_parts.push(p),
            Err(d) => errors.push(d),
        }
        for b in inserted {
            post_env.names.remove(b.as_str());
        }
    }
    if !after_expiries.is_empty() {
        let (_, _, first_span) = after_expiries[0];
        if ty_has_drop_guard_adt(&f.ret) {
            errors.push(Diagnostic::new(
                "E_ANNEAL_AFTER_EXPIRY_GUARD_UNSUPPORTED",
                first_span,
                "`after_expiry` does not support custom `Drop` guard return types",
            ));
        } else if !ty_carries_mut_ref(&f.ret, models) {
            errors.push(Diagnostic::new(
                "E_ANNEAL_AFTER_EXPIRY_GUARD_UNSUPPORTED",
                first_span,
                "`after_expiry` requires the return type to carry a `&mut` borrow",
            ));
        } else {
            let lender_spans: Vec<String> = f
                .params
                .iter()
                .enumerate()
                .filter(|(_, p)| ty_carries_mut_ref(&p.ty, models))
                .map(|(idx, p)| {
                    post_uses.q.set(true);
                    post_uses.arg.set(true);
                    post_uses.mut_spans.set(true);
                    record_uses_models_for_ty(&p.ty, &post_uses);
                    format!(
                        "({namespace}.specMutSpans ({}) (specArg _q__anneal {idx}))",
                        mir_ty_expr(&p.ty, namespace, models)
                    )
                })
                .collect();
            if lender_spans.is_empty() {
                errors.push(Diagnostic::new(
                    "E_ANNEAL_MODIFIES_NON_MUT_REF",
                    first_span,
                    "`after_expiry` requires at least one `&mut` lender parameter",
                ));
            } else {
                post_uses.out.set(true);
                post_uses.mut_spans.set(true);
                post_uses.after_expiry_frame.set(true);
                record_uses_models_for_ty(&f.ret, &post_uses);
                let ret_mir = mir_ty_expr(&f.ret, namespace, models);
                let w_ret = format!("({namespace}.specMutSpans ({ret_mir}) _ret__anneal)");
                let w_lenders = lender_spans
                    .into_iter()
                    .reduce(|a, b| format!("(List.append {a} {b})"))
                    .expect("non-empty lender_spans");
                post_parts.push(format!("({namespace}.specSpansContained {w_ret} {w_lenders})"));

                let mut exp_env = Env::for_fn(
                    f,
                    namespace,
                    crate_slug,
                    models,
                    helpers,
                    &post_uses,
                    "_cmAfter__anneal",
                );
                let mut exp_conjs = Vec::with_capacity(after_expiries.len());
                for (binder, body, span) in &after_expiries {
                    let inserted = if let Some(b) = binder {
                        match bind_closure_return(b, &f.ret, namespace, *span, &mut exp_env) {
                            Ok(ins) => ins,
                            Err(d) => {
                                errors.push(d);
                                continue;
                            }
                        }
                    } else {
                        Vec::new()
                    };
                    match exp_env.lower_prop(body, &mut facts.clone()) {
                        Ok(p) => exp_conjs.push(p),
                        Err(d) => errors.push(d),
                    }
                    for b in inserted {
                        exp_env.names.remove(b.as_str());
                    }
                }
                if !exp_conjs.is_empty() {
                    let exp_body = conj(&exp_conjs).expect("non-empty exp_conjs");
                    let ret_inv_guard = if !no_auto_invariant {
                        auto_inv_prop_for_val(
                            "_ret__anneal",
                            "_cmAfter__anneal",
                            &f.ret,
                            namespace,
                            models,
                            &post_uses,
                        )
                    } else {
                        None
                    };
                    let inner_imp = match ret_inv_guard {
                        Some(ri) => format!("{ri} → {exp_body}"),
                        None => exp_body,
                    };
                    post_parts.push(format!(
                        "(∀ (_cmAfter__anneal : CallerMemory), \
                         validCallerMemory _cmAfter__anneal = true → \
                         {namespace}.specAgreeOn ({namespace}.specSpansDiff {w_lenders} {w_ret}) \
                         ([] : List AllocId) \
                         _mem__anneal _cmAfter__anneal → \
                         refsValidInMem (entryMemoryWithCaller _cmAfter__anneal) ({ret_mir}) \
                         _ret__anneal = true → {inner_imp})"
                    ));
                }
            }
        }
    }
    runtime.merge_from(&pre_uses);
    runtime.merge_from(&post_uses);

    let steps_uses = Uses::default();
    let mut steps_env =
        Env::for_fn(f, namespace, crate_slug, models, helpers, &steps_uses, "_q__anneal.callerMem");
    steps_env.in_requires = true;
    let lowered_max_steps = match max_steps {
        Some((e, _)) => match steps_env.lower_nat(e, &mut facts.clone()) {
            Ok(t) => Some(t),
            Err(d) => {
                errors.push(d);
                None
            }
        },
        None => None,
    };
    runtime.merge_from(&steps_uses);
    if !errors.is_empty() {
        return Err(errors);
    }
    let behavior_pre = conj(&req_parts);
    let safety_pre = if f.is_unsafe {
        conj(&safety_parts.iter().chain(&req_parts).cloned().collect::<Vec<_>>())
    } else {
        None
    };
    Ok(LoweredFn {
        behavior_pre,
        safety_pre,
        post: conj(&post_parts),
        max_steps: lowered_max_steps,
        uses_pre_q: pre_q,
        uses_safety_q: safety_q || pre_q,
        uses_post_q: post_uses.q.get(),
        uses_post_out: post_uses.out.get(),
        uses_max_steps_q: steps_uses.q.get(),
        terminates,
        no_unwind,
    })
}

/// Checks and lowers one `#[anneal::pure]` helper (Mode A when `h.inline_exec`
/// is `true`, Mode B inside `external_spec!`).
pub fn lower_helper(
    h: &PureFn,
    namespace: &str,
    crate_slug: Option<&str>,
    models: &BTreeMap<String, CheckedModel>,
    helpers: &BTreeMap<String, HelperSig>,
    runtime: &Uses,
) -> Result<(LoweredHelper, HelperSig), Diagnostic> {
    let known_models: BTreeSet<String> = models.keys().cloned().collect();
    let mut rparams = Vec::with_capacity(h.params.len());
    for p in &h.params {
        if p.ty == Ty::Unit {
            return Err(type_error(p.span, "`()` parameters are not supported in helpers"));
        }
        if reserved_param_name(&p.name) {
            return Err(Diagnostic::new(
                "E_ANNEAL_RESERVED_PARAM_NAME",
                p.span,
                format!(
                    "`{}` cannot name a `#[anneal::pure]` helper parameter: it is reserved \
                     by the generated Lean",
                    p.name
                ),
            )
            .help("rename the parameter"));
        }
        let rty = resolve_ty(&p.ty, &h.module, crate_slug, &known_models, p.span)?;
        rparams.push(Param { name: p.name.clone(), ty: rty, span: p.span });
    }
    let rret = resolve_ty(&h.ret, &h.module, crate_slug, &known_models, h.span)?;
    let mut h_res = h.clone();
    h_res.params = rparams;
    h_res.ret = rret.clone();

    let env = Env::for_helper(&h_res, namespace, crate_slug, models, helpers, runtime);
    for p in &h_res.params {
        env.record_ty_models(&p.ty);
    }
    env.record_ty_models(&h_res.ret);

    let (body_lean, pre_lean) = if !h.inline_exec {
        // Mode B (`external_spec!`): preserve exact diagnostic wording and Lean
        // output of Profile v1 helpers.
        let mut hoisted = Vec::new();
        let mut wds = Vec::new();
        let mut low =
            env.lower_inner(&h_res.body, false, &mut Vec::new(), &mut hoisted, &mut wds)?;
        if !hoisted.is_empty() {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                h_res.body.span,
                "partial `@` / `*` dereference projections may only appear inside `bool` predicates",
            ));
        }
        if matches!(rret, Ty::Int(_) | Ty::Math) && is_untyped(&low) {
            low = settle(low, &rret)?;
        }
        let body = match (low, &rret) {
            (Low::Prop(p), Ty::Bool) => p,
            (Low::Int(t, Ty::Int(a)), Ty::Int(b)) if a == *b => t,
            (Low::Int(t, _), Ty::Math) => t,
            (Low::Lit(v, s), Ty::Int(b)) => {
                check_range(v, *b, s)?;
                int_lit(v)
            }
            (Low::Lit(v, _), Ty::Math) => int_lit(v),
            (Low::Char(c), Ty::Char) => c,
            (Low::Term(t, got), exp) if &got == exp => t,
            (low, ret) => {
                return Err(type_error(
                    h_res.body.span,
                    format!(
                        "helper `{}` returns `{}`, but its body has {}",
                        h.name,
                        ret.describe(),
                        describe(&low)
                    ),
                )
                .help(
                    "a mathematical result cannot be returned as a fixed-width integer implicitly",
                ));
            }
        };
        let wd = conj_true_absorb(&wds);
        (body, (wd != TRUE).then_some(wd))
    } else {
        // Mode A (inline crate `#[anneal::pure]`): checked Rust arithmetic +
        // `assert*!`/`unreachable!` hoisted into `pure_pre_<canon>`.
        let (body, wds) = env.lower_typed_value(&h_res.body, &rret)?;
        let wd = conj_true_absorb(&wds);
        (body, (wd != TRUE).then_some(wd))
    };

    let suffix = helper_decl_suffix(&h_res);
    let lean_name = helper_lean_name(namespace, &suffix);
    let lean_pre_name = pre_lean.as_ref().map(|_| format!("{namespace}.pure_pre_{suffix}"));

    // Synthesize `MirVerifiedEntry` for inline Mode-A `#[anneal::pure]` fns
    // (`§3.2.1`) when selected as verification targets!
    let mut temp_helpers = helpers.clone();
    let updated_sig = HelperSig {
        decl_suffix: suffix.clone(),
        lean_name: lean_name.clone(),
        lean_pre_name: lean_pre_name.clone(),
        params: h_res.params.iter().map(|p| p.ty.clone()).collect(),
        ret: rret.clone(),
        inline_exec: h_res.inline_exec,
    };
    temp_helpers.insert(h_res.path.clone(), updated_sig.clone());
    temp_helpers.insert(h_res.name.clone(), updated_sig.clone());

    let verified_entry = if h_res.inline_exec
        && h_res.params.iter().all(|p| !matches!(p.ty, Ty::Math | Ty::Seq(_) | Ty::Result(_, _)))
        && !matches!(rret, Ty::Math | Ty::Seq(_) | Ty::Result(_, _))
    {
        let call_args: Vec<Expr> = h_res
            .params
            .iter()
            .map(|p| {
                let id_expr = Expr { kind: ExprKind::Ident(p.name.clone()), span: p.span };
                if matches!(p.ty, Ty::Adt { .. } | Ty::Ref { .. } | Ty::Array(_, _)) {
                    Expr { kind: ExprKind::View(Box::new(id_expr)), span: p.span }
                } else {
                    id_expr
                }
            })
            .collect();
        let helper_call =
            Expr { kind: ExprKind::Call(h_res.path.clone(), call_args), span: h_res.span };
        let ret_id = Expr { kind: ExprKind::Ident("_res".into()), span: h_res.span };
        let ret_lhs = if matches!(rret, Ty::Adt { .. } | Ty::Ref { .. } | Ty::Array(_, _)) {
            Expr { kind: ExprKind::View(Box::new(ret_id)), span: h_res.span }
        } else {
            ret_id
        };
        let eq_op = if rret == Ty::Bool { BinOp::Iff } else { BinOp::Eq };
        let clauses = vec![crate::ast::SpannedClause {
            clause: Clause::Ensures {
                binder: Some(ClosureBinder::Single("_res".into())),
                body: Expr {
                    kind: ExprKind::Binary(eq_op, Box::new(ret_lhs), Box::new(helper_call.clone())),
                    span: h_res.span,
                },
            },
            span: h_res.span,
        }];
        let synth_fn = SpecFn {
            path: h_res.path.clone(),
            module: h_res.module.clone(),
            params: h_res.params.clone(),
            ret: rret,
            is_unsafe: false,
            clauses,
            vacuous_ok: None,
            claim: h_res.claim.clone(),
            external: false,
            sig_span: h_res.span,
            attr_span: h_res.span,
            file: h_res.file,
        };
        let mut no_pre_helpers = temp_helpers.clone();
        let mut self_no_pre = updated_sig.clone();
        self_no_pre.lean_pre_name = None;
        no_pre_helpers.insert(h_res.path.clone(), self_no_pre.clone());
        no_pre_helpers.insert(h_res.name.clone(), self_no_pre);
        if let Ok(mut lf) =
            lower_fn(&synth_fn, namespace, crate_slug, models, &no_pre_helpers, runtime)
        {
            if pre_lean.is_some() {
                let pre_u = Uses::default();
                let mut pre_env = Env::for_fn(
                    &synth_fn,
                    namespace,
                    crate_slug,
                    models,
                    &temp_helpers,
                    &pre_u,
                    "_q__anneal.callerMem",
                );
                pre_env.in_requires = true;
                let mut hoisted = Vec::new();
                let mut wds = Vec::new();
                if pre_env
                    .lower_inner(&helper_call, false, &mut Vec::new(), &mut hoisted, &mut wds)
                    .is_ok()
                {
                    let raw_pre = conj_true_absorb(&wds);
                    if raw_pre != TRUE {
                        let pre_prop = wrap_steps(raw_pre, &hoisted, Polarity::Precondition);
                        lf.uses_pre_q |= pre_u.q.get();
                        lf.uses_safety_q |= pre_u.q.get();
                        runtime.merge_from(&pre_u);
                        lf.behavior_pre = Some(match lf.behavior_pre {
                            Some(existing) => conj_true_absorb(&[pre_prop, existing]),
                            None => pre_prop,
                        });
                    }
                    Some((synth_fn, lf))
                } else {
                    None
                }
            } else {
                Some((synth_fn, lf))
            }
        } else {
            None
        }
    } else {
        None
    };

    Ok((LoweredHelper { decl_suffix: suffix, body_lean, pre_lean, verified_entry }, updated_sig))
}

/// Helper names called (directly) by `e`.
pub fn calls_in(e: &Expr, out: &mut Vec<String>) {
    match &e.kind {
        ExprKind::Call(n, args) => {
            out.push(n.clone());
            args.iter().for_each(|a| calls_in(a, out));
        }
        ExprKind::PathCall(segs, args) => {
            out.push(segs.join("::"));
            if let Some(last) = segs.last() {
                out.push(last.clone());
            }
            args.iter().for_each(|a| calls_in(a, out));
        }
        ExprKind::Unary(_, x)
        | ExprKind::Math(x)
        | ExprKind::Old(x)
        | ExprKind::Paren(x)
        | ExprKind::View(x)
        | ExprKind::Cast(x, _)
        | ExprKind::Field(x, _)
        | ExprKind::Quantifier { body: x, .. } => calls_in(x, out),
        ExprKind::Binary(_, a, b)
        | ExprKind::Index(a, b)
        | ExprKind::Assert { cond: a, body: b, .. } => {
            calls_in(a, out);
            calls_in(b, out);
        }
        ExprKind::Subslice(a, b, c) | ExprKind::If { cond: a, then_br: b, else_br: c } => {
            calls_in(a, out);
            calls_in(b, out);
            calls_in(c, out);
        }
        ExprKind::Let { val, body, .. } => {
            calls_in(val, out);
            calls_in(body, out);
        }
        ExprKind::MethodCall { recv, args, .. } => {
            calls_in(recv, out);
            args.iter().for_each(|a| calls_in(a, out));
        }
        ExprKind::Tuple(es) => es.iter().for_each(|x| calls_in(x, out)),
        ExprKind::StructLit { fields, .. } => fields.iter().for_each(|(_, x, _)| calls_in(x, out)),
        ExprKind::Match { scrutinee, arms } => {
            calls_in(scrutinee, out);
            arms.iter().for_each(|(_, x)| calls_in(x, out));
        }
        _ => {}
    }
}
