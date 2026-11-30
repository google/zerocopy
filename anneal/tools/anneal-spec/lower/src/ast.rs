// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Syntax trees shared by the inline-attribute and `external_spec!` forms.
//!
//! Both attachment forms produce the same [`SpecUnit`], so they lower through
//! the same checker and emitter to byte-identical `Spec.lean`.

use proc_macro2::Span;

/// Fixed-width Rust integer types admitted by Anneal specifications.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct IntTy {
    pub bits: u32,
    pub signed: bool,
    /// Whether the type is `usize`/`isize` (64 bits on the target).
    pub pointer_sized: bool,
}

impl IntTy {
    pub fn rust_name(self) -> String {
        match (self.signed, self.pointer_sized) {
            (false, true) => "usize".into(),
            (true, true) => "isize".into(),
            (false, false) => format!("u{}", self.bits),
            (true, false) => format!("i{}", self.bits),
        }
    }

    /// Lean `IntWidth` constructor (`.i8`..`.i128` or `.isize`).
    pub fn lean_width(self) -> &'static str {
        if self.pointer_sized {
            ".isize"
        } else {
            match self.bits {
                8 => ".i8",
                16 => ".i16",
                32 => ".i32",
                64 => ".i64",
                128 => ".i128",
                _ => unreachable!("unsupported integer bit width {}", self.bits),
            }
        }
    }

    /// The inclusive range of mathematical values the type represents.
    pub fn range(self) -> (i128, u128) {
        if self.signed {
            let half = 1u128 << (self.bits - 1);
            (if self.bits == 128 { i128::MIN } else { -(half as i128) }, half - 1)
        } else {
            (0, if self.bits == 128 { u128::MAX } else { (1u128 << self.bits) - 1 })
        }
    }
}

/// Types of specification expressions, parameters, models, and return values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    Bool,
    Unit,
    Char,
    /// A Rust machine integer. In ghost clauses (Mode B), arithmetic on it
    /// must say whether it wraps (`wrapping_*`) or is mathematical (`math`).
    Int(IntTy),
    /// An unbounded mathematical integer (`MathInt` or inside `math(...)`).
    Math,
    /// Never return type (`-> !`), valid as a specified function's output or
    /// uninhabited payload.
    Never,
    /// Mathematical sequence `Seq<T>` (`List M` in Lean).
    Seq(Box<Ty>),
    /// `Option<T>`.
    Option(Box<Ty>),
    /// `Result<T, E>`.
    Result(Box<Ty>, Box<Ty>),
    /// Non-unit tuple `(T0, T1, ...)`.
    Tuple(Vec<Ty>),
    /// Fixed-length array `[T; N]`.
    Array(Box<Ty>, usize),
    /// Unsized slice `[T]` (valid behind `&` / `&mut` / `*const` / `*mut`).
    Slice(Box<Ty>),
    /// Shared (`&T`) or mutable (`&mut T`) reference.
    Ref {
        mutable: bool,
        inner: Box<Ty>,
    },
    /// Raw pointer `*const T` or `*mut T`.
    RawPtr {
        mutable: bool,
        inner: Box<Ty>,
    },
    /// Nominal modeled ADT or path (`CastType`, `layout::CastType`, `IdSet`).
    Adt {
        path: String,
        args: Vec<Ty>,
    },
}

impl Ty {
    pub fn describe(&self) -> String {
        match self {
            Ty::Bool => "bool".into(),
            Ty::Unit => "()".into(),
            Ty::Char => "char".into(),
            Ty::Int(t) => t.rust_name(),
            Ty::Math => "math integer".into(),
            Ty::Never => "!".into(),
            Ty::Seq(t) => format!("Seq<{}>", t.describe()),
            Ty::Option(t) => format!("Option<{}>", t.describe()),
            Ty::Result(ok, err) => format!("Result<{}, {}>", ok.describe(), err.describe()),
            Ty::Tuple(ts) => {
                format!("({})", ts.iter().map(Ty::describe).collect::<Vec<_>>().join(", "))
            }
            Ty::Array(t, n) => format!("[{}; {n}]", t.describe()),
            Ty::Slice(t) => format!("[{}]", t.describe()),
            Ty::Ref { mutable: false, inner } => format!("&{}", inner.describe()),
            Ty::Ref { mutable: true, inner } => format!("&mut {}", inner.describe()),
            Ty::RawPtr { mutable: false, inner } => format!("*const {}", inner.describe()),
            Ty::RawPtr { mutable: true, inner } => format!("*mut {}", inner.describe()),
            Ty::Adt { path, args } if args.is_empty() => path.clone(),
            Ty::Adt { path, args } => {
                format!("{path}<{}>", args.iter().map(Ty::describe).collect::<Vec<_>>().join(", "))
            }
        }
    }

    pub fn is_integer(&self) -> bool {
        matches!(self, Ty::Int(_) | Ty::Math)
    }

    /// Whether `self` belongs to the scalar/unit Profile v1 type subset.
    pub fn is_scalar_v1(&self) -> bool {
        matches!(self, Ty::Bool | Ty::Unit | Ty::Int(_) | Ty::Math | Ty::Never)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Iff,
    Implies,
    Or,
    And,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    BitOr,
    BitXor,
    BitAnd,
    Shl,
    Shr,
    Concat,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

impl BinOp {
    pub fn rust(self) -> &'static str {
        match self {
            BinOp::Iff => "<==>",
            BinOp::Implies => "==>",
            BinOp::Or => "||",
            BinOp::And => "&&",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::BitOr => "|",
            BinOp::BitXor => "^",
            BinOp::BitAnd => "&",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
            BinOp::Concat => "++",
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Rem => "%",
        }
    }

    pub fn is_comparison(self) -> bool {
        matches!(self, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
    }

    pub fn is_arith(self) -> bool {
        matches!(self, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Not,
    Neg,
    Deref,
}

/// An integer associated constant that a specification may name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntConst {
    /// `T::MIN`, of type `T`.
    Min,
    /// `T::MAX`, of type `T`.
    Max,
    /// `T::BITS`, of type `u32`.
    Bits,
}

impl IntConst {
    pub fn rust_name(self) -> &'static str {
        match self {
            IntConst::Min => "MIN",
            IntConst::Max => "MAX",
            IntConst::Bits => "BITS",
        }
    }

    pub fn from_rust_name(name: &str) -> Option<Self> {
        match name {
            "MIN" => Some(IntConst::Min),
            "MAX" => Some(IntConst::Max),
            "BITS" => Some(IntConst::Bits),
            _ => None,
        }
    }
}

/// Pattern in a specification `match` arm.
#[derive(Clone, Debug)]
pub enum PatKind {
    Wildcard,
    Ident(String),
    Bool(bool),
    Int { neg: bool, val: u128, suffix: Option<IntTy> },
    Unit,
    Tuple(Vec<Pat>),
    Variant { path: Vec<String>, args: Vec<Pat> },
    Struct { path: Vec<String>, fields: Vec<(String, Pat, Span)>, rest: bool },
}

#[derive(Clone, Debug)]
pub struct Pat {
    pub kind: PatKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Bool(bool),
    /// An integer literal and its optional type suffix (`5u8`).
    Int(u128, Option<IntTy>),
    /// An integer associated constant such as `usize::MAX`, whose value is
    /// fixed by the target (64-bit `usize` and `isize`).
    IntConst(IntTy, IntConst),
    Char(char),
    Unit,
    Ident(String),
    /// Multi-segment path (`CastType::Prefix`, `Option::None`, `Self::Suffix`).
    Path(Vec<String>),
    /// Multi-segment call or variant constructor (`Option::Some(x)`,
    /// `m::f(x)`).
    PathCall(Vec<String>, Vec<Expr>),
    /// Named-field struct construction (`Point { x: 1, y: 2 }`).
    StructLit {
        path: Vec<String>,
        fields: Vec<(String, Expr, Span)>,
    },
    /// Non-unit tuple construction `(a, b, ...)`.
    Tuple(Vec<Expr>),
    Unary(UnOp, Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    /// `e as SpecTy`: numeric integer cast via `Trusted.MirSemantics.Ops`.
    Cast(Box<Expr>, Ty),
    /// `e@`: model view projection at the active memory snapshot.
    View(Box<Expr>),
    /// `e.field` or `e.0`: struct field or tuple element access.
    Field(Box<Expr>, String),
    /// `e.method(args...)`: `.wf()`, `.len()`, `.is_aligned(a)`, integer
    /// methods.
    MethodCall {
        recv: Box<Expr>,
        method: String,
        args: Vec<Expr>,
        method_span: Span,
    },
    /// `e[i]`: guarded `Seq` / array element index.
    Index(Box<Expr>, Box<Expr>),
    /// `e[lo..hi]`: guarded `Seq` / array subrange.
    Subslice(Box<Expr>, Box<Expr>, Box<Expr>),
    /// `name(args)`: a `#[anneal::pure]` helper, constructor, or intrinsic.
    Call(String, Vec<Expr>),
    /// `math(e)` or `math { e }`.
    Math(Box<Expr>),
    /// `old(e)`: evaluates `e` against entry snapshot `_q__anneal.callerMem`.
    Old(Box<Expr>),
    /// `let x = val; body`.
    Let {
        name: String,
        name_span: Span,
        ty: Option<Ty>,
        val: Box<Expr>,
        body: Box<Expr>,
    },
    /// `if cond { then_br } else { else_br }`.
    If {
        cond: Box<Expr>,
        then_br: Box<Expr>,
        else_br: Box<Expr>,
    },
    /// `match scrutinee { pat => body, ... }`.
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<(Pat, Expr)>,
    },
    /// `forall(|x: T, ...| body)` or `exists(|x: T, ...| body)`.
    Quantifier {
        is_forall: bool,
        binders: Vec<Param>,
        body: Box<Expr>,
    },
    /// Mode-A inline `#[anneal::pure]` guard statement (`assert!(cond); body`),
    /// lifted into `pure_pre_<canon>`.
    Assert {
        cond: Box<Expr>,
        body: Box<Expr>,
        assert_span: Span,
    },
    /// Mode-A inline `#[anneal::pure]` diverging branch (`unreachable!()`,
    /// `panic!(...)`), whose negated branch path condition lifts into
    /// `pure_pre_<canon>`.
    Unreachable,
    /// A parenthesized expression, kept so `(!a) == b` is distinguishable
    /// from the ambiguous `!a == b`.
    Paren(Box<Expr>),
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    Total,
    Terminates,
    NoPanic,
    NoUnwind,
    MayDiverge,
    MayUnwind,
    MayPanic,
}

/// Return-value binder pattern of `ensures(...)` or `after_expiry(...)`.
#[derive(Clone, Debug)]
pub enum ClosureBinder {
    /// Single identifier (`|ret|`).
    Single(String),
    /// Tuple destructuring (`|(l, r)|`, with `None` for `_` elements).
    Tuple(Vec<Option<String>>),
}

#[derive(Clone, Debug)]
pub enum Clause {
    /// `requires(P)`: the caller safety obligation on an `unsafe fn` and the
    /// behavioral domain on every function.
    Requires(Expr),
    /// `safety_requires(P)`: a caller safety obligation on an `unsafe fn`
    /// that does not restrict the behavioral domain.
    SafetyRequires(Expr),
    /// `ensures(|ret| Q)` or `ensures(|(a, b)| Q)`; `binder` is `None` for
    /// `|_|`, `||`, or a missing closure head.
    Ensures {
        binder: Option<ClosureBinder>,
        body: Expr,
    },
    /// `modifies(p1, p2, ...)`: mutable reference footprint places.
    Modifies(Vec<(Expr, Span)>),
    /// `after_expiry(|ret| Q)`, `after_expiry(|(a, b)| Q)`, or
    /// `after_expiry(Q)`.
    AfterExpiry {
        binder: Option<ClosureBinder>,
        body: Expr,
    },
    /// `no_auto_invariant`: suppresses automatic parameter/return model
    /// invariant injection on this function.
    NoAutoInvariant,
    Effect(Effect),
    /// `max_steps = E`: deterministic MIR small-step upper bound over entry
    /// arguments (counts abstract `Step` transitions, not wall-clock time).
    MaxSteps(Expr),
    /// `target = "path"`: overrides the derived item path.
    Target(String),
    /// `claim = "id"`: groups the item into the verification claim `id`
    /// instead of its singleton claim.
    Claim(String),
    /// `instantiate = [["u8"], ["u32"]]`: generic instantiations to verify.
    Instantiate(Vec<Vec<String>>),
}

#[derive(Clone, Debug)]
pub struct SpannedClause {
    pub clause: Clause,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Param {
    pub name: String,
    pub ty: Ty,
    pub span: Span,
}

/// Cardinality law selector for `#[anneal::model(card = ...)]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ModelCard {
    Multi,
    Singleton,
    Empty,
}

/// One named field in `#[anneal::model(fields(...))]` or a Rust struct.
#[derive(Clone, Debug)]
pub struct ModelField {
    pub name: String,
    pub ty: Ty,
    pub span: Span,
}

/// Custom `decode(|v[, cm]| ...)` or `decode_opt(|v[, cm]| ...)` axis.
#[derive(Clone, Debug)]
pub struct ModelDecode {
    pub val_param: String,
    pub cm_param: Option<String>,
    pub body: Expr,
    pub is_opt: bool,
    pub span: Span,
}

/// Parsed `#[anneal::model(...)]` configuration on a nominal `struct` or
/// `enum`.
#[derive(Clone, Debug)]
pub struct ModelSpec {
    pub card: Option<ModelCard>,
    pub ty_override: Option<Ty>,
    pub fields_override: Option<Vec<ModelField>>,
    pub decode: Option<ModelDecode>,
    pub claim: Option<String>,
    pub attr_span: Span,
}

/// Concrete Rust ADT representation shape of a modeled `struct` or `enum`.
#[derive(Clone, Debug)]
pub enum RustAdtShape {
    UnitStruct,
    TupleStruct(Vec<Ty>),
    NamedStruct(Vec<ModelField>),
    FieldlessEnum { repr_int: Option<IntTy>, variants: Vec<(String, Option<u128>)> },
    PayloadEnum { variants: Vec<(String, Vec<Ty>)> },
}

/// One `#[anneal::model]`-annotated nominal type (`struct` or `enum`),
/// together with any repeatable `#[anneal::invariant(Expr)]` attributes.
#[derive(Clone, Debug)]
pub struct ModelItem {
    /// Crate-relative `rust-path-v1` path without scheme (e.g.
    /// `layout::CastType`).
    pub path: String,
    /// Unqualified type identifier (`CastType`).
    pub name: String,
    /// Enclosing module segments (`["layout"]`).
    pub module: Vec<String>,
    pub shape: RustAdtShape,
    pub model: ModelSpec,
    /// `(expr, span)` in source attribute order.
    pub invariants: Vec<(Expr, Span)>,
    /// `Some(reason)` when `#[anneal::vacuous_ok(reason = ...)]` waives total
    /// singleton decoding (`O-3.1`).
    pub vacuous_ok: Option<String>,
    pub external: bool,
    pub span: Span,
    pub file: usize,
}

impl ModelItem {
    /// Optional standalone claim identifier when a unit lowers model laws
    /// directly without consumer functions (`claim = "..."` or `mangle_slug`).
    pub fn claim_id(&self) -> Option<String> {
        self.model.claim.clone()
    }
}

/// One specified function.
#[derive(Clone, Debug)]
pub struct SpecFn {
    /// The `rust-path-v1` item path (without the scheme prefix).
    pub path: String,
    pub module: Vec<String>,
    pub params: Vec<Param>,
    pub ret: Ty,
    pub is_unsafe: bool,
    pub clauses: Vec<SpannedClause>,
    /// `Some(reason)` when `#[anneal::vacuous_ok(reason = ...)]` waives the
    /// non-vacuity obligation.
    pub vacuous_ok: Option<String>,
    /// The `claim = "..."` clause, if any; see [`SpecFn::claim_id`].
    pub claim: Option<String>,
    /// Whether the item was declared in `anneal::external_spec!` rather than
    /// by an inline attribute on the function itself.
    pub external: bool,
    /// The span of the function signature.
    pub sig_span: Span,
    /// The span of the `anneal::spec(...)` attribute.
    pub attr_span: Span,
    /// Index of the source file the item came from.
    pub file: usize,
}

impl SpecFn {
    /// The verification claim the item belongs to: its `claim = "..."`
    /// clause, or else its singleton claim [`mangle_slug`]`(path)`.
    pub fn claim_id(&self) -> String {
        self.claim.clone().unwrap_or_else(|| mangle_slug(&self.path))
    }
}

/// The singleton claim identifier of item `path`: `<T as Tr>::f` becomes
/// `impl_Tr_for_T__f` (with `unit` for a `()` self type), `::` becomes `__`,
/// and any other character that cannot appear in a Lean identifier becomes
/// `_`. A result that does not start with a letter gets a `c_` prefix.
pub fn mangle_slug(path: &str) -> String {
    let mut out = mangle_path(path);
    if !out.starts_with(|c: char| c.is_ascii_alphabetic()) {
        out.insert_str(0, "c_");
    }
    out
}

fn mangle_path(path: &str) -> String {
    if path == "()" {
        return "unit".to_string();
    }
    let mut out = String::new();
    let mut rest = path;
    while !rest.is_empty() {
        if let Some(stripped) = rest.strip_prefix("::") {
            out.push_str("__");
            rest = stripped;
        } else if let Some(inner) = rest.strip_prefix('<').and_then(|r| {
            // `<T as Tr>`: the qualified self type of a trait impl item.
            let end = r.find('>')?;
            let (ty, tr) = r[..end].split_once(" as ")?;
            Some((ty.to_string(), tr.to_string(), &r[end + 1..]))
        }) {
            let (ty, tr, after) = inner;
            out.push_str(&format!("impl_{}_for_{}", mangle_path(&tr), mangle_path(&ty)));
            rest = after;
        } else {
            let c = rest.chars().next().expect("non-empty");
            out.push(if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' });
            rest = &rest[c.len_utf8()..];
        }
    }
    out
}

/// One `#[anneal::pure]` specification helper (Mode-A executable inline Rust
/// function when `inline_exec` is `true`, or Mode-B ghost helper inside
/// `external_spec!` when `inline_exec` is `false`).
#[derive(Clone, Debug)]
pub struct PureFn {
    /// Short helper name (`name`) or qualified path when disambiguated.
    pub name: String,
    /// Crate-relative `rust-path-v1` path (`m::helper` for inline items).
    pub path: String,
    pub module: Vec<String>,
    pub params: Vec<Param>,
    pub ret: Ty,
    pub body: Expr,
    /// `true` for inline crate `#[anneal::pure]` functions (Mode A: checked
    /// arithmetic, `assert*!`/`unreachable!` guards, emits `MirVerifiedEntry`
    /// when selected); `false` for `external_spec!` ghost helpers (Mode B).
    pub inline_exec: bool,
    pub claim: Option<String>,
    pub span: Span,
    /// Index of the source file the item came from.
    pub file: usize,
}

#[derive(Clone, Debug, Default)]
pub struct SpecUnit {
    pub models: Vec<ModelItem>,
    pub fns: Vec<SpecFn>,
    pub helpers: Vec<PureFn>,
}
