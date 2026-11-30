// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Parsing of specification clauses, expressions, models, invariants, and
//! attachment forms.
//!
//! Clause and specification expressions are parsed by a dedicated Pratt parser
//! over token trees rather than by `syn::Expr`, for two reasons: `==>`, `<==>`,
//! `++`, `e@`, and `forall`/`exists` are specification operators, and several
//! Rust spellings that `syn` accepts silently (eager `&` on `bool`, `!a == b`,
//! chained comparisons) must be rejected with a diagnostic.

use std::collections::BTreeSet;

use proc_macro2::{Delimiter, Spacing, Span, TokenStream, TokenTree};
use quote::ToTokens;
use syn::{
    parse::{Parse, ParseStream},
    spanned::Spanned,
    Attribute, Token,
};

use crate::{
    ast::{
        BinOp, Clause, ClosureBinder, Effect, Expr, ExprKind, IntConst, IntTy, ModelCard,
        ModelDecode, ModelField, ModelItem, ModelSpec, Param, Pat, PatKind, PureFn, RustAdtShape,
        SpannedClause, SpecFn, Ty, UnOp,
    },
    diag::Diagnostic,
};

/// Multi-character operators, longest first so matching is maximal munch.
const OPERATORS: &[&str] = &[
    "<==>", "==>", "<<=", ">>=", "==", "!=", "<=", ">=", "&&", "||", "<<", ">>", "++", "+=", "-=",
    "*=", "/=", "%=", "^=", "&=", "|=", "::", "->", "=>", "..", "<", ">", "=", "!", "&", "|", "^",
    "+", "-", "*", "/", "%", ".", ",", ";", ":", "?", "#", "@", "$", "~",
];

const ALL_ANNEAL_ATTRS: &[&str] =
    &["spec", "pure", "vacuous_ok", "model", "invariant", "trait_spec", "law", "lender_footprint"];

const ALL_ANNEAL_ITEMS: &[&str] = &[
    "spec",
    "pure",
    "vacuous_ok",
    "model",
    "invariant",
    "trait_spec",
    "law",
    "lender_footprint",
    "external_spec",
];

#[derive(Clone, Debug)]
enum Tok {
    Ident(String, Span),
    Lit(proc_macro2::Literal, Span),
    Op(String, Span),
    Group(Delimiter, TokenStream, Span),
}

impl Tok {
    fn span(&self) -> Span {
        match self {
            Tok::Ident(_, s) | Tok::Lit(_, s) | Tok::Op(_, s) | Tok::Group(_, _, s) => *s,
        }
    }

    fn is_op(&self, op: &str) -> bool {
        matches!(self, Tok::Op(o, _) if o == op)
    }
}

fn join(a: Span, b: Span) -> Span {
    a.join(b).unwrap_or(a)
}

/// Flattens a token stream, combining joint punctuation into operators.
fn tokenize(stream: TokenStream) -> Vec<Tok> {
    let mut out = Vec::new();
    let mut pending: Vec<(char, Span)> = Vec::new();
    let flush = |pending: &mut Vec<(char, Span)>, out: &mut Vec<Tok>| {
        let mut i = 0;
        while i < pending.len() {
            let rest: String = pending[i..].iter().map(|(c, _)| *c).collect();
            let len = OPERATORS
                .iter()
                .find(|op| rest.starts_with(**op))
                .map_or(1, |op| op.chars().count());
            let text: String = pending[i..i + len].iter().map(|(c, _)| *c).collect();
            let span = join(pending[i].1, pending[i + len - 1].1);
            out.push(Tok::Op(text, span));
            i += len;
        }
        pending.clear();
    };
    for tt in stream {
        match tt {
            TokenTree::Punct(p) => {
                pending.push((p.as_char(), p.span()));
                if p.spacing() == proc_macro2::Spacing::Alone {
                    flush(&mut pending, &mut out);
                }
            }
            other => {
                flush(&mut pending, &mut out);
                match other {
                    TokenTree::Ident(i) => out.push(Tok::Ident(i.to_string(), i.span())),
                    TokenTree::Literal(l) => {
                        let span = l.span();
                        out.push(Tok::Lit(l, span));
                    }
                    TokenTree::Group(g) => {
                        out.push(Tok::Group(g.delimiter(), g.stream(), g.span()))
                    }
                    TokenTree::Punct(_) => unreachable!(),
                }
            }
        }
    }
    flush(&mut pending, &mut out);
    out
}

fn binop(op: &str) -> Option<BinOp> {
    Some(match op {
        "<==>" => BinOp::Iff,
        "==>" => BinOp::Implies,
        "||" => BinOp::Or,
        "&&" => BinOp::And,
        "==" => BinOp::Eq,
        "!=" => BinOp::Ne,
        "<" => BinOp::Lt,
        "<=" => BinOp::Le,
        ">" => BinOp::Gt,
        ">=" => BinOp::Ge,
        "|" => BinOp::BitOr,
        "^" => BinOp::BitXor,
        "&" => BinOp::BitAnd,
        "<<" => BinOp::Shl,
        ">>" => BinOp::Shr,
        "++" => BinOp::Concat,
        "+" => BinOp::Add,
        "-" => BinOp::Sub,
        "*" => BinOp::Mul,
        "/" => BinOp::Div,
        "%" => BinOp::Rem,
        _ => return None,
    })
}

/// `(left, right)` binding powers. A larger right power than left makes an
/// operator left-associative; `==>` is right-associative.
fn binding_power(op: BinOp) -> (u8, u8) {
    match op {
        BinOp::Iff => (1, 2),
        BinOp::Implies => (4, 3),
        BinOp::Or => (5, 6),
        BinOp::And => (7, 8),
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => (9, 10),
        BinOp::BitOr => (11, 12),
        BinOp::BitXor => (13, 14),
        BinOp::BitAnd => (15, 16),
        BinOp::Shl | BinOp::Shr => (17, 18),
        BinOp::Add | BinOp::Sub | BinOp::Concat => (19, 20),
        BinOp::Mul | BinOp::Div | BinOp::Rem => (21, 22),
    }
}

const AS_BP: u8 = 23;
const PREFIX_BP: u8 = 24;

pub const INT_CONST_HELP: &str =
    "named paths in specifications must resolve to a modeled variant, `#[anneal::pure]` helper, \
     or integer constant `T::MIN`, `T::MAX`, or `T::BITS`";

struct ExprParser {
    toks: Vec<Tok>,
    pos: usize,
    end_span: Span,
    allow_struct_lit: bool,
}

impl ExprParser {
    fn new(stream: TokenStream, end_span: Span) -> Self {
        ExprParser { toks: tokenize(stream), pos: 0, end_span, allow_struct_lit: true }
    }

    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos)
    }

    fn next(&mut self) -> Option<Tok> {
        let t = self.toks.get(self.pos).cloned();
        self.pos += 1;
        t
    }

    fn parse_all(mut self) -> Result<Expr, Diagnostic> {
        let e = self.parse(0)?;
        if let Some(t) = self.peek() {
            return Err(unexpected(t));
        }
        Ok(e)
    }

    fn parse(&mut self, min_bp: u8) -> Result<Expr, Diagnostic> {
        let prefix = self.parse_prefix()?;
        let mut lhs = self.parse_postfix(prefix)?;
        loop {
            let Some(tok) = self.peek().cloned() else { break };
            if matches!(&tok, Tok::Ident(kw, _) if kw == "as") {
                if AS_BP < min_bp {
                    break;
                }
                self.pos += 1;
                let (cast_ty, ty_end) = self.parse_inline_spec_ty(tok.span())?;
                let span = join(lhs.span, ty_end);
                lhs = Expr { kind: ExprKind::Cast(Box::new(lhs), cast_ty), span };
                continue;
            }
            if matches!(&tok, Tok::Ident(kw, _) if kw == "else") {
                break;
            }
            if matches!(&tok, Tok::Group(Delimiter::Brace, _, _)) && !self.allow_struct_lit {
                break;
            }
            let Tok::Op(op, op_span) = &tok else { return Err(unexpected(&tok)) };
            if matches!(op.as_str(), "," | ";" | "=>") {
                break;
            }
            let Some(bin) = binop(op) else {
                return Err(match op.as_str() {
                    "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "^=" | "&=" | "|=" | "<<=" | ">>=" => {
                        Diagnostic::new(
                            "E_ANNEAL_IMPURE_SPEC_EXPR",
                            *op_span,
                            format!("assignment `{op}` is not allowed in a specification"),
                        )
                        .help("specifications are pure; compare with `==` instead")
                    }
                    _ => unexpected(&tok),
                });
            };
            if matches!(lhs.kind, ExprKind::If { .. }) {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    *op_span,
                    format!("an `if` expression must be parenthesized before `{op}`"),
                )
                .help(format!(
                    "parenthesize the expression that ends with the `if`, as in \
                     `(if c {{ a }} else {{ b }}) {op} ...` or `(x == if c {{ a }} else {{ b }}) {op} ...`"
                )));
            }
            let (l_bp, r_bp) = binding_power(bin);
            if l_bp < min_bp {
                break;
            }
            self.pos += 1;
            if bin.is_comparison() {
                if let ExprKind::Binary(prev, _, _) = &lhs.kind {
                    if prev.is_comparison() {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_CHAINED_COMPARISON",
                            *op_span,
                            "comparison operators cannot be chained",
                        )
                        .help("join the comparisons with `&&`"));
                    }
                }
                if matches!(bin, BinOp::Eq | BinOp::Ne) {
                    if let ExprKind::Unary(UnOp::Not, _) = &lhs.kind {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_AMBIGUOUS_NEGATION",
                            lhs.span,
                            format!("`!a {} b` negates only `a`, which is easy to misread", op),
                        )
                        .help(format!("write `(!a) {op} b` or `!(a {op} b)`")));
                    }
                }
            }
            let rhs = self.parse(r_bp)?;
            let span = join(lhs.span, rhs.span);
            lhs = Expr { kind: ExprKind::Binary(bin, Box::new(lhs), Box::new(rhs)), span };
        }
        Ok(lhs)
    }

    fn parse_postfix(&mut self, mut lhs: Expr) -> Result<Expr, Diagnostic> {
        loop {
            match self.peek().cloned() {
                Some(Tok::Op(op, s)) if op == "@" => {
                    self.pos += 1;
                    let span = join(lhs.span, s);
                    lhs = Expr { kind: ExprKind::View(Box::new(lhs)), span };
                }
                Some(Tok::Op(op, dot_span)) if op == "." => {
                    self.pos += 1;
                    match self.next() {
                        Some(Tok::Ident(name, id_span)) => {
                            if let Some(Tok::Group(Delimiter::Parenthesis, inner, gspan)) =
                                self.peek().cloned()
                            {
                                self.pos += 1;
                                let args = parse_args(inner, gspan)?;
                                let span = join(lhs.span, gspan);
                                lhs = Expr {
                                    kind: ExprKind::MethodCall {
                                        recv: Box::new(lhs),
                                        method: name,
                                        args,
                                        method_span: id_span,
                                    },
                                    span,
                                };
                            } else {
                                let span = join(lhs.span, id_span);
                                lhs = Expr { kind: ExprKind::Field(Box::new(lhs), name), span };
                            }
                        }
                        Some(Tok::Lit(lit, lspan)) => match syn::Lit::new(lit) {
                            syn::Lit::Int(i) if i.suffix().is_empty() => {
                                let span = join(lhs.span, lspan);
                                lhs = Expr {
                                    kind: ExprKind::Field(
                                        Box::new(lhs),
                                        i.base10_digits().to_string(),
                                    ),
                                    span,
                                };
                            }
                            syn::Lit::Float(f) if f.suffix().is_empty() => {
                                let digits = f.base10_digits();
                                let Some((a, b)) = digits.split_once('.') else {
                                    return Err(Diagnostic::new(
                                        "E_ANNEAL_SPEC_SYNTAX",
                                        lspan,
                                        "expected a field name or tuple index after `.`",
                                    ));
                                };
                                let span = join(lhs.span, lspan);
                                let first = Expr {
                                    kind: ExprKind::Field(Box::new(lhs), a.to_string()),
                                    span,
                                };
                                lhs = Expr {
                                    kind: ExprKind::Field(Box::new(first), b.to_string()),
                                    span,
                                };
                            }
                            _ => {
                                return Err(Diagnostic::new(
                                    "E_ANNEAL_SPEC_SYNTAX",
                                    lspan,
                                    "expected a field name or tuple index after `.`",
                                ));
                            }
                        },
                        other => {
                            let s = other.as_ref().map_or(dot_span, Tok::span);
                            return Err(Diagnostic::new(
                                "E_ANNEAL_SPEC_SYNTAX",
                                s,
                                "expected a field or method name after `.`",
                            ));
                        }
                    }
                }
                Some(Tok::Group(Delimiter::Bracket, inner, gspan)) => {
                    self.pos += 1;
                    let span = join(lhs.span, gspan);
                    if let Some((lo_ts, hi_ts)) = split_range_dots(inner.clone()) {
                        let lo = ExprParser::new(lo_ts, gspan).parse_all()?;
                        let hi = ExprParser::new(hi_ts, gspan).parse_all()?;
                        lhs = Expr {
                            kind: ExprKind::Subslice(Box::new(lhs), Box::new(lo), Box::new(hi)),
                            span,
                        };
                    } else {
                        let idx = ExprParser::new(inner, gspan).parse_all()?;
                        lhs = Expr { kind: ExprKind::Index(Box::new(lhs), Box::new(idx)), span };
                    }
                }
                _ => break,
            }
        }
        Ok(lhs)
    }

    fn parse_inline_spec_ty(&mut self, after_span: Span) -> Result<(Ty, Span), Diagnostic> {
        let Some(tok) = self.next() else {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                after_span,
                "expected a type after `as`",
            ));
        };
        match tok {
            Tok::Ident(name, s) => {
                if name == "MathInt" {
                    return Ok((Ty::Math, s));
                }
                if let Some(it) = int_ty(&name) {
                    return Ok((Ty::Int(it), s));
                }
                Err(Diagnostic::new(
                    "E_ANNEAL_UNSUPPORTED_TYPE",
                    s,
                    format!("unsupported cast target `{name}`"),
                )
                .help("cast targets must be fixed-width integer types or `MathInt`"))
            }
            other => Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                other.span(),
                "expected an integer type after `as`",
            )),
        }
    }

    fn parse_prefix(&mut self) -> Result<Expr, Diagnostic> {
        let Some(tok) = self.next() else {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                self.end_span,
                "expected an expression",
            ));
        };
        match tok {
            Tok::Op(op, span) if op == "!" || op == "-" || op == "*" => {
                let un = match op.as_str() {
                    "!" => UnOp::Not,
                    "-" => UnOp::Neg,
                    _ => UnOp::Deref,
                };
                let inner = self.parse(PREFIX_BP)?;
                let span = join(span, inner.span);
                Ok(Expr { kind: ExprKind::Unary(un, Box::new(inner)), span })
            }
            Tok::Op(op, span) if op == "&" => Err(Diagnostic::new(
                "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                span,
                "prefix `&` (taking a reference) is not supported in specifications",
            )),
            Tok::Lit(lit, span) => parse_literal(lit, span),
            Tok::Ident(name, span) => self.parse_ident(name, span),
            Tok::Group(Delimiter::Parenthesis, inner, span) => {
                if inner.is_empty() {
                    return Ok(Expr { kind: ExprKind::Unit, span });
                }
                let parts = split_commas_with_trailing(inner.clone());
                if parts.0.len() == 1 && !parts.1 {
                    let e = ExprParser::new(inner, span).parse_all()?;
                    Ok(Expr { kind: ExprKind::Paren(Box::new(e)), span })
                } else {
                    let elems: Result<Vec<Expr>, Diagnostic> =
                        parts.0.into_iter().map(|p| ExprParser::new(p, span).parse_all()).collect();
                    Ok(Expr { kind: ExprKind::Tuple(elems?), span })
                }
            }
            Tok::Group(Delimiter::Brace, _, span) => Err(Diagnostic::new(
                "E_ANNEAL_IMPURE_SPEC_EXPR",
                span,
                "bare block expressions are not allowed in a specification",
            )
            .help("use `let x = ...; ...`, `if ... { ... } else { ... }`, or `math { ... }`")),
            other => Err(unexpected(&other)),
        }
    }

    fn parse_ident(&mut self, name: String, span: Span) -> Result<Expr, Diagnostic> {
        match name.as_str() {
            "true" | "false" => {
                return Ok(Expr { kind: ExprKind::Bool(name == "true"), span });
            }
            "let" => return self.parse_let(span),
            "if" => return self.parse_if(span),
            "match" => return self.parse_match(span),
            "forall" | "exists" => return self.parse_quantifier(name == "forall", span),
            "loop" | "while" | "for" | "return" | "unsafe" | "async" | "move" => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_IMPURE_SPEC_EXPR",
                    span,
                    format!("`{name}` is not allowed in a specification"),
                ));
            }
            _ => {}
        }
        // Diverging macros (`unreachable!()`, `const_unreachable!()`,
        // `panic!(...)`) used in Mode-A `#[anneal::pure]` match/if arms.
        if matches!(name.as_str(), "unreachable" | "const_unreachable" | "panic")
            && self.peek().is_some_and(|t| t.is_op("!"))
        {
            self.pos += 1;
            let Some(Tok::Group(_, _, gspan)) = self.next() else {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    span,
                    format!("expected macro arguments after `{name}!`"),
                ));
            };
            return Ok(Expr { kind: ExprKind::Unreachable, span: join(span, gspan) });
        }

        if self.peek().is_some_and(|t| t.is_op("::")) {
            if let Some(t) = int_ty(&name) {
                return self.parse_int_const(t, span);
            }
            let mut segs = vec![name];
            let mut end = span;
            while self.peek().is_some_and(|t| t.is_op("::")) {
                let colons = self.next().expect("peeked `::`");
                match self.next() {
                    Some(Tok::Ident(seg, s)) => {
                        segs.push(seg);
                        end = s;
                    }
                    Some(other) => {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_SPEC_SYNTAX",
                            join(span, other.span()),
                            "expected an identifier after `::`",
                        ));
                    }
                    None => {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_SPEC_SYNTAX",
                            join(span, colons.span()),
                            "expected an identifier after `::`",
                        ));
                    }
                }
            }
            let full_path = join(span, end);
            return match self.peek().cloned() {
                Some(Tok::Group(Delimiter::Parenthesis, inner, gspan)) => {
                    self.pos += 1;
                    let args = parse_args(inner, gspan)?;
                    Ok(Expr { kind: ExprKind::PathCall(segs, args), span: join(full_path, gspan) })
                }
                Some(Tok::Group(Delimiter::Brace, inner, gspan)) if self.allow_struct_lit => {
                    self.pos += 1;
                    let fields = parse_struct_lit_fields(inner, gspan)?;
                    Ok(Expr {
                        kind: ExprKind::StructLit { path: segs, fields },
                        span: join(full_path, gspan),
                    })
                }
                _ => Ok(Expr { kind: ExprKind::Path(segs), span: full_path }),
            };
        }

        match self.peek().cloned() {
            Some(Tok::Group(Delimiter::Parenthesis, inner, gspan)) => {
                self.pos += 1;
                let full = join(span, gspan);
                let args = parse_args(inner, gspan)?;
                let one = |args: Vec<Expr>, what: &str| -> Result<Box<Expr>, Diagnostic> {
                    let mut args = args;
                    if args.len() != 1 {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_SPEC_SYNTAX",
                            full,
                            format!("`{what}` takes exactly one argument"),
                        ));
                    }
                    Ok(Box::new(args.remove(0)))
                };
                match name.as_str() {
                    "math" => Ok(Expr { kind: ExprKind::Math(one(args, "math")?), span: full }),
                    "old" => Ok(Expr { kind: ExprKind::Old(one(args, "old")?), span: full }),
                    _ => Ok(Expr { kind: ExprKind::Call(name, args), span: full }),
                }
            }
            Some(Tok::Group(Delimiter::Brace, _, gspan))
                if name == "math" && !self.allow_struct_lit =>
            {
                Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    join(span, gspan),
                    "`math { .. }` cannot appear in an `if` condition, where `{` opens the \
                     `then` branch",
                )
                .help("write `math(..)` instead"))
            }
            Some(Tok::Group(Delimiter::Brace, inner, gspan)) if name == "math" => {
                self.pos += 1;
                let e = ExprParser::new(inner, gspan).parse_all()?;
                Ok(Expr { kind: ExprKind::Math(Box::new(e)), span: join(span, gspan) })
            }
            Some(Tok::Group(Delimiter::Brace, inner, gspan))
                if self.allow_struct_lit && name.starts_with(|c: char| c.is_ascii_uppercase()) =>
            {
                self.pos += 1;
                let fields = parse_struct_lit_fields(inner, gspan)?;
                Ok(Expr {
                    kind: ExprKind::StructLit { path: vec![name], fields },
                    span: join(span, gspan),
                })
            }
            _ => Ok(Expr { kind: ExprKind::Ident(name), span }),
        }
    }

    fn parse_let(&mut self, let_span: Span) -> Result<Expr, Diagnostic> {
        let Some(Tok::Ident(name, name_span)) = self.next() else {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                let_span,
                "expected a variable identifier after `let`",
            ));
        };
        let ty = if self.peek().is_some_and(|t| t.is_op(":")) {
            self.pos += 1;
            let mut ty_toks = Vec::new();
            while let Some(t) = self.peek() {
                if t.is_op("=") {
                    break;
                }
                ty_toks.push(self.next().unwrap());
            }
            let ts = toks_to_stream(&ty_toks);
            let syn_ty: syn::Type = syn::parse2(ts)?;
            Some(parse_type(&syn_ty, None)?)
        } else {
            None
        };
        match self.next() {
            Some(t) if t.is_op("=") => {}
            other => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    other.as_ref().map_or(name_span, Tok::span),
                    "expected `=` in `let` binding",
                ));
            }
        }
        let val = self.parse(0)?;
        match self.next() {
            Some(t) if t.is_op(";") => {}
            other => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    other.as_ref().map_or(val.span, Tok::span),
                    "expected `;` after `let` initializer",
                ));
            }
        }
        let body = self.parse(0)?;
        let span = join(let_span, body.span);
        Ok(Expr {
            kind: ExprKind::Let { name, name_span, ty, val: Box::new(val), body: Box::new(body) },
            span,
        })
    }

    fn parse_if(&mut self, if_span: Span) -> Result<Expr, Diagnostic> {
        if let Some(Tok::Group(Delimiter::Brace, _, gspan)) = self.peek() {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                *gspan,
                "expected a condition after `if`",
            ));
        }
        if let Some(Tok::Ident(kw, lspan)) = self.peek() {
            if kw == "let" {
                return Err(Diagnostic::new(
                    "E_ANNEAL_IMPURE_SPEC_EXPR",
                    *lspan,
                    "`if let` is not allowed in a specification",
                ));
            }
        }
        let saved = self.allow_struct_lit;
        self.allow_struct_lit = false;
        let cond = self.parse(0);
        self.allow_struct_lit = saved;
        let cond = cond?;
        let Some(Tok::Group(Delimiter::Brace, then_inner, then_span)) = self.next() else {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                cond.span,
                "expected `{ ... }` after `if` condition",
            ));
        };
        let then_br = parse_branch_expr(then_inner, then_span)?;
        match self.peek() {
            Some(Tok::Ident(kw, _)) if kw == "else" => {
                self.pos += 1;
            }
            _ => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    join(if_span, then_span),
                    "`if` without `else`",
                )
                .help(
                    "a specification `if` is an expression, so it needs an `else` branch: \
                     `if c { a } else { b }`",
                ));
            }
        }
        let else_br = match self.next() {
            Some(Tok::Ident(kw, s)) if kw == "if" => self.parse_if(s)?,
            Some(Tok::Group(Delimiter::Brace, else_inner, else_span)) => {
                parse_branch_expr(else_inner, else_span)?
            }
            other => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    other.as_ref().map_or(then_span, Tok::span),
                    "expected `{ ... }` or `if` after `else`",
                ));
            }
        };
        let span = join(if_span, else_br.span);
        Ok(Expr {
            kind: ExprKind::If {
                cond: Box::new(cond),
                then_br: Box::new(then_br),
                else_br: Box::new(else_br),
            },
            span,
        })
    }

    fn parse_match(&mut self, match_span: Span) -> Result<Expr, Diagnostic> {
        let saved = self.allow_struct_lit;
        self.allow_struct_lit = false;
        let scrutinee = self.parse(0);
        self.allow_struct_lit = saved;
        let scrutinee = scrutinee?;
        let Some(Tok::Group(Delimiter::Brace, arms_inner, arms_span)) = self.next() else {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                scrutinee.span,
                "expected `{ ... }` match arms",
            ));
        };
        let arms = parse_match_arms(arms_inner, arms_span)?;
        if arms.is_empty() {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                arms_span,
                "`match` requires at least one arm",
            ));
        }
        let span = join(match_span, arms_span);
        Ok(Expr { kind: ExprKind::Match { scrutinee: Box::new(scrutinee), arms }, span })
    }

    fn parse_quantifier(&mut self, is_forall: bool, kw_span: Span) -> Result<Expr, Diagnostic> {
        let what = if is_forall { "forall" } else { "exists" };
        let Some(Tok::Group(Delimiter::Parenthesis, inner, gspan)) = self.next() else {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                kw_span,
                format!("expected `(|x: T| ...)` after `{what}`"),
            ));
        };
        let tts: Vec<TokenTree> = inner.into_iter().collect();
        let is_bar = |t: &TokenTree| matches!(t, TokenTree::Punct(p) if p.as_char() == '|');
        if !tts.first().is_some_and(is_bar) {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                gspan,
                format!("`{what}` expects a typed closure `|x: T| body`"),
            ));
        }
        // Scan up to the closing `|` outside `<...>`, `(...)`, `[...]`.
        let mut close_idx = None;
        let mut angle_depth = 0usize;
        for (idx, tt) in tts.iter().enumerate().skip(1) {
            match tt {
                TokenTree::Punct(p) if p.as_char() == '<' => angle_depth += 1,
                TokenTree::Punct(p) if p.as_char() == '>' => {
                    angle_depth = angle_depth.saturating_sub(1);
                }
                TokenTree::Punct(p) if p.as_char() == '|' && angle_depth == 0 => {
                    close_idx = Some(idx);
                    break;
                }
                _ => {}
            }
        }
        let Some(bar_end) = close_idx else {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                gspan,
                format!("unclosed binder list in `{what}`"),
            ));
        };
        let binder_stream: TokenStream = tts[1..bar_end].iter().cloned().collect();
        let binders = parse_typed_binders(binder_stream, gspan, what)?;
        if binders.is_empty() {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                gspan,
                format!("`{what}` requires at least one typed binder"),
            ));
        }
        let body_stream: TokenStream = tts[bar_end + 1..].iter().cloned().collect();
        let body = parse_expr(body_stream, gspan)?;
        let span = join(kw_span, gspan);
        Ok(Expr { kind: ExprKind::Quantifier { is_forall, binders, body: Box::new(body) }, span })
    }
    /// Parses the rest of `T::MIN`, `T::MAX`, or `T::BITS` after the integer
    /// type name `T`.
    fn parse_int_const(&mut self, t: IntTy, span: Span) -> Result<Expr, Diagnostic> {
        let colons = self.next().expect("caller peeked `::`");
        let (name, end) = match self.next() {
            Some(Tok::Ident(name, end)) => (name, end),
            Some(other) => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                    join(span, other.span()),
                    format!("unsupported `{}` path in specification", t.rust_name()),
                )
                .help(INT_CONST_HELP));
            }
            None => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    join(span, colons.span()),
                    "expected a constant name after `::`",
                )
                .help(INT_CONST_HELP));
            }
        };
        let full = join(span, end);
        let Some(c) = IntConst::from_rust_name(&name) else {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                full,
                format!("`{}::{name}` is not supported in specifications", t.rust_name()),
            )
            .help(INT_CONST_HELP));
        };
        match self.peek() {
            Some(tok) if tok.is_op("::") => Err(Diagnostic::new(
                "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                join(full, tok.span()),
                "paths after integer constants are not supported",
            )
            .help(INT_CONST_HELP)),
            Some(Tok::Group(Delimiter::Parenthesis, _, gspan)) => Err(Diagnostic::new(
                "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                join(full, *gspan),
                format!("`{}::{name}` is a constant, not a function", t.rust_name()),
            )
            .help(INT_CONST_HELP)),
            _ => Ok(Expr { kind: ExprKind::IntConst(t, c), span: full }),
        }
    }
}

fn toks_to_stream(toks: &[Tok]) -> TokenStream {
    let mut out = TokenStream::new();
    for t in toks {
        match t {
            Tok::Ident(s, span) => {
                out.extend([TokenTree::Ident(proc_macro2::Ident::new(s, *span))]);
            }
            Tok::Lit(l, _) => out.extend([TokenTree::Literal(l.clone())]),
            Tok::Op(op, span) => {
                let chars: Vec<char> = op.chars().collect();
                for (idx, &ch) in chars.iter().enumerate() {
                    let spacing =
                        if idx + 1 < chars.len() { Spacing::Joint } else { Spacing::Alone };
                    let mut p = proc_macro2::Punct::new(ch, spacing);
                    p.set_span(*span);
                    out.extend([TokenTree::Punct(p)]);
                }
            }
            Tok::Group(d, inner, span) => {
                let mut g = proc_macro2::Group::new(*d, inner.clone());
                g.set_span(*span);
                out.extend([TokenTree::Group(g)]);
            }
        }
    }
    out
}

fn split_range_dots(stream: TokenStream) -> Option<(TokenStream, TokenStream)> {
    let toks = tokenize(stream);
    let pos = toks.iter().position(|t| t.is_op(".."))?;
    Some((toks_to_stream(&toks[..pos]), toks_to_stream(&toks[pos + 1..])))
}

fn parse_struct_lit_fields(
    stream: TokenStream,
    span: Span,
) -> Result<Vec<(String, Expr, Span)>, Diagnostic> {
    let mut out = Vec::new();
    for part in split_commas(stream) {
        let toks = tokenize(part);
        match toks.as_slice() {
            [Tok::Ident(name, id_span)] => {
                out.push((
                    name.clone(),
                    Expr { kind: ExprKind::Ident(name.clone()), span: *id_span },
                    *id_span,
                ));
            }
            [Tok::Ident(name, id_span), sep, rest @ ..] if sep.is_op(":") && !rest.is_empty() => {
                let e = ExprParser {
                    toks: rest.to_vec(),
                    pos: 0,
                    end_span: span,
                    allow_struct_lit: true,
                }
                .parse_all()?;
                out.push((name.clone(), e, *id_span));
            }
            _ => {
                let s = toks.first().map_or(span, Tok::span);
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    s,
                    "expected `field: expr` or `field` in struct literal",
                ));
            }
        }
    }
    Ok(out)
}

fn parse_branch_expr(stream: TokenStream, span: Span) -> Result<Expr, Diagnostic> {
    // Allow `let` chains inside `{ ... }` branches; reject bare `{ a }` when
    // used outside `if`/`match` via `parse_prefix`.
    ExprParser::new(stream, span).parse_all()
}

fn parse_match_arms(stream: TokenStream, span: Span) -> Result<Vec<(Pat, Expr)>, Diagnostic> {
    let mut parser = ExprParser::new(stream, span);
    let mut arms = Vec::new();
    while parser.peek().is_some() {
        let pat_start = parser.pos;
        let arrow_pos =
            parser.toks[pat_start..].iter().position(|t| t.is_op("=>")).map(|p| pat_start + p);
        let Some(arrow) = arrow_pos else {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                parser.peek().map_or(span, Tok::span),
                "expected `=>` in `match` arm",
            ));
        };
        let pat = parse_pat(&parser.toks[pat_start..arrow], span)?;
        parser.pos = arrow + 1;
        let body = if let Some(Tok::Group(Delimiter::Brace, inner, gspan)) = parser.peek().cloned()
        {
            parser.pos += 1;
            parse_branch_expr(inner, gspan)?
        } else {
            parser.parse(0)?
        };
        if parser.peek().is_some_and(|t| t.is_op(",")) {
            parser.pos += 1;
        }
        arms.push((pat, body));
    }
    Ok(arms)
}

fn parse_pat(toks: &[Tok], fallback_span: Span) -> Result<Pat, Diagnostic> {
    let Some(first) = toks.first() else {
        return Err(Diagnostic::new("E_ANNEAL_SPEC_SYNTAX", fallback_span, "expected a pattern"));
    };
    let full_span = join(first.span(), toks.last().unwrap().span());
    match toks {
        [Tok::Ident(id, s)] if id == "_" => Ok(Pat { kind: PatKind::Wildcard, span: *s }),
        [Tok::Ident(id, s)] if id == "true" || id == "false" => {
            Ok(Pat { kind: PatKind::Bool(id == "true"), span: *s })
        }
        [Tok::Ident(id, s)] => {
            // Single uppercase identifier like `None` is treated in `check.rs`
            // as a 0-ary variant if it matches `None` or an enum variant, or as
            // a binder otherwise.
            Ok(Pat { kind: PatKind::Ident(id.clone()), span: *s })
        }
        [Tok::Lit(lit, s)] => match parse_literal(lit.clone(), *s)?.kind {
            ExprKind::Int(val, suffix) => {
                Ok(Pat { kind: PatKind::Int { neg: false, val, suffix }, span: *s })
            }
            ExprKind::Bool(b) => Ok(Pat { kind: PatKind::Bool(b), span: *s }),
            _ => Err(Diagnostic::new("E_ANNEAL_SPEC_SYNTAX", *s, "unsupported literal pattern")),
        },
        [Tok::Op(op, _), Tok::Lit(lit, lspan)] if op == "-" => {
            match parse_literal(lit.clone(), *lspan)?.kind {
                ExprKind::Int(val, suffix) => {
                    Ok(Pat { kind: PatKind::Int { neg: true, val, suffix }, span: full_span })
                }
                _ => Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    full_span,
                    "expected integer literal after `-` in pattern",
                )),
            }
        }
        [Tok::Group(Delimiter::Parenthesis, inner, gspan)] => {
            if inner.is_empty() {
                return Ok(Pat { kind: PatKind::Unit, span: *gspan });
            }
            let parts = split_commas_with_trailing(inner.clone());
            if parts.0.len() == 1 && !parts.1 {
                parse_pat(&tokenize(inner.clone()), *gspan)
            } else {
                let elems: Result<Vec<Pat>, Diagnostic> =
                    parts.0.into_iter().map(|p| parse_pat(&tokenize(p), *gspan)).collect();
                Ok(Pat { kind: PatKind::Tuple(elems?), span: *gspan })
            }
        }
        _ => {
            // Path, tuple-variant `Path(p0, ...)`, or struct pattern
            // `Path { f, .. }`.
            let mut idx = 0;
            let mut segs = Vec::new();
            while let Some(Tok::Ident(seg, _)) = toks.get(idx) {
                segs.push(seg.clone());
                idx += 1;
                if toks.get(idx).is_some_and(|t| t.is_op("::")) {
                    idx += 1;
                } else {
                    break;
                }
            }
            if segs.is_empty() {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    full_span,
                    "unsupported `match` pattern",
                ));
            }
            match &toks[idx..] {
                [] => Ok(Pat {
                    kind: PatKind::Variant { path: segs, args: Vec::new() },
                    span: full_span,
                }),
                [Tok::Group(Delimiter::Parenthesis, inner, gspan)] => {
                    let args: Result<Vec<Pat>, Diagnostic> = split_commas(inner.clone())
                        .into_iter()
                        .map(|p| parse_pat(&tokenize(p), *gspan))
                        .collect();
                    Ok(Pat { kind: PatKind::Variant { path: segs, args: args? }, span: full_span })
                }
                [Tok::Group(Delimiter::Brace, inner, gspan)] => {
                    let mut fields = Vec::new();
                    let mut rest = false;
                    for part in split_commas(inner.clone()) {
                        let ftoks = tokenize(part);
                        match ftoks.as_slice() {
                            [t] if t.is_op("..") => rest = true,
                            [Tok::Ident(f, fspan)] => fields.push((
                                f.clone(),
                                Pat { kind: PatKind::Ident(f.clone()), span: *fspan },
                                *fspan,
                            )),
                            [Tok::Ident(f, fspan), sep, sub @ ..]
                                if sep.is_op(":") && !sub.is_empty() =>
                            {
                                fields.push((f.clone(), parse_pat(sub, *gspan)?, *fspan));
                            }
                            _ => {
                                return Err(Diagnostic::new(
                                    "E_ANNEAL_SPEC_SYNTAX",
                                    *gspan,
                                    "malformed struct pattern field",
                                ));
                            }
                        }
                    }
                    Ok(Pat { kind: PatKind::Struct { path: segs, fields, rest }, span: full_span })
                }
                _ => Err(Diagnostic::new("E_ANNEAL_SPEC_SYNTAX", full_span, "malformed pattern")),
            }
        }
    }
}

fn parse_typed_binders(
    stream: TokenStream,
    span: Span,
    what: &str,
) -> Result<Vec<Param>, Diagnostic> {
    let mut params = Vec::new();
    let mut seen = BTreeSet::new();
    for part in split_commas(stream) {
        let toks = tokenize(part);
        let [Tok::Ident(name, id_span), sep, ty_toks @ ..] = toks.as_slice() else {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                toks.first().map_or(span, Tok::span),
                format!("`{what}` binders must have explicit types (`|x: T| ...`)"),
            ));
        };
        if !sep.is_op(":") || ty_toks.is_empty() {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                *id_span,
                format!("`{what}` binders must have explicit types (`|x: T| ...`)"),
            ));
        }
        if !seen.insert(name.clone()) {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                *id_span,
                format!("duplicate binder `{name}` in `{what}`"),
            ));
        }
        let syn_ty: syn::Type = syn::parse2(toks_to_stream(ty_toks))?;
        let ty = parse_type(&syn_ty, None)?;
        params.push(Param { name: name.clone(), ty, span: *id_span });
    }
    Ok(params)
}

fn unexpected(t: &Tok) -> Diagnostic {
    let what = match t {
        Tok::Ident(s, _) | Tok::Op(s, _) => format!("`{s}`"),
        Tok::Lit(l, _) => format!("`{l}`"),
        Tok::Group(..) => "group".to_string(),
    };
    Diagnostic::new("E_ANNEAL_SPEC_SYNTAX", t.span(), format!("unexpected {what}"))
}

/// Splits `stream` at top-level commas (outside `<...>`, `(...)`, `[...]`,
/// `{...}`), also returning whether a trailing comma was present.
fn split_commas_with_trailing(stream: TokenStream) -> (Vec<TokenStream>, bool) {
    let mut parts = vec![TokenStream::new()];
    let mut angle_depth = 0usize;
    let mut trailing = false;
    for tt in stream {
        match &tt {
            TokenTree::Punct(p) if p.as_char() == '<' => {
                angle_depth += 1;
                trailing = false;
                parts.last_mut().unwrap().extend([tt]);
            }
            TokenTree::Punct(p) if p.as_char() == '>' && angle_depth > 0 => {
                angle_depth -= 1;
                trailing = false;
                parts.last_mut().unwrap().extend([tt]);
            }
            TokenTree::Punct(p) if p.as_char() == ',' && angle_depth == 0 => {
                trailing = true;
                parts.push(TokenStream::new());
            }
            _ => {
                trailing = false;
                parts.last_mut().unwrap().extend([tt]);
            }
        }
    }
    if parts.last().is_some_and(TokenStream::is_empty) {
        parts.pop();
    }
    (parts, trailing)
}

/// Splits `stream` at top-level commas.
fn split_commas(stream: TokenStream) -> Vec<TokenStream> {
    split_commas_with_trailing(stream).0
}

fn parse_args(stream: TokenStream, span: Span) -> Result<Vec<Expr>, Diagnostic> {
    split_commas(stream).into_iter().map(|part| ExprParser::new(part, span).parse_all()).collect()
}

fn parse_literal(lit: proc_macro2::Literal, span: Span) -> Result<Expr, Diagnostic> {
    match syn::Lit::new(lit) {
        syn::Lit::Bool(b) => Ok(Expr { kind: ExprKind::Bool(b.value), span }),
        syn::Lit::Char(c) => Ok(Expr { kind: ExprKind::Char(c.value()), span }),
        syn::Lit::Int(i) => {
            let value = i.base10_parse::<u128>().map_err(|e| {
                Diagnostic::new("E_ANNEAL_SPEC_SYNTAX", span, format!("invalid integer: {e}"))
            })?;
            let suffix = match i.suffix() {
                "" => None,
                s => Some(int_ty(s).ok_or_else(|| {
                    Diagnostic::new(
                        "E_ANNEAL_UNSUPPORTED_TYPE",
                        span,
                        format!("unsupported integer suffix `{s}`"),
                    )
                })?),
            };
            Ok(Expr { kind: ExprKind::Int(value, suffix), span })
        }
        _ => Err(Diagnostic::new(
            "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
            span,
            "unsupported literal in specification",
        )),
    }
}

/// Parses an expression from a token stream.
pub fn parse_expr(stream: TokenStream, span: Span) -> Result<Expr, Diagnostic> {
    ExprParser::new(stream, span).parse_all()
}

pub fn int_ty(name: &str) -> Option<IntTy> {
    match name {
        "u8" => Some(IntTy { bits: 8, signed: false, pointer_sized: false }),
        "u16" => Some(IntTy { bits: 16, signed: false, pointer_sized: false }),
        "u32" => Some(IntTy { bits: 32, signed: false, pointer_sized: false }),
        "u64" => Some(IntTy { bits: 64, signed: false, pointer_sized: false }),
        "u128" => Some(IntTy { bits: 128, signed: false, pointer_sized: false }),
        "usize" => Some(IntTy { bits: 64, signed: false, pointer_sized: true }),
        "i8" => Some(IntTy { bits: 8, signed: true, pointer_sized: false }),
        "i16" => Some(IntTy { bits: 16, signed: true, pointer_sized: false }),
        "i32" => Some(IntTy { bits: 32, signed: true, pointer_sized: false }),
        "i64" => Some(IntTy { bits: 64, signed: true, pointer_sized: false }),
        "i128" => Some(IntTy { bits: 128, signed: true, pointer_sized: false }),
        "isize" => Some(IntTy { bits: 64, signed: true, pointer_sized: true }),
        _ => None,
    }
}

/// Parses the arguments of one `anneal::spec(...)` attribute.
pub fn parse_clauses(stream: TokenStream, span: Span) -> Result<Vec<SpannedClause>, Diagnostic> {
    let mut clauses = Vec::new();
    for part in split_commas(stream) {
        let toks = tokenize(part.clone());
        let Some(Tok::Ident(name, name_span)) = toks.first().cloned() else {
            let s = toks.first().map_or(span, Tok::span);
            return Err(Diagnostic::new("E_ANNEAL_SPEC_SYNTAX", s, "expected a clause name"));
        };
        let clause_span = toks.iter().map(Tok::span).fold(name_span, join);
        let effect = |e| Ok(Clause::Effect(e));
        let clause: Result<Clause, Diagnostic> = match (name.as_str(), &toks[1..]) {
            ("total", []) => effect(Effect::Total),
            ("terminates", []) => effect(Effect::Terminates),
            ("no_panic", []) => effect(Effect::NoPanic),
            ("no_unwind", []) => effect(Effect::NoUnwind),
            ("may_diverge", []) => effect(Effect::MayDiverge),
            ("may_unwind", []) => effect(Effect::MayUnwind),
            ("may_panic", []) => effect(Effect::MayPanic),
            ("no_auto_invariant", []) => Ok(Clause::NoAutoInvariant),
            ("no_abort", _) => Err(Diagnostic::new(
                "E_ANNEAL_UNSUPPORTED_CLAUSE",
                name_span,
                "`no_abort` is not supported: every contract already rules out aborting",
            )),
            ("target", [eq, Tok::Lit(lit, lspan)]) if eq.is_op("=") => {
                match syn::Lit::new(lit.clone()) {
                    syn::Lit::Str(s) => Ok(Clause::Target(s.value())),
                    _ => Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        *lspan,
                        "`target` takes a string literal",
                    )),
                }
            }
            ("claim", [eq, Tok::Lit(lit, lspan)]) if eq.is_op("=") => {
                match syn::Lit::new(lit.clone()) {
                    syn::Lit::Str(s) => Ok(Clause::Claim(s.value())),
                    _ => Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        *lspan,
                        "`claim` takes a string literal",
                    )),
                }
            }
            ("instantiate", [eq, Tok::Group(Delimiter::Bracket, inner, g)]) if eq.is_op("=") => {
                parse_instantiate(inner.clone(), *g).map(Clause::Instantiate)
            }
            ("requires", [Tok::Group(Delimiter::Parenthesis, inner, g)]) => {
                parse_expr(inner.clone(), *g).map(Clause::Requires)
            }
            ("safety_requires", [Tok::Group(Delimiter::Parenthesis, inner, g)]) => {
                parse_expr(inner.clone(), *g).map(Clause::SafetyRequires)
            }
            ("ensures", [Tok::Group(Delimiter::Parenthesis, inner, g)]) => {
                parse_closure_clause(inner.clone(), *g)
                    .map(|(binder, body)| Clause::Ensures { binder, body })
            }
            ("after_expiry", [Tok::Group(Delimiter::Parenthesis, inner, g)]) => {
                parse_closure_clause(inner.clone(), *g)
                    .map(|(binder, body)| Clause::AfterExpiry { binder, body })
            }
            ("modifies", [Tok::Group(Delimiter::Parenthesis, inner, g)]) => {
                let parts = split_commas(inner.clone());
                if parts.is_empty() {
                    Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        *g,
                        "`modifies(...)` requires at least one place",
                    ))
                } else {
                    let places: Result<Vec<(Expr, Span)>, Diagnostic> = parts
                        .into_iter()
                        .map(|p| {
                            let e = parse_expr(p, *g)?;
                            let s = e.span;
                            Ok((e, s))
                        })
                        .collect();
                    places.map(Clause::Modifies)
                }
            }
            ("max_steps", [eq, rest @ ..]) if eq.is_op("=") => {
                if rest.is_empty() {
                    Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        eq.span(),
                        "expected an expression",
                    )
                    .help("write `max_steps = <expr>`"))
                } else {
                    ExprParser {
                        toks: rest.to_vec(),
                        pos: 0,
                        end_span: clause_span,
                        allow_struct_lit: true,
                    }
                    .parse_all()
                    .map(Clause::MaxSteps)
                }
            }
            (
                "cases" | "ensures_err" | "ensures_unwind" | "unwinds_if" | "decreases" | "witness"
                | "must_reject",
                _,
            ) => Err(Diagnostic::new(
                "E_ANNEAL_UNSUPPORTED_CLAUSE",
                name_span,
                format!("`{name}` is not supported by the specification lowering yet"),
            )),
            (
                "requires" | "safety_requires" | "ensures" | "after_expiry" | "modifies"
                | "no_auto_invariant" | "total" | "terminates" | "no_panic" | "no_unwind"
                | "may_diverge" | "may_unwind" | "may_panic" | "max_steps" | "target" | "claim"
                | "instantiate",
                _,
            ) => {
                let mut d = Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    clause_span,
                    format!("malformed `{name}` clause"),
                );
                if name == "max_steps" {
                    d = d.help("write `max_steps = <expr>`");
                }
                Err(d)
            }
            _ => Err(Diagnostic::new(
                "E_ANNEAL_UNKNOWN_CLAUSE",
                name_span,
                format!("unknown specification clause `{name}`"),
            )),
        };
        clauses.push(SpannedClause { clause: clause?, span: clause_span });
    }
    Ok(clauses)
}

/// Parses `#[anneal::model(...)]` axes (`card`, `ty`, `fields`, `decode`,
/// `decode_opt`, `claim`).
pub fn parse_model_axes(stream: TokenStream, span: Span) -> Result<ModelSpec, Diagnostic> {
    let mut out = ModelSpec {
        card: None,
        ty_override: None,
        fields_override: None,
        decode: None,
        claim: None,
        attr_span: span,
    };
    if stream.is_empty() {
        return Ok(out);
    }
    for part in split_commas(stream) {
        let toks = tokenize(part);
        let Some(Tok::Ident(axis, axis_span)) = toks.first().cloned() else {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                toks.first().map_or(span, Tok::span),
                "expected a `#[anneal::model]` axis",
            ));
        };
        let axis_full = toks.iter().map(Tok::span).fold(axis_span, join);
        match (axis.as_str(), &toks[1..]) {
            ("card", [eq, Tok::Ident(c, cspan)]) if eq.is_op("=") => {
                if out.card.is_some() {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_DUPLICATE_CLAUSE",
                        axis_full,
                        "duplicate `card` axis in `#[anneal::model]`",
                    ));
                }
                out.card = Some(match c.as_str() {
                    "multi" => ModelCard::Multi,
                    "singleton" => ModelCard::Singleton,
                    "empty" => ModelCard::Empty,
                    _ => {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_SPEC_SYNTAX",
                            *cspan,
                            format!(
                                "unknown model cardinality `{c}`; expected `multi`, `singleton`, \
                                 or `empty`"
                            ),
                        ));
                    }
                });
            }
            ("ty", [eq, rest @ ..]) if eq.is_op("=") && !rest.is_empty() => {
                if out.ty_override.is_some() || out.fields_override.is_some() {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_DUPLICATE_CLAUSE",
                        axis_full,
                        "`ty = ...` and `fields(...)` are mutually exclusive and may appear at \
                         most once",
                    ));
                }
                let syn_ty: syn::Type = syn::parse2(toks_to_stream(rest))?;
                out.ty_override = Some(parse_type(&syn_ty, None)?);
            }
            ("fields", [Tok::Group(Delimiter::Parenthesis, inner, gspan)]) => {
                if out.ty_override.is_some() || out.fields_override.is_some() {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_DUPLICATE_CLAUSE",
                        axis_full,
                        "`ty = ...` and `fields(...)` are mutually exclusive and may appear at \
                         most once",
                    ));
                }
                let mut fields = Vec::new();
                let mut seen = BTreeSet::new();
                for fpart in split_commas(inner.clone()) {
                    let ftoks = tokenize(fpart);
                    let [Tok::Ident(fname, fspan), sep, fty @ ..] = ftoks.as_slice() else {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_SPEC_SYNTAX",
                            *gspan,
                            "expected `name: SpecTy` in `fields(...)`",
                        ));
                    };
                    if !sep.is_op(":") || fty.is_empty() {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_SPEC_SYNTAX",
                            *fspan,
                            "expected `name: SpecTy` in `fields(...)`",
                        ));
                    }
                    if !seen.insert(fname.clone()) {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_SPEC_SYNTAX",
                            *fspan,
                            format!("duplicate model field `{fname}`"),
                        ));
                    }
                    let syn_ty: syn::Type = syn::parse2(toks_to_stream(fty))?;
                    fields.push(ModelField {
                        name: fname.clone(),
                        ty: parse_type(&syn_ty, None)?,
                        span: *fspan,
                    });
                }
                out.fields_override = Some(fields);
            }
            ("decode" | "decode_opt", [Tok::Group(Delimiter::Parenthesis, inner, gspan)]) => {
                if out.decode.is_some() {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_DUPLICATE_CLAUSE",
                        axis_full,
                        "at most one `decode` or `decode_opt` axis is allowed",
                    ));
                }
                out.decode =
                    Some(parse_decode_closure(inner.clone(), *gspan, axis == "decode_opt")?);
            }
            ("claim", [eq, Tok::Lit(lit, lspan)]) if eq.is_op("=") => {
                if out.claim.is_some() {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_DUPLICATE_CLAUSE",
                        axis_full,
                        "at most one `claim` axis is allowed",
                    ));
                }
                let syn::Lit::Str(s) = syn::Lit::new(lit.clone()) else {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        *lspan,
                        "`claim` takes a string literal",
                    ));
                };
                if !is_claim_ident(&s.value()) {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_INVALID_CLAIM",
                        *lspan,
                        format!("`{}` is not a valid claim name", s.value().escape_debug()),
                    ));
                }
                out.claim = Some(s.value());
            }
            _ => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    axis_full,
                    format!("unknown or malformed `#[anneal::model]` axis `{axis}`"),
                ));
            }
        }
    }
    Ok(out)
}

fn parse_decode_closure(
    stream: TokenStream,
    span: Span,
    is_opt: bool,
) -> Result<ModelDecode, Diagnostic> {
    let tts: Vec<TokenTree> = stream.into_iter().collect();
    let is_bar = |t: &TokenTree| matches!(t, TokenTree::Punct(p) if p.as_char() == '|');
    let is_comma = |t: &TokenTree| matches!(t, TokenTree::Punct(p) if p.as_char() == ',');
    let (val_param, cm_param, skip) = match tts.as_slice() {
        [a, TokenTree::Ident(v), b, ..] if is_bar(a) && is_bar(b) => (v.to_string(), None, 3),
        [a, TokenTree::Ident(v), c, TokenTree::Ident(cm), b, ..]
            if is_bar(a) && is_comma(c) && is_bar(b) =>
        {
            if v == cm && v != "_" {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    cm.span(),
                    format!("duplicate decode closure parameter `{cm}`"),
                ));
            }
            (v.to_string(), Some(cm.to_string()), 5)
        }
        _ => {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                span,
                "`decode` expects a 1- or 2-argument closure `|v| ...` or `|v, cm| ...`",
            ));
        }
    };
    let body = parse_expr(tts[skip..].iter().cloned().collect(), span)?;
    Ok(ModelDecode { val_param, cm_param, body, is_opt, span })
}

/// Parses the bracketed list of `instantiate = [["u8"], ["u32", "bool"]]`.
fn parse_instantiate(stream: TokenStream, span: Span) -> Result<Vec<Vec<String>>, Diagnostic> {
    let malformed = |s| {
        Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            s,
            "`instantiate` takes a non-empty list of non-empty lists of type names, \
             such as `[[\"u8\"], [\"u32\"]]`",
        )
    };
    let mut out = Vec::new();
    for part in split_commas(stream) {
        let toks = tokenize(part);
        let [Tok::Group(Delimiter::Bracket, inner, g)] = toks.as_slice() else {
            return Err(malformed(toks.first().map_or(span, Tok::span)));
        };
        let mut tys = Vec::new();
        for ty in split_commas(inner.clone()) {
            match tokenize(ty).as_slice() {
                [Tok::Lit(lit, lspan)] => match syn::Lit::new(lit.clone()) {
                    syn::Lit::Str(s) if !s.value().trim().is_empty() => tys.push(s.value()),
                    _ => return Err(malformed(*lspan)),
                },
                _ => return Err(malformed(*g)),
            }
        }
        if tys.is_empty() {
            return Err(malformed(*g));
        }
        out.push(tys);
    }
    if out.is_empty() {
        return Err(malformed(span));
    }
    Ok(out)
}

fn parse_closure_clause(
    stream: TokenStream,
    span: Span,
) -> Result<(Option<ClosureBinder>, Expr), Diagnostic> {
    let tts: Vec<TokenTree> = stream.into_iter().collect();
    let is_bar = |t: &TokenTree| matches!(t, TokenTree::Punct(p) if p.as_char() == '|');
    // `|ret| Q`, `|(a, b)| Q`, `|_| Q`, or `|| Q`; a missing closure head
    // binds nothing.
    let (binder, skip) = match tts.as_slice() {
        [a, TokenTree::Ident(i), b, ..] if is_bar(a) && is_bar(b) => {
            (if i == "_" { None } else { Some(ClosureBinder::Single(i.to_string())) }, 3)
        }
        [a, TokenTree::Group(g), b, ..]
            if is_bar(a) && is_bar(b) && g.delimiter() == Delimiter::Parenthesis =>
        {
            let parts = split_commas_with_trailing(g.stream());
            if parts.0.is_empty() || (parts.0.len() == 1 && !parts.1) {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    g.span(),
                    "expected a tuple destructuring pattern `|(a, b)| ...`",
                ));
            }
            let mut elems = Vec::with_capacity(parts.0.len());
            let mut seen = BTreeSet::new();
            for part in parts.0 {
                match tokenize(part).as_slice() {
                    [Tok::Ident(id, _)] if id == "_" => elems.push(None),
                    [Tok::Ident(id, ispan)] => {
                        if !seen.insert(id.clone()) {
                            return Err(Diagnostic::new(
                                "E_ANNEAL_SPEC_SYNTAX",
                                *ispan,
                                format!("duplicate tuple return binder `{id}`"),
                            ));
                        }
                        elems.push(Some(id.clone()));
                    }
                    _ => {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_SPEC_SYNTAX",
                            g.span(),
                            "tuple return patterns must be plain identifiers or `_`",
                        ));
                    }
                }
            }
            (Some(ClosureBinder::Tuple(elems)), 3)
        }
        [a, b, ..] if is_bar(a) && is_bar(b) => (None, 2),
        _ => (None, 0),
    };
    let body = parse_expr(tts[skip..].iter().cloned().collect(), span)?;
    Ok((binder, body))
}

/// Resolves a Rust / specification type AST to [`Ty`].
pub fn parse_type(ty: &syn::Type, self_ty: Option<&Ty>) -> Result<Ty, Diagnostic> {
    parse_type_inner(ty, self_ty, false)
}

fn parse_type_inner(
    ty: &syn::Type,
    self_ty: Option<&Ty>,
    behind_ptr_or_ref: bool,
) -> Result<Ty, Diagnostic> {
    match ty {
        syn::Type::Tuple(t) if t.elems.is_empty() => Ok(Ty::Unit),
        syn::Type::Tuple(t) => {
            let elems: Result<Vec<Ty>, Diagnostic> =
                t.elems.iter().map(|e| parse_type_inner(e, self_ty, false)).collect();
            Ok(Ty::Tuple(elems?))
        }
        syn::Type::Paren(p) => parse_type_inner(&p.elem, self_ty, behind_ptr_or_ref),
        syn::Type::Group(g) => parse_type_inner(&g.elem, self_ty, behind_ptr_or_ref),
        syn::Type::Never(_) => Ok(Ty::Never),
        syn::Type::Slice(s) if behind_ptr_or_ref => {
            let elem = parse_type_inner(&s.elem, self_ty, false)?;
            Ok(Ty::Slice(Box::new(elem)))
        }
        syn::Type::Array(a) => {
            let elem = parse_type_inner(&a.elem, self_ty, false)?;
            let syn::Expr::Lit(syn::ExprLit { lit: syn::Lit::Int(i), .. }) = &a.len else {
                return Err(unsupported_type(ty));
            };
            let len: usize = i.base10_parse().map_err(|_| unsupported_type(ty))?;
            Ok(Ty::Array(Box::new(elem), len))
        }
        syn::Type::Reference(r) => {
            let inner = parse_type_inner(&r.elem, self_ty, true)?;
            Ok(Ty::Ref { mutable: r.mutability.is_some(), inner: Box::new(inner) })
        }
        syn::Type::Ptr(p) => {
            let inner = parse_type_inner(&p.elem, self_ty, true)?;
            Ok(Ty::RawPtr { mutable: p.mutability.is_some(), inner: Box::new(inner) })
        }
        syn::Type::Path(p) if p.qself.is_none() => {
            if let Some(ident) = p.path.get_ident() {
                let name = ident.to_string();
                match name.as_str() {
                    "bool" => return Ok(Ty::Bool),
                    "char" => return Ok(Ty::Char),
                    "MathInt" => return Ok(Ty::Math),
                    "Self" => {
                        return self_ty.cloned().ok_or_else(|| {
                            Diagnostic::new(
                                "E_ANNEAL_UNSUPPORTED_TYPE",
                                ty.span(),
                                "`Self` is only meaningful inside an `impl` or `#[anneal::invariant]`",
                            )
                        });
                    }
                    n => {
                        if let Some(it) = int_ty(n) {
                            return Ok(Ty::Int(it));
                        }
                    }
                }
            }
            let mut seg_names = Vec::new();
            let mut type_args = Vec::new();
            let seg_len = p.path.segments.len();
            for (idx, seg) in p.path.segments.iter().enumerate() {
                seg_names.push(seg.ident.to_string());
                match &seg.arguments {
                    syn::PathArguments::None => {}
                    syn::PathArguments::AngleBracketed(ab) if idx + 1 == seg_len => {
                        for ga in &ab.args {
                            match ga {
                                syn::GenericArgument::Type(gt) => {
                                    type_args.push(parse_type_inner(gt, self_ty, false)?);
                                }
                                syn::GenericArgument::Lifetime(_) => {}
                                _ => return Err(unsupported_type(ty)),
                            }
                        }
                    }
                    _ => return Err(unsupported_type(ty)),
                }
            }
            let joined = seg_names.join("::");
            match (joined.as_str(), type_args.as_slice()) {
                ("Seq", [elem]) => Ok(Ty::Seq(Box::new(elem.clone()))),
                ("Option" | "core::option::Option" | "std::option::Option", [elem]) => {
                    Ok(Ty::Option(Box::new(elem.clone())))
                }
                ("Result" | "core::result::Result" | "std::result::Result", [ok, err]) => {
                    Ok(Ty::Result(Box::new(ok.clone()), Box::new(err.clone())))
                }
                ("PhantomData" | "core::marker::PhantomData", [_]) => Ok(Ty::Unit),
                ("Infallible" | "core::convert::Infallible", []) => Ok(Ty::Never),
                _ => Ok(Ty::Adt { path: joined, args: type_args }),
            }
        }
        _ => Err(unsupported_type(ty)),
    }
}

pub fn unsupported_type(ty: &syn::Type) -> Diagnostic {
    Diagnostic::new(
        "E_ANNEAL_UNSUPPORTED_TYPE",
        ty.span(),
        format!(
            "type `{}` is not supported by Anneal specifications",
            ty.to_token_stream().to_string().replace(' ', "")
        ),
    )
    .help(
        "supported types are primitives, `MathInt`, `Seq<T>`, `Option<T>`, `Result<T, E>`, \
         tuples, arrays, slices/references/raw pointers, and `#[anneal::model]` ADTs",
    )
}

fn token_path(tokens: TokenStream) -> String {
    tokens.to_string().replace(' ', "")
}

/// The anneal attribute an item carries, if any.
enum AnnealAttr {
    Spec(TokenStream, Span),
    Pure,
    VacuousOk(String),
    Model(TokenStream, Span),
    Invariant(TokenStream, Span),
}

fn classify_attr(
    attr: &Attribute,
    bare_ok: bool,
    handled: &mut Vec<Span>,
) -> Result<Option<AnnealAttr>, Diagnostic> {
    let meta = &attr.meta;
    if meta.path().is_ident("cfg_attr") {
        let syn::Meta::List(list) = meta else { return Ok(None) };
        let parts = split_commas(list.tokens.clone());
        let [pred, inner] = parts.as_slice() else { return Ok(None) };
        if token_path(pred.clone()) != "anneal" {
            return Ok(None);
        }
        let inner_meta: syn::Meta = syn::parse2(inner.clone())?;
        return classify_meta(&inner_meta, attr.span(), false, handled);
    }
    classify_meta(meta, attr.span(), bare_ok, handled)
}

fn classify_meta(
    meta: &syn::Meta,
    span: Span,
    bare_ok: bool,
    handled: &mut Vec<Span>,
) -> Result<Option<AnnealAttr>, Diagnostic> {
    let path = meta.path();
    let segs: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
    let (name, anneal_seg_span) = match segs.as_slice() {
        [a, n] if a == "anneal" => (n.as_str(), Some(path.segments[0].ident.span())),
        [n] if bare_ok => (n.as_str(), None),
        _ => return Ok(None),
    };
    let res = match (name, meta) {
        ("spec", syn::Meta::List(l)) => Ok(Some(AnnealAttr::Spec(l.tokens.clone(), span))),
        ("pure", syn::Meta::Path(_)) => Ok(Some(AnnealAttr::Pure)),
        ("model", syn::Meta::Path(_)) => Ok(Some(AnnealAttr::Model(TokenStream::new(), span))),
        ("model", syn::Meta::List(l)) => Ok(Some(AnnealAttr::Model(l.tokens.clone(), span))),
        ("invariant", syn::Meta::List(l)) => {
            Ok(Some(AnnealAttr::Invariant(l.tokens.clone(), span)))
        }
        ("vacuous_ok", syn::Meta::List(l)) => {
            let nv: syn::MetaNameValue = syn::parse2(l.tokens.clone())?;
            let reason = match (&nv.value, nv.path.is_ident("reason")) {
                (syn::Expr::Lit(syn::ExprLit { lit: syn::Lit::Str(s), .. }), true)
                    if !s.value().trim().is_empty() && !s.value().chars().any(is_hidden_char) =>
                {
                    s.value()
                }
                _ => {
                    if let Some(s) = anneal_seg_span {
                        handled.push(s);
                    }
                    return Err(Diagnostic::new(
                        "E_ANNEAL_VACUOUS_OK_REASON",
                        span,
                        "`vacuous_ok` requires a non-empty `reason = \"...\"` without control \
                         or invisible characters",
                    ));
                }
            };
            Ok(Some(AnnealAttr::VacuousOk(reason)))
        }
        ("trait_spec" | "law" | "lender_footprint", _) => {
            if let Some(s) = anneal_seg_span {
                handled.push(s);
            }
            return Err(Diagnostic::new(
                "E_ANNEAL_UNSUPPORTED_CLAUSE",
                span,
                format!("`anneal::{name}` is lowered in Phase 2a (`#[anneal::trait_spec]`)"),
            ));
        }
        ("spec" | "pure" | "vacuous_ok" | "model" | "invariant", _) => {
            if let Some(s) = anneal_seg_span {
                handled.push(s);
            }
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                span,
                format!("malformed `anneal::{name}` attribute"),
            ));
        }
        (other, _) if segs.len() == 2 => {
            if let Some(s) = anneal_seg_span {
                handled.push(s);
            }
            return Err(Diagnostic::new(
                "E_ANNEAL_UNKNOWN_ATTRIBUTE",
                span,
                format!("unknown attribute `anneal::{other}`"),
            ));
        }
        _ => Ok(None),
    };
    if res.as_ref().is_ok_and(Option::is_some) {
        if let Some(s) = anneal_seg_span {
            handled.push(s);
        }
    }
    res
}

/// Control and format characters, which can hide or reorder text.
fn is_hidden_char(c: char) -> bool {
    c.is_control()
        || matches!(c, '\u{AD}' | '\u{61C}' | '\u{180E}' | '\u{200B}'..='\u{200F}'
            | '\u{2028}'..='\u{202E}' | '\u{2060}'..='\u{206F}' | '\u{FEFF}')
}

struct FnAttrs {
    spec: Option<(TokenStream, Span)>,
    pure: bool,
    vacuous_ok: Option<(String, Span)>,
}

impl FnAttrs {
    fn reject_vacuous_ok(&self, why: &str) -> Result<(), Diagnostic> {
        match &self.vacuous_ok {
            Some((_, span)) => Err(Diagnostic::new(
                "E_ANNEAL_VACUOUS_OK_REASON",
                *span,
                format!("`vacuous_ok` has no effect {why}"),
            )),
            None => Ok(()),
        }
    }
}

fn collect_fn_attrs(
    attrs: &[Attribute],
    bare_ok: bool,
    handled: &mut Vec<Span>,
) -> Result<FnAttrs, Diagnostic> {
    let mut out = FnAttrs { spec: None, pure: false, vacuous_ok: None };
    for attr in attrs {
        match classify_attr(attr, bare_ok, handled)? {
            Some(AnnealAttr::Spec(tokens, span)) => {
                if out.spec.is_some() {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_DUPLICATE_CLAUSE",
                        span,
                        "an item may carry at most one `anneal::spec` attribute",
                    ));
                }
                out.spec = Some((tokens, span));
            }
            Some(AnnealAttr::Pure) => out.pure = true,
            Some(AnnealAttr::VacuousOk(r)) => {
                if out.vacuous_ok.is_some() {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_DUPLICATE_CLAUSE",
                        attr.span(),
                        "an item may carry at most one `anneal::vacuous_ok` attribute",
                    ));
                }
                out.vacuous_ok = Some((r, attr.span()));
            }
            Some(AnnealAttr::Model(_, span) | AnnealAttr::Invariant(_, span)) => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_IGNORED_ATTRIBUTE",
                    span,
                    "`#[anneal::model]` and `#[anneal::invariant]` may only annotate `struct` or \
                     `enum` items",
                ));
            }
            None => {}
        }
    }
    Ok(out)
}

struct TypeAttrs {
    model: Option<(TokenStream, Span)>,
    invariants: Vec<(TokenStream, Span)>,
    vacuous_ok: Option<(String, Span)>,
}

fn collect_type_attrs(
    attrs: &[Attribute],
    bare_ok: bool,
    handled: &mut Vec<Span>,
) -> Result<TypeAttrs, Diagnostic> {
    let mut out = TypeAttrs { model: None, invariants: Vec::new(), vacuous_ok: None };
    for attr in attrs {
        match classify_attr(attr, bare_ok, handled)? {
            Some(AnnealAttr::Model(tokens, span)) => {
                if out.model.is_some() {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_DUPLICATE_CLAUSE",
                        span,
                        "a type may carry at most one `anneal::model` attribute",
                    ));
                }
                out.model = Some((tokens, span));
            }
            Some(AnnealAttr::Invariant(tokens, span)) => out.invariants.push((tokens, span)),
            Some(AnnealAttr::VacuousOk(r)) => {
                if out.vacuous_ok.is_some() {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_DUPLICATE_CLAUSE",
                        attr.span(),
                        "an item may carry at most one `anneal::vacuous_ok` attribute",
                    ));
                }
                out.vacuous_ok = Some((r, attr.span()));
            }
            Some(AnnealAttr::Spec(_, _) | AnnealAttr::Pure) => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_IGNORED_ATTRIBUTE",
                    attr.span(),
                    "this `anneal::` attribute is not valid on a `struct` or `enum`",
                )
                .help("use `#[anneal::model]` and `#[anneal::invariant(...)]` on types"));
            }
            None => {}
        }
    }
    Ok(out)
}

fn params_of(sig: &syn::Signature, self_ty: Option<&Ty>) -> Result<Vec<Param>, Diagnostic> {
    if !sig.generics.params.is_empty() || sig.generics.where_clause.is_some() {
        return Err(Diagnostic::new(
            "E_ANNEAL_UNSUPPORTED_TYPE",
            sig.generics.span(),
            "generic functions are not supported before Phase 2a (`#[anneal::trait_spec]`)",
        ));
    }
    let mut params = Vec::new();
    let mut seen = BTreeSet::new();
    for input in &sig.inputs {
        match input {
            syn::FnArg::Receiver(r) => {
                if r.colon_token.is_some() {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_UNSUPPORTED_TYPE",
                        r.span(),
                        "arbitrary `self: Ty` receivers are not supported",
                    ));
                }
                let base_ty = self_ty.cloned().ok_or_else(|| {
                    Diagnostic::new(
                        "E_ANNEAL_UNSUPPORTED_TYPE",
                        r.span(),
                        "`self` is only meaningful inside an `impl` block",
                    )
                })?;
                let ty = if r.reference.is_some() {
                    Ty::Ref { mutable: r.mutability.is_some(), inner: Box::new(base_ty) }
                } else {
                    base_ty
                };
                if !seen.insert("self".to_string()) {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        r.span(),
                        "duplicate parameter name `self`",
                    ));
                }
                params.push(Param { name: "self".into(), ty, span: r.span() });
            }
            syn::FnArg::Typed(pt) => {
                let syn::Pat::Ident(pi) = &*pt.pat else {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        pt.pat.span(),
                        "parameters must be plain identifiers",
                    ));
                };
                let name = pi.ident.to_string();
                if !seen.insert(name.clone()) {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        pi.ident.span(),
                        format!("duplicate parameter name `{name}`"),
                    ));
                }
                params.push(Param { name, ty: parse_type(&pt.ty, self_ty)?, span: pt.span() });
            }
        }
    }
    Ok(params)
}

fn ret_of_spec(sig: &syn::Signature, self_ty: Option<&Ty>) -> Result<Ty, Diagnostic> {
    match &sig.output {
        syn::ReturnType::Default => Ok(Ty::Unit),
        syn::ReturnType::Type(_, ty) => match &**ty {
            syn::Type::Never(_) => Ok(Ty::Never),
            _ => parse_type(ty, self_ty),
        },
    }
}

fn ret_of(sig: &syn::Signature, self_ty: Option<&Ty>) -> Result<Ty, Diagnostic> {
    match &sig.output {
        syn::ReturnType::Default => Ok(Ty::Unit),
        syn::ReturnType::Type(_, ty) => parse_type(ty, self_ty),
    }
}

/// Builds a [`SpecFn`] from a signature and its `anneal::spec` attribute.
pub fn spec_fn(
    path: String,
    module: Vec<String>,
    sig: &syn::Signature,
    self_ty: Option<&Ty>,
    spec: (TokenStream, Span),
    vacuous_ok: Option<String>,
) -> Result<SpecFn, Diagnostic> {
    let clauses = parse_clauses(spec.0, spec.1)?;
    Ok(SpecFn {
        path,
        module,
        params: params_of(sig, self_ty)?,
        ret: ret_of_spec(sig, self_ty)?,
        is_unsafe: sig.unsafety.is_some(),
        clauses,
        vacuous_ok,
        claim: None,
        external: false,
        sig_span: sig.span(),
        attr_span: spec.1,
        file: 0,
    })
}

/// Helper names that would be shadowed by built-in intrinsics, or that are not
/// plain ASCII identifiers and so might not name the same thing in Lean.
fn reserved_helper_name(name: &str) -> bool {
    name == "math"
        || name == "old"
        || name == "forall"
        || name == "exists"
        || name.contains("__anneal")
        || name.starts_with("wrapping_")
        || name.starts_with("no_overflow_")
        || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn parse_mode_a_block(stmts: &[syn::Stmt], block_span: Span) -> Result<Expr, Diagnostic> {
    // Strip statement-level `#[cfg(kani)]` items (`§3.2.1`).
    let active: Vec<&syn::Stmt> = stmts.iter().filter(|st| !stmt_has_cfg_kani(st)).collect();
    let Some((&last, prefix)) = active.split_last() else {
        return Ok(Expr { kind: ExprKind::Unit, span: block_span });
    };
    let mut acc = match last {
        syn::Stmt::Expr(e, None) => parse_syn_expr_mode_a(e)?,
        syn::Stmt::Macro(m) if is_diverging_macro_path(&m.mac.path) => {
            Expr { kind: ExprKind::Unreachable, span: m.span() }
        }
        other => {
            return Err(Diagnostic::new(
                "E_ANNEAL_IMPURE_SPEC_EXPR",
                other.span(),
                "a `#[anneal::pure]` function body must end with a value expression",
            ));
        }
    };
    for &st in prefix.iter().rev() {
        match st {
            syn::Stmt::Local(loc) => {
                let Some(init) = &loc.init else {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_IMPURE_SPEC_EXPR",
                        loc.span(),
                        "`let` bindings in `#[anneal::pure]` must be initialized immediately",
                    ));
                };
                if init.diverge.is_some() {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_IMPURE_SPEC_EXPR",
                        loc.span(),
                        "`let ... else` is not supported in `#[anneal::pure]`",
                    ));
                }
                let (name, name_span, ty) = match &loc.pat {
                    syn::Pat::Ident(pi) => (pi.ident.to_string(), pi.ident.span(), None),
                    syn::Pat::Type(pt) => {
                        let syn::Pat::Ident(pi) = &*pt.pat else {
                            return Err(Diagnostic::new(
                                "E_ANNEAL_SPEC_SYNTAX",
                                pt.pat.span(),
                                "unsupported `let` pattern in `#[anneal::pure]`",
                            ));
                        };
                        (pi.ident.to_string(), pi.ident.span(), Some(parse_type(&pt.ty, None)?))
                    }
                    other => {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_SPEC_SYNTAX",
                            other.span(),
                            "unsupported `let` pattern in `#[anneal::pure]`",
                        ));
                    }
                };
                let val = parse_syn_expr_mode_a(&init.expr)?;
                let span = join(loc.span(), acc.span);
                acc = Expr {
                    kind: ExprKind::Let {
                        name,
                        name_span,
                        ty,
                        val: Box::new(val),
                        body: Box::new(acc),
                    },
                    span,
                };
            }
            syn::Stmt::Macro(m) => {
                let cond = parse_assert_macro(&m.mac, m.span())?;
                let span = join(m.span(), acc.span);
                acc = Expr {
                    kind: ExprKind::Assert {
                        cond: Box::new(cond),
                        body: Box::new(acc),
                        assert_span: m.span(),
                    },
                    span,
                };
            }
            syn::Stmt::Expr(syn::Expr::Macro(em), Some(_)) => {
                let cond = parse_assert_macro(&em.mac, em.span())?;
                let span = join(em.span(), acc.span);
                acc = Expr {
                    kind: ExprKind::Assert {
                        cond: Box::new(cond),
                        body: Box::new(acc),
                        assert_span: em.span(),
                    },
                    span,
                };
            }
            other => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_IMPURE_SPEC_EXPR",
                    other.span(),
                    "unsupported statement in `#[anneal::pure]` function body",
                ));
            }
        }
    }
    Ok(acc)
}

fn stmt_has_cfg_kani(st: &syn::Stmt) -> bool {
    let attrs: &[Attribute] = match st {
        syn::Stmt::Local(l) => &l.attrs,
        syn::Stmt::Macro(m) => &m.attrs,
        syn::Stmt::Item(_) => return false,
        syn::Stmt::Expr(_, _) => return false,
    };
    attrs.iter().any(|a| {
        a.path().is_ident("cfg")
            && matches!(&a.meta, syn::Meta::List(l) if token_path(l.tokens.clone()) == "kani")
    })
}

fn is_diverging_macro_path(p: &syn::Path) -> bool {
    p.segments.last().is_some_and(|s| {
        matches!(s.ident.to_string().as_str(), "unreachable" | "const_unreachable" | "panic")
    })
}

fn parse_assert_macro(mac: &syn::Macro, span: Span) -> Result<Expr, Diagnostic> {
    let Some(seg) = mac.path.segments.last() else {
        return Err(Diagnostic::new("E_ANNEAL_IMPURE_SPEC_EXPR", span, "unsupported macro"));
    };
    let name = seg.ident.to_string();
    let parts = split_commas(mac.tokens.clone());
    match name.as_str() {
        "assert" | "debug_assert" | "const_assert" if !parts.is_empty() => {
            parse_expr(parts[0].clone(), span)
        }
        "assert_eq" | "debug_assert_eq" if parts.len() >= 2 => {
            let a = parse_expr(parts[0].clone(), span)?;
            let b = parse_expr(parts[1].clone(), span)?;
            Ok(Expr { kind: ExprKind::Binary(BinOp::Eq, Box::new(a), Box::new(b)), span })
        }
        "assert_ne" | "debug_assert_ne" if parts.len() >= 2 => {
            let a = parse_expr(parts[0].clone(), span)?;
            let b = parse_expr(parts[1].clone(), span)?;
            Ok(Expr { kind: ExprKind::Binary(BinOp::Ne, Box::new(a), Box::new(b)), span })
        }
        _ => Err(Diagnostic::new(
            "E_ANNEAL_IMPURE_SPEC_EXPR",
            span,
            format!("unsupported macro `{name}!` in `#[anneal::pure]`"),
        )),
    }
}

fn parse_syn_expr_mode_a(e: &syn::Expr) -> Result<Expr, Diagnostic> {
    if let syn::Expr::Block(b) = e {
        return parse_mode_a_block(&b.block.stmts, b.span());
    }
    parse_expr(e.to_token_stream(), e.span())
}

fn pure_fn(
    path: String,
    module: Vec<String>,
    sig: &syn::Signature,
    body: &syn::Block,
    self_ty: Option<&Ty>,
    inline_exec: bool,
) -> Result<PureFn, Diagnostic> {
    if reserved_helper_name(&sig.ident.to_string()) {
        return Err(Diagnostic::new(
            "E_ANNEAL_RESERVED_HELPER_NAME",
            sig.ident.span(),
            format!(
                "`{}` cannot name a `#[anneal::pure]` helper: it is reserved for an \
                 intrinsic or is not an ASCII identifier",
                sig.ident
            ),
        ));
    }
    if sig.unsafety.is_some() {
        return Err(Diagnostic::new(
            "E_ANNEAL_IMPURE_SPEC_EXPR",
            sig.span(),
            "`#[anneal::pure]` helpers cannot be `unsafe`",
        ));
    }
    let parsed_body = if inline_exec {
        parse_mode_a_block(&body.stmts, body.span())?
    } else {
        let expr = match body.stmts.as_slice() {
            [syn::Stmt::Expr(e, None)] => e,
            _ => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_IMPURE_SPEC_EXPR",
                    body.span(),
                    "a `#[anneal::pure]` helper body must be a single expression",
                ))
            }
        };
        parse_expr(expr.to_token_stream(), body.span())?
    };
    Ok(PureFn {
        name: sig.ident.to_string(),
        path,
        module,
        params: params_of(sig, self_ty)?,
        ret: ret_of(sig, self_ty)?,
        body: parsed_body,
        inline_exec,
        claim: None,
        span: sig.span(),
        file: 0,
    })
}

fn parse_repr_int(attrs: &[Attribute]) -> Result<Option<IntTy>, Diagnostic> {
    for attr in attrs {
        if !attr.path().is_ident("repr") {
            continue;
        }
        let syn::Meta::List(l) = &attr.meta else { continue };
        for part in split_commas(l.tokens.clone()) {
            if let [Tok::Ident(id, _)] = tokenize(part).as_slice() {
                if let Some(it) = int_ty(id) {
                    return Ok(Some(it));
                }
            }
        }
    }
    Ok(None)
}

fn build_struct_model(
    item: &syn::ItemStruct,
    module: &[String],
    bare_ok: bool,
    external: bool,
    handled: &mut Vec<Span>,
) -> Result<Option<ModelItem>, Diagnostic> {
    let tattrs = collect_type_attrs(&item.attrs, bare_ok, handled)?;
    let Some((model_tokens, model_span)) = tattrs.model else {
        if let Some((_, inv_span)) = tattrs.invariants.first() {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                *inv_span,
                "`#[anneal::invariant(...)]` requires `#[anneal::model]` on the same type",
            ));
        }
        if let Some((_, vspan)) = tattrs.vacuous_ok {
            return Err(Diagnostic::new(
                "E_ANNEAL_VACUOUS_OK_REASON",
                vspan,
                "`vacuous_ok` has no effect without `anneal::model`",
            ));
        }
        return Ok(None);
    };
    if !item.generics.params.is_empty() || item.generics.where_clause.is_some() {
        return Err(Diagnostic::new(
            "E_ANNEAL_UNSUPPORTED_TYPE",
            item.generics.span(),
            "generic `#[anneal::model]` types require closed instantiations (`Phase 1c`/`2a`)",
        ));
    }
    let name = item.ident.to_string();
    let path = join_path(module, &name);
    let self_ty = Ty::Adt { path: path.clone(), args: Vec::new() };
    let shape = match &item.fields {
        syn::Fields::Unit => RustAdtShape::UnitStruct,
        syn::Fields::Unnamed(u) => {
            let mut tys = Vec::new();
            for f in &u.unnamed {
                tys.push(parse_type(&f.ty, Some(&self_ty))?);
            }
            RustAdtShape::TupleStruct(tys)
        }
        syn::Fields::Named(n) => {
            let mut fs = Vec::new();
            for f in &n.named {
                let fname = f.ident.as_ref().expect("named field").to_string();
                fs.push(ModelField {
                    name: fname,
                    ty: parse_type(&f.ty, Some(&self_ty))?,
                    span: f.span(),
                });
            }
            RustAdtShape::NamedStruct(fs)
        }
    };
    let model = parse_model_axes(model_tokens, model_span)?;
    let mut invariants = Vec::new();
    for (ts, ispan) in tattrs.invariants {
        invariants.push((parse_expr(ts, ispan)?, ispan));
    }
    Ok(Some(ModelItem {
        path,
        name,
        module: module.to_vec(),
        shape,
        model,
        invariants,
        vacuous_ok: tattrs.vacuous_ok.map(|(r, _)| r),
        external,
        span: item.ident.span(),
        file: 0,
    }))
}

fn build_enum_model(
    item: &syn::ItemEnum,
    module: &[String],
    bare_ok: bool,
    external: bool,
    handled: &mut Vec<Span>,
) -> Result<Option<ModelItem>, Diagnostic> {
    let tattrs = collect_type_attrs(&item.attrs, bare_ok, handled)?;
    let Some((model_tokens, model_span)) = tattrs.model else {
        if let Some((_, inv_span)) = tattrs.invariants.first() {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                *inv_span,
                "`#[anneal::invariant(...)]` requires `#[anneal::model]` on the same type",
            ));
        }
        if let Some((_, vspan)) = tattrs.vacuous_ok {
            return Err(Diagnostic::new(
                "E_ANNEAL_VACUOUS_OK_REASON",
                vspan,
                "`vacuous_ok` has no effect without `anneal::model`",
            ));
        }
        return Ok(None);
    };
    if !item.generics.params.is_empty() || item.generics.where_clause.is_some() {
        return Err(Diagnostic::new(
            "E_ANNEAL_UNSUPPORTED_TYPE",
            item.generics.span(),
            "generic `#[anneal::model]` enums require closed instantiations (`Phase 1c`/`2a`)",
        ));
    }
    let name = item.ident.to_string();
    let path = join_path(module, &name);
    let self_ty = Ty::Adt { path: path.clone(), args: Vec::new() };
    let repr_int = parse_repr_int(&item.attrs)?;
    let has_payload = item.variants.iter().any(|v| !matches!(v.fields, syn::Fields::Unit));
    let shape = if !has_payload {
        let mut variants = Vec::new();
        for v in &item.variants {
            let discr = match &v.discriminant {
                Some((_, syn::Expr::Lit(syn::ExprLit { lit: syn::Lit::Int(i), .. }))) => {
                    Some(i.base10_parse::<u128>().map_err(|e| {
                        Diagnostic::new(
                            "E_ANNEAL_SPEC_SYNTAX",
                            i.span(),
                            format!("invalid enum discriminant: {e}"),
                        )
                    })?)
                }
                Some((_, other)) => {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                        other.span(),
                        "only non-negative integer literal discriminants are supported without Stage B",
                    ));
                }
                None => None,
            };
            variants.push((v.ident.to_string(), discr));
        }
        RustAdtShape::FieldlessEnum { repr_int, variants }
    } else {
        let mut variants = Vec::new();
        for v in &item.variants {
            let mut vtys = Vec::new();
            for f in &v.fields {
                vtys.push(parse_type(&f.ty, Some(&self_ty))?);
            }
            variants.push((v.ident.to_string(), vtys));
        }
        RustAdtShape::PayloadEnum { variants }
    };
    let model = parse_model_axes(model_tokens, model_span)?;
    let mut invariants = Vec::new();
    for (ts, ispan) in tattrs.invariants {
        invariants.push((parse_expr(ts, ispan)?, ispan));
    }
    Ok(Some(ModelItem {
        path,
        name,
        module: module.to_vec(),
        shape,
        model,
        invariants,
        vacuous_ok: tattrs.vacuous_ok.map(|(r, _)| r),
        external,
        span: item.ident.span(),
        file: 0,
    }))
}

/// Specification items collected from one file, before checking.
#[derive(Default)]
pub struct Collected {
    pub models: Vec<ModelItem>,
    pub fns: Vec<SpecFn>,
    pub helpers: Vec<PureFn>,
    /// Spans of the `anneal` segment of every `anneal::` path consumed.
    pub handled: Vec<Span>,
}

impl Collected {
    #[allow(clippy::too_many_arguments)]
    fn push_helper(
        &mut self,
        attrs: &FnAttrs,
        path: String,
        module: Vec<String>,
        sig: &syn::Signature,
        block: &syn::Block,
        self_ty: Option<&Ty>,
        inline_exec: bool,
    ) -> Result<(), Diagnostic> {
        if attrs.spec.is_some() {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                sig.span(),
                "a `#[anneal::pure]` helper cannot also carry `anneal::spec`",
            ));
        }
        attrs.reject_vacuous_ok("on a `#[anneal::pure]` helper")?;
        self.helpers.push(pure_fn(path, module, sig, block, self_ty, inline_exec)?);
        Ok(())
    }
}

fn join_path(prefix: &[String], name: &str) -> String {
    prefix.iter().map(String::as_str).chain([name]).collect::<Vec<_>>().join("::")
}

fn type_path(ty: &syn::Type) -> Result<String, Diagnostic> {
    match ty {
        syn::Type::Tuple(t) if t.elems.is_empty() => Ok("()".into()),
        syn::Type::Tuple(t) => {
            let elems: Result<Vec<String>, Diagnostic> = t.elems.iter().map(type_path).collect();
            let elems = elems?;
            if elems.len() == 1 {
                Ok(format!("({},)", elems[0]))
            } else {
                Ok(format!("({})", elems.join(", ")))
            }
        }
        syn::Type::Reference(r) => {
            let inner = type_path(&r.elem)?;
            if let Some(l) = r.lifetime.as_ref().filter(|l| l.ident != "_") {
                Ok(if r.mutability.is_some() {
                    format!("&'{} mut {inner}", l.ident)
                } else {
                    format!("&'{} {inner}", l.ident)
                })
            } else {
                Ok(if r.mutability.is_some() {
                    format!("&mut {inner}")
                } else {
                    format!("&{inner}")
                })
            }
        }
        syn::Type::Ptr(p) => {
            let inner = type_path(&p.elem)?;
            Ok(if p.mutability.is_some() {
                format!("*mut {inner}")
            } else {
                format!("*const {inner}")
            })
        }
        syn::Type::Slice(s) => Ok(format!("[{}]", type_path(&s.elem)?)),
        syn::Type::Path(p)
            if p.qself.is_none() && p.path.segments.iter().all(|s| s.arguments.is_none()) =>
        {
            Ok(token_path(p.path.to_token_stream()))
        }
        _ => Err(unsupported_type(ty)),
    }
}

fn trait_path(path: &syn::Path) -> Result<String, Diagnostic> {
    let mut segs = Vec::with_capacity(path.segments.len());
    for s in &path.segments {
        match &s.arguments {
            syn::PathArguments::None => segs.push(s.ident.to_string()),
            syn::PathArguments::AngleBracketed(ab) => {
                let mut lts = Vec::new();
                for ga in &ab.args {
                    match ga {
                        syn::GenericArgument::Lifetime(lt) => {
                            if lt.ident != "_" {
                                lts.push(format!("'{}", lt.ident));
                            }
                        }
                        _ => {
                            return Err(Diagnostic::new(
                                "E_ANNEAL_UNSUPPORTED_TYPE",
                                path.span(),
                                "generic traits are not supported before Phase 2a (`#[anneal::trait_spec]`)",
                            ));
                        }
                    }
                }
                if lts.is_empty() {
                    segs.push(s.ident.to_string());
                } else {
                    segs.push(format!("{}<{}>", s.ident, lts.join(", ")));
                }
            }
            syn::PathArguments::Parenthesized(_) => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_UNSUPPORTED_TYPE",
                    path.span(),
                    "Fn-family trait syntax is not supported in specifications",
                ));
            }
        }
    }
    Ok(segs.join("::"))
}

fn self_spec_ty(ty: &syn::Type, module: &[String]) -> Option<Ty> {
    let mut parsed = parse_type(ty, None).ok()?;
    if let Ty::Adt { path, args } = &mut parsed {
        if !path.contains("::") && !module.is_empty() {
            *path = join_path(module, path);
        }
        let _ = args;
    }
    Some(parsed)
}

struct ExtImpl {
    trait_path: Option<syn::Path>,
    self_ty: syn::Type,
    fns: Vec<ExtFn>,
}

struct ExtFn {
    attrs: Vec<Attribute>,
    sig: syn::Signature,
    body: Option<syn::Block>,
}

enum ExtItem {
    Impl(ExtImpl),
    Mod(syn::Path, Vec<ExtItem>),
    Struct(syn::ItemStruct),
    Enum(syn::ItemEnum),
    Fn(ExtFn),
}

impl Parse for ExtFn {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let attrs = input.call(Attribute::parse_outer)?;
        let _vis: syn::Visibility = input.parse()?;
        let sig: syn::Signature = input.parse()?;
        let body = if input.peek(Token![;]) {
            input.parse::<Token![;]>()?;
            None
        } else {
            Some(input.parse()?)
        };
        Ok(ExtFn { attrs, sig, body })
    }
}

fn parse_ext_fns(input: ParseStream<'_>) -> syn::Result<Vec<ExtFn>> {
    let mut fns = Vec::new();
    while !input.is_empty() {
        fns.push(input.parse()?);
    }
    Ok(fns)
}

fn parse_ext_items(input: ParseStream<'_>) -> syn::Result<Vec<ExtItem>> {
    let mut items = Vec::new();
    while !input.is_empty() {
        let fork = input.fork();
        let _attrs = fork.call(Attribute::parse_outer)?;
        let _vis: syn::Visibility = fork.parse()?;
        if fork.peek(Token![struct]) {
            items.push(ExtItem::Struct(input.parse()?));
        } else if fork.peek(Token![enum]) {
            items.push(ExtItem::Enum(input.parse()?));
        } else if fork.peek(Token![impl])
            || (fork.peek(Token![unsafe]) && {
                let f2 = fork.fork();
                let _ = f2.parse::<Token![unsafe]>();
                f2.peek(Token![impl])
            })
        {
            let _impl_attrs = input.call(Attribute::parse_outer)?;
            let _unsafety: Option<Token![unsafe]> = input.parse()?;
            input.parse::<Token![impl]>()?;
            let generics: syn::Generics = input.parse()?;
            for gp in &generics.params {
                if !matches!(gp, syn::GenericParam::Lifetime(_)) {
                    return Err(syn::Error::new(
                        gp.span(),
                        "type or const generic `impl` blocks require Phase 2a (`#[anneal::trait_spec]`)",
                    ));
                }
            }
            // Distinguish `impl Trait for Ty` vs inherent `impl Ty`.
            let first_ty: syn::Type = input.parse()?;
            let (trait_path, self_ty) = if input.peek(Token![for]) {
                input.parse::<Token![for]>()?;
                let syn::Type::Path(tp) = first_ty else {
                    return Err(syn::Error::new(first_ty.span(), "expected a trait path"));
                };
                let self_ty: syn::Type = input.parse()?;
                (Some(tp.path), self_ty)
            } else {
                (None, first_ty)
            };
            let _where_clause: Option<syn::WhereClause> = input.parse()?;
            if let Some(wc) = _where_clause {
                return Err(syn::Error::new(
                    wc.span(),
                    "`where` clauses on `impl` blocks require Phase 2a (`#[anneal::trait_spec]`)",
                ));
            }
            let content;
            syn::braced!(content in input);
            items.push(ExtItem::Impl(ExtImpl {
                trait_path,
                self_ty,
                fns: parse_ext_fns(&content)?,
            }));
        } else if fork.peek(Token![mod]) {
            let _mod_attrs = input.call(Attribute::parse_outer)?;
            let _vis: syn::Visibility = input.parse()?;
            input.parse::<Token![mod]>()?;
            let path = input.call(syn::Path::parse_mod_style)?;
            let content;
            syn::braced!(content in input);
            items.push(ExtItem::Mod(path, parse_ext_items(&content)?));
        } else {
            items.push(ExtItem::Fn(input.parse()?));
        }
    }
    Ok(items)
}

struct ExternalSpec(Vec<ExtItem>);

impl Parse for ExternalSpec {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        Ok(ExternalSpec(parse_ext_items(input)?))
    }
}

fn require_spec(attrs: &FnAttrs, sig: &syn::Signature) -> Result<(TokenStream, Span), Diagnostic> {
    attrs.spec.clone().ok_or_else(|| {
        Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            sig.span(),
            "a function declared in `external_spec!` needs an `anneal::spec` attribute",
        )
    })
}

fn collect_ext_fn(
    out: &mut Collected,
    f: &ExtFn,
    path: String,
    module: &[String],
    self_ty: Option<&Ty>,
) -> Result<(), Diagnostic> {
    let attrs = collect_fn_attrs(&f.attrs, true, &mut out.handled)?;
    if attrs.pure {
        let Some(body) = &f.body else {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                f.sig.span(),
                "a `#[anneal::pure]` helper needs a body",
            ));
        };
        return out.push_helper(&attrs, path, module.to_vec(), &f.sig, body, self_ty, false);
    }
    if let Some(body) = &f.body {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            body.span(),
            "functions declared in `external_spec!` take no body; end the declaration with `;`",
        ));
    }
    let spec = require_spec(&attrs, &f.sig)?;
    let vacuous_ok = attrs.vacuous_ok.map(|(r, _)| r);
    let mut spec_f =
        apply_target(spec_fn(path, module.to_vec(), &f.sig, self_ty, spec, vacuous_ok)?)?;
    spec_f.external = true;
    out.fns.push(spec_f);
    Ok(())
}

fn collect_ext_items(
    items: Vec<ExtItem>,
    module: &[String],
    out: &mut Collected,
) -> Result<(), Diagnostic> {
    for item in items {
        match item {
            ExtItem::Struct(s) => {
                if let Some(m) = build_struct_model(&s, module, true, true, &mut out.handled)? {
                    out.models.push(m);
                }
            }
            ExtItem::Enum(e) => {
                if let Some(m) = build_enum_model(&e, module, true, true, &mut out.handled)? {
                    out.models.push(m);
                }
            }
            ExtItem::Impl(imp) => {
                let ty_str = type_path(&imp.self_ty)?;
                let qualified_ty = if !module.is_empty()
                    && !ty_str.contains("::")
                    && !ty_str.starts_with('&')
                    && !ty_str.starts_with('[')
                    && ty_str != "()"
                    && int_ty(&ty_str).is_none()
                    && ty_str != "bool"
                    && ty_str != "char"
                {
                    join_path(module, &ty_str)
                } else {
                    ty_str
                };
                let self_ty = self_spec_ty(&imp.self_ty, module);
                for f in &imp.fns {
                    let path = match &imp.trait_path {
                        Some(tr_path) => {
                            let tr = trait_path(tr_path)?;
                            format!("<{qualified_ty} as {tr}>::{}", f.sig.ident)
                        }
                        None => format!("{qualified_ty}::{}", f.sig.ident),
                    };
                    collect_ext_fn(out, f, path, module, self_ty.as_ref())?;
                }
            }
            ExtItem::Mod(path, sub_items) => {
                let mut sub = module.to_vec();
                sub.extend(path.segments.iter().map(|s| s.ident.to_string()));
                collect_ext_items(sub_items, &sub, out)?;
            }
            ExtItem::Fn(f) => {
                let path = join_path(module, &f.sig.ident.to_string());
                collect_ext_fn(out, &f, path, module, None)?;
            }
        }
    }
    Ok(())
}

/// Parses the body of one `external_spec! { ... }` invocation. Paths inside
/// are relative to the crate root.
pub fn parse_external(tokens: TokenStream, out: &mut Collected) -> Result<(), Diagnostic> {
    let ExternalSpec(items) = syn::parse2(tokens)?;
    collect_ext_items(items, &[], out)
}

fn is_external_spec_macro(path: &syn::Path) -> bool {
    let segs: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
    matches!(segs.as_slice(), [n] if n == "external_spec")
        || matches!(segs.as_slice(), [a, n] if a == "anneal" && n == "external_spec")
}

fn apply_target(mut f: SpecFn) -> Result<SpecFn, Diagnostic> {
    let (mut target_seen, mut claim_seen) = (false, false);
    for c in &f.clauses {
        let duplicate = match &c.clause {
            Clause::Target(_) => std::mem::replace(&mut target_seen, true),
            Clause::Claim(_) => std::mem::replace(&mut claim_seen, true),
            _ => false,
        };
        if duplicate {
            return Err(Diagnostic::new(
                "E_ANNEAL_DUPLICATE_CLAUSE",
                c.span,
                "at most one `target` and one `claim` clause are allowed",
            ));
        }
        if let Clause::Target(t) = &c.clause {
            let ok = !t.is_empty()
                && t.chars().all(|ch| ch.is_ascii_alphanumeric() || "_:<>(),[]&*;' ".contains(ch));
            if !ok {
                return Err(Diagnostic::new(
                    "E_ANNEAL_INVALID_TARGET",
                    c.span,
                    format!("`{}` is not a Rust item path", t.escape_debug()),
                ));
            }
            f.path = t.clone();
        }
        if let Clause::Claim(id) = &c.clause {
            if !is_claim_ident(id) {
                return Err(Diagnostic::new(
                    "E_ANNEAL_INVALID_CLAIM",
                    c.span,
                    format!(
                        "`{}` is not a valid claim name: use 1 to 64 ASCII letters, digits, and \
                         `_`, starting with a letter, other than a reserved Lean or Anneal name",
                        id.escape_debug()
                    ),
                ));
            }
            f.claim = Some(id.clone());
        }
    }
    Ok(f)
}

const RESERVED_CLAIM_NAMES: &[&str] = &[
    "Trusted",
    "Anneal",
    "Captured",
    "Expected",
    "Specs",
    "Spec",
    "Generated",
    "Proof",
    "ProofLib",
    "Pure",
    "Shared",
    "Handwritten",
    "Bodies",
    "TraitMeta",
    "Init",
    "Lean",
    "Std",
    "Option",
    "List",
    "Nat",
    "Int",
    "Bool",
    "Fin",
    "BitVec",
    "Classical",
    "Prop",
    "Type",
    "Sort",
    "True",
    "False",
    "namespace",
    "section",
    "end",
    "def",
    "theorem",
    "open",
    "import",
    "module",
    "prelude",
    "private",
    "public",
    "fun",
    "match",
    "with",
    "if",
    "then",
    "else",
    "let",
    "do",
    "where",
    "instance",
    "structure",
    "class",
    "inductive",
    "axiom",
    "variable",
    "universe",
    "autoParam",
    "panic",
    "panicCore",
    "panicWithPos",
    "panicWithPosWithDecl",
    "outOfBounds",
    "repeatM",
    "sliceOrPanic",
];

/// Whether `id` can name a claim: a 1-to-64-character ASCII identifier that
/// starts with a letter and is not reserved.
pub fn is_claim_ident(id: &str) -> bool {
    (1..=64).contains(&id.len())
        && id.starts_with(|c: char| c.is_ascii_alphabetic())
        && id.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        && !RESERVED_CLAIM_NAMES.iter().any(|r| r.eq_ignore_ascii_case(id))
}

/// Walks the items of one Rust source file whose module path is `module`,
/// collecting inline `#[cfg_attr(anneal, anneal::...)]` items and
/// `anneal::external_spec!` invocations.
pub fn collect_items(
    items: &[syn::Item],
    module: &[String],
    out: &mut Collected,
) -> Result<(), Diagnostic> {
    for item in items {
        match item {
            syn::Item::Struct(s) => {
                if let Some(m) = build_struct_model(s, module, false, false, &mut out.handled)? {
                    out.models.push(m);
                }
            }
            syn::Item::Enum(e) => {
                if let Some(m) = build_enum_model(e, module, false, false, &mut out.handled)? {
                    out.models.push(m);
                }
            }
            syn::Item::Fn(f) => {
                let attrs = collect_fn_attrs(&f.attrs, false, &mut out.handled)?;
                let path = join_path(module, &f.sig.ident.to_string());
                if attrs.pure {
                    out.push_helper(&attrs, path, module.to_vec(), &f.sig, &f.block, None, true)?;
                } else if let Some(spec) = attrs.spec.clone() {
                    let vacuous_ok = attrs.vacuous_ok.map(|(r, _)| r);
                    out.fns.push(apply_target(spec_fn(
                        path,
                        module.to_vec(),
                        &f.sig,
                        None,
                        spec,
                        vacuous_ok,
                    )?)?);
                } else {
                    attrs.reject_vacuous_ok("without an `anneal::spec` attribute")?;
                }
            }
            syn::Item::Impl(imp) => {
                let self_ty = self_spec_ty(&imp.self_ty, module);
                for ii in &imp.items {
                    let syn::ImplItem::Fn(f) = ii else { continue };
                    let attrs = collect_fn_attrs(&f.attrs, false, &mut out.handled)?;
                    if attrs.pure {
                        let base = match &imp.trait_ {
                            None => type_path(&imp.self_ty)
                                .ok()
                                .filter(|tp| !tp.contains("::"))
                                .map(|tp| join_path(module, &format!("{tp}::{}", f.sig.ident)))
                                .unwrap_or_default(),
                            Some(_) => String::new(),
                        };
                        if base.is_empty() {
                            return Err(Diagnostic::new(
                                "E_ANNEAL_SPEC_SYNTAX",
                                f.sig.span(),
                                "`#[anneal::pure]` trait impl methods require `#[anneal::trait_spec]`",
                            ));
                        }
                        out.push_helper(
                            &attrs,
                            base,
                            module.to_vec(),
                            &f.sig,
                            &f.block,
                            self_ty.as_ref(),
                            true,
                        )?;
                        continue;
                    }
                    let Some(spec) = attrs.spec.clone() else {
                        attrs.reject_vacuous_ok("without an `anneal::spec` attribute")?;
                        continue;
                    };
                    let base = match &imp.trait_ {
                        Some((None, tr, _)) if module.is_empty() => format!(
                            "<{} as {}>::{}",
                            type_path(&imp.self_ty)?,
                            trait_path(tr)?,
                            f.sig.ident
                        ),
                        None if imp.generics.params.is_empty() => type_path(&imp.self_ty)
                            .ok()
                            .filter(|tp| !tp.contains("::") && !tp.starts_with('&'))
                            .map(|tp| join_path(module, &format!("{tp}::{}", f.sig.ident)))
                            .unwrap_or_default(),
                        _ => String::new(),
                    };
                    let vacuous_ok = attrs.vacuous_ok.map(|(r, _)| r);
                    let spec_f = apply_target(spec_fn(
                        base,
                        module.to_vec(),
                        &f.sig,
                        self_ty.as_ref(),
                        spec,
                        vacuous_ok,
                    )?)?;
                    if spec_f.path.is_empty() {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_TARGET_REQUIRED",
                            f.sig.span(),
                            "this `impl` method requires an explicit `target = \"...\"` clause",
                        ));
                    }
                    out.fns.push(spec_f);
                }
            }
            syn::Item::Mod(m) => {
                if let Some((_, items)) = &m.content {
                    let mut sub = module.to_vec();
                    sub.push(m.ident.to_string());
                    collect_items(items, &sub, out)?;
                }
            }
            syn::Item::Macro(m) if is_external_spec_macro(&m.mac.path) => {
                if m.mac.path.segments.len() == 2 {
                    out.handled.push(m.mac.path.segments[0].ident.span());
                }
                parse_external(m.mac.tokens.clone(), out)?;
            }
            _ => {}
        }
    }
    Ok(())
}

/// `anneal::` uses this parser cannot follow, with a diagnostic code.
pub fn ignored_anneal_paths(stream: TokenStream, handled: &[Span]) -> Vec<(Span, &'static str)> {
    fn key(s: Span) -> (usize, usize) {
        (s.start().line, s.start().column)
    }
    fn walk(
        stream: TokenStream,
        handled: &[(usize, usize)],
        in_attr: bool,
        out: &mut Vec<(Span, &'static str)>,
    ) {
        let tts: Vec<TokenTree> = stream.into_iter().collect();
        let is_attr_bracket = |idx: usize| -> bool {
            let bang_bracket = idx >= 2
                && matches!(tts.get(idx - 2), Some(TokenTree::Punct(p)) if p.as_char() == '#')
                && matches!(tts.get(idx - 1), Some(TokenTree::Punct(p)) if p.as_char() == '!');
            let hash_bracket = idx >= 1
                && matches!(tts.get(idx - 1), Some(TokenTree::Punct(p)) if p.as_char() == '#');
            bang_bracket || hash_bracket
        };
        let colon =
            |j: usize| matches!(tts.get(j), Some(TokenTree::Punct(p)) if p.as_char() == ':');
        for (i, tt) in tts.iter().enumerate() {
            if let TokenTree::Group(g) = tt {
                let next_attr =
                    in_attr || (g.delimiter() == Delimiter::Bracket && is_attr_bracket(i));
                walk(g.stream(), handled, next_attr, out);
            }
            let TokenTree::Ident(id) = tt else { continue };
            let path = colon(i + 1) && colon(i + 2);
            if id == "anneal" {
                let renamed = matches!(tts.get(i + 1), Some(TokenTree::Ident(n)) if n == "as");
                let glob = path
                    && matches!(tts.get(i + 3), Some(TokenTree::Punct(p)) if p.as_char() == '*')
                    || path
                        && matches!(tts.get(i + 3), Some(TokenTree::Group(g))
                            if g.delimiter() == Delimiter::Brace);
                let named = path
                    && matches!(tts.get(i + 3), Some(TokenTree::Ident(n))
                        if ALL_ANNEAL_ITEMS.iter().any(|k| n == k));
                if renamed || glob {
                    out.push((id.span(), "E_ANNEAL_UNSUPPORTED_IMPORT"));
                } else if named && !handled.contains(&key(id.span())) {
                    out.push((id.span(), "E_ANNEAL_IGNORED_ATTRIBUTE"));
                }
            } else if path {
                let Some(TokenTree::Ident(n)) = tts.get(i + 3) else { continue };
                let name = n.to_string();
                let is_attr = in_attr && ALL_ANNEAL_ATTRS.contains(&name.as_str());
                let is_macro = name == "external_spec"
                    && matches!(tts.get(i + 4), Some(TokenTree::Punct(p)) if p.as_char() == '!')
                    && matches!(tts.get(i + 5), Some(TokenTree::Group(_)));
                if is_attr || is_macro {
                    out.push((id.span(), "E_ANNEAL_UNSUPPORTED_IMPORT"));
                }
            }
        }
    }
    let handled: Vec<_> = handled.iter().map(|s| key(*s)).collect();
    let mut out = Vec::new();
    walk(stream, &handled, false, &mut out);
    out
}

/// Uses of the `anneal` cfg, or of the identifier `anneal`, other than
/// `#[cfg_attr(anneal, A)]` where `A` is an accepted `anneal::...` attribute.
pub fn cfg_anneal_misuse(stream: TokenStream) -> Vec<Span> {
    fn is(id: &proc_macro2::Ident, name: &str) -> bool {
        let s = id.to_string();
        s.strip_prefix("r#").unwrap_or(&s) == name
    }
    fn mentions_anneal(stream: TokenStream) -> bool {
        stream.into_iter().any(|tt| match tt {
            TokenTree::Ident(id) => is(&id, "anneal"),
            TokenTree::Group(g) => mentions_anneal(g.stream()),
            _ => false,
        })
    }
    fn is_spec_attr(part: &[TokenTree]) -> bool {
        let colon =
            |t: Option<&TokenTree>| matches!(t, Some(TokenTree::Punct(p)) if p.as_char() == ':');
        let head = matches!(part.first(), Some(TokenTree::Ident(a)) if a == "anneal")
            && colon(part.get(1))
            && colon(part.get(2));
        let name = match part.get(3) {
            Some(TokenTree::Ident(n)) => n.to_string(),
            _ => return false,
        };
        let args_ok = match &part[4.min(part.len())..] {
            [] => true,
            [TokenTree::Group(g)] => g.delimiter() == Delimiter::Parenthesis,
            _ => false,
        };
        head && ALL_ANNEAL_ATTRS.contains(&name.as_str()) && args_ok
    }
    fn walk(
        stream: TokenStream,
        in_attr: bool,
        reported: bool,
        allow_first: bool,
        out: &mut Vec<Span>,
    ) {
        let tts: Vec<TokenTree> = stream.into_iter().collect();
        let punct = |j: Option<usize>, c: char| matches!(j.and_then(|j| tts.get(j)), Some(TokenTree::Punct(p)) if p.as_char() == c);
        let group = |j: usize| match tts.get(j) {
            Some(TokenTree::Group(g)) => Some(g.stream()),
            _ => None,
        };
        let mut covered = vec![false; tts.len() + 2];
        let mut accepted = vec![false; tts.len() + 2];
        for (i, tt) in tts.iter().enumerate() {
            if let TokenTree::Group(g) = tt {
                let attr = in_attr
                    || (g.delimiter() == Delimiter::Bracket
                        && (punct(i.checked_sub(1), '#')
                            || (punct(i.checked_sub(1), '!') && punct(i.checked_sub(2), '#'))));
                walk(g.stream(), attr, reported || covered[i], accepted[i], out);
                continue;
            }
            let TokenTree::Ident(id) = tt else { continue };
            if reported {
                continue;
            }
            let mut misused = None;
            if is(id, "anneal") {
                let joint = matches!(tts.get(i + 1),
                    Some(TokenTree::Punct(p)) if p.as_char() == ':' && p.spacing() == Spacing::Joint);
                let named = matches!(tts.get(i + 3), Some(TokenTree::Ident(n))
                    if ALL_ANNEAL_ITEMS.iter().any(|k| n == k));
                let path = *id == "anneal" && joint && punct(Some(i + 2), ':') && named;
                if !path && !(allow_first && i == 0) {
                    out.push(id.span());
                }
            } else if is(id, "cfg") && punct(Some(i + 1), '!') {
                if group(i + 2).is_some_and(mentions_anneal) {
                    misused = Some(i + 2);
                }
            } else if in_attr && is(id, "cfg") {
                if group(i + 1).is_some_and(mentions_anneal) {
                    misused = Some(i + 1);
                }
            } else if in_attr && is(id, "cfg_attr") {
                let Some(args) = group(i + 1) else { continue };
                let mut parts = split_commas(args).into_iter();
                let pred: Vec<TokenTree> = parts.next().unwrap_or_default().into_iter().collect();
                if !mentions_anneal(pred.iter().cloned().collect()) {
                    continue;
                }
                let exact = matches!(pred.as_slice(), [TokenTree::Ident(a)] if a == "anneal");
                let attrs: Vec<Vec<TokenTree>> = parts
                    .map(|p| p.into_iter().collect())
                    .filter(|p: &Vec<_>| !p.is_empty())
                    .collect();
                if exact && matches!(attrs.as_slice(), [a] if is_spec_attr(a)) {
                    accepted[i + 1] = true;
                } else {
                    misused = Some(i + 1);
                }
            }
            if let Some(args) = misused {
                out.push(id.span());
                covered[args] = true;
            }
        }
    }
    let mut out = Vec::new();
    walk(stream, false, false, false, &mut out);
    out
}

/// Checks only the syntax of an `anneal::spec(...)` argument list.
pub fn check_clause_syntax(stream: TokenStream, span: Span) -> Result<(), Diagnostic> {
    parse_clauses(stream, span).map(|_| ())
}

/// Checks only the syntax of an `anneal::model(...)` argument list.
pub fn check_model_syntax(stream: TokenStream, span: Span) -> Result<(), Diagnostic> {
    parse_model_axes(stream, span).map(|_| ())
}

/// Checks only the syntax of an `anneal::invariant(...)` predicate.
pub fn check_invariant_syntax(stream: TokenStream, span: Span) -> Result<(), Diagnostic> {
    parse_expr(stream, span).map(|_| ())
}

/// Checks only the syntax of an `anneal::law(ident, expr)` attribute.
pub fn check_law_syntax(stream: TokenStream, span: Span) -> Result<(), Diagnostic> {
    let parts = split_commas(stream);
    let [id_part, expr_part] = parts.as_slice() else {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            span,
            "`anneal::law` expects `(ident, expr)`",
        ));
    };
    if !matches!(tokenize(id_part.clone()).as_slice(), [Tok::Ident(_, _)]) {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            span,
            "`anneal::law` expects an identifier as its first argument",
        ));
    }
    parse_expr(expr_part.clone(), span).map(|_| ())
}

/// Checks only the syntax of an `anneal::lender_footprint(|self| expr)`
/// attribute.
pub fn check_lender_footprint_syntax(stream: TokenStream, span: Span) -> Result<(), Diagnostic> {
    let (binder, _) = parse_closure_clause(stream, span)?;
    if binder.is_none() {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            span,
            "`anneal::lender_footprint` expects a 1-parameter closure `|self| expr`",
        ));
    }
    Ok(())
}

/// Checks only the syntax of an `external_spec! { ... }` body.
pub fn check_external_syntax(stream: TokenStream) -> Result<(), Diagnostic> {
    parse_external(stream, &mut Collected::default())
}
