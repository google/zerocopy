// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Lean rendering helpers and term-level AST node renderers.

use super::*;

// -------------------------------------------------------------------------
// Lean rendering
// -------------------------------------------------------------------------

pub(super) fn lean_str(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            ' '..='~' => out.push(c),
            c if (c as u32) < 0x80 => {
                let _ = write!(out, "\\x{:02x}", c as u32);
            }
            // Every other Basic Multilingual Plane character, including all
            // bidirectional and other format controls, is escaped so the
            // emitted source reads the same in every viewer. Lean has no
            // escape for supplementary-plane characters; none of them is a
            // bidirectional control, and inside a string literal they cannot
            // end the literal.
            c if (c as u32) <= 0xffff => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Text from the bundle made safe to place inside a Lean comment: anything
/// but printable ASCII becomes `?` (so no newline ends a line comment and no
/// format character hides text), and `-/` and `/-` are split so a block
/// comment can neither close nor nest.
pub(crate) fn comment_text(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        let c = if matches!(c, ' '..='~') { c } else { '?' };
        if matches!((out.chars().last(), c), (Some('-'), '/') | (Some('/'), '-')) {
            out.push(' ');
        }
        out.push(c);
    }
    out
}

pub(super) fn lean_bool(b: bool) -> &'static str {
    if b {
        "true"
    } else {
        "false"
    }
}

/// `Int` literals are spelled with constructors so the file needs no `Neg` /
/// `OfNat Int` instances beyond the prelude.
fn lean_int(v: i128) -> String {
    if v >= 0 {
        format!("(Int.ofNat {v})")
    } else {
        format!("(Int.negSucc {})", (-(v + 1)) as u128)
    }
}

pub(super) fn lean_list(items: Vec<String>) -> String {
    if items.is_empty() {
        "[]".to_owned()
    } else {
        format!("[{}]", items.join(", "))
    }
}

impl Width {
    fn lean(self) -> &'static str {
        match self {
            Width::W8 => "CppIntWidth.w8",
            Width::W16 => "CppIntWidth.w16",
            Width::W32 => "CppIntWidth.w32",
            Width::W64 => "CppIntWidth.w64",
            Width::W128 => "CppIntWidth.w128",
        }
    }
}

impl Sign {
    fn lean(self) -> &'static str {
        match self {
            Sign::Signed => "Signedness.signed",
            Sign::Unsigned => "Signedness.unsigned",
        }
    }
}

impl Ty {
    pub fn lean(&self) -> String {
        match self {
            Ty::Void => "CppTy.void".to_owned(),
            Ty::Bool => "CppTy.bool".to_owned(),
            Ty::Int(w, s, c) => format!("(CppTy.int {} {} {})", w.lean(), s.lean(), lean_bool(*c)),
            Ty::Ptr(p, c, r, a) => format!(
                "(CppTy.ptr {} {} {} {})",
                p.lean(),
                lean_bool(*c),
                lean_bool(*r),
                lean_bool(*a)
            ),
            Ty::Array(e, n) => format!("(CppTy.array {} {n})", e.lean()),
            Ty::Record(id) => format!("(CppTy.record {})", lean_str(id)),
        }
    }
}

impl Proj {
    fn lean(&self) -> String {
        match self {
            Proj::Deref => "CppProjElem.deref".to_owned(),
            Proj::Field(r, i, t) => format!("(CppProjElem.field {} {i} {})", lean_str(r), t.lean()),
            Proj::Index(t, l) => format!("(CppProjElem.index {} {l})", t.lean()),
            Proj::Bitfield(r, i, o, w, s) => {
                format!("(CppProjElem.bitfield {} {i} {o} {w} {})", lean_str(r), lean_bool(*s))
            }
        }
    }
}

impl Place {
    fn lean(&self) -> String {
        format!(
            "{{ base := {}, projs := {} }}",
            self.base,
            lean_list(self.projs.iter().map(Proj::lean).collect())
        )
    }
}

impl UnOp {
    fn lean(self) -> &'static str {
        match self {
            UnOp::Neg => "CppUnOp.neg",
            UnOp::BitNot => "CppUnOp.bitNot",
            UnOp::LogNot => "CppUnOp.logNot",
        }
    }
}

impl BinOp {
    fn lean(self) -> &'static str {
        match self {
            BinOp::Add => "CppBinOp.add",
            BinOp::Sub => "CppBinOp.sub",
            BinOp::Mul => "CppBinOp.mul",
            BinOp::Div => "CppBinOp.div",
            BinOp::Rem => "CppBinOp.rem",
            BinOp::Shl => "CppBinOp.shl",
            BinOp::Shr => "CppBinOp.shr",
            BinOp::BitAnd => "CppBinOp.bitAnd",
            BinOp::BitOr => "CppBinOp.bitOr",
            BinOp::BitXor => "CppBinOp.bitXor",
            BinOp::Eq => "CppBinOp.eq",
            BinOp::Ne => "CppBinOp.ne",
            BinOp::Lt => "CppBinOp.lt",
            BinOp::Le => "CppBinOp.le",
            BinOp::Gt => "CppBinOp.gt",
            BinOp::Ge => "CppBinOp.ge",
        }
    }
}

impl Expr {
    pub fn lean(&self) -> String {
        match self {
            Expr::ConstInt(w, s, c, v) => format!(
                "(CppExpr.constInt {} {} {} {})",
                w.lean(),
                s.lean(),
                lean_bool(*c),
                lean_int(*v)
            ),
            Expr::ConstBool(b) => format!("(CppExpr.constBool {})", lean_bool(*b)),
            Expr::NullPtr(t) => format!("(CppExpr.nullPtr {})", t.lean()),
            Expr::ReadPlace(p, t) => format!("(CppExpr.readPlace {} {})", p.lean(), t.lean()),
            Expr::AddrOf(p, t) => format!("(CppExpr.addrOf {} {})", p.lean(), t.lean()),
            Expr::Unary(op, t, a) => {
                format!("(CppExpr.unary {} {} {})", op.lean(), t.lean(), a.lean())
            }
            Expr::Binary(op, t, l, r) => {
                format!("(CppExpr.binary {} {} {} {})", op.lean(), t.lean(), l.lean(), r.lean())
            }
            Expr::IntCast(fw, fs, tw, ts, tc, a) => format!(
                "(CppExpr.intCast {} {} {} {} {} {})",
                fw.lean(),
                fs.lean(),
                tw.lean(),
                ts.lean(),
                lean_bool(*tc),
                a.lean()
            ),
            Expr::IntToBool(a) => format!("(CppExpr.intToBool {})", a.lean()),
            Expr::BoolToInt(w, s, a) => {
                format!("(CppExpr.boolToInt {} {} {})", w.lean(), s.lean(), a.lean())
            }
            Expr::PtrAdd(e, p, b, o) => {
                format!("(CppExpr.ptrAdd {} {} {} {})", e.lean(), p.lean(), b.lean(), o.lean())
            }
            Expr::PtrCast(t, a) => format!("(CppExpr.ptrCast {} {})", t.lean(), a.lean()),
            Expr::BitCast(f, t, a) => {
                format!("(CppExpr.bitCast {} {} {})", f.lean(), t.lean(), a.lean())
            }
        }
    }
}

impl Stmt {
    pub(super) fn lean(&self) -> String {
        match self {
            Stmt::StorageLive(l) => format!("CppStmt.storageLive {l}"),
            Stmt::StorageDead(l) => format!("CppStmt.storageDead {l}"),
            Stmt::Assign(p, t, e) => {
                format!("CppStmt.assign {} {} {}", p.lean(), t.lean(), e.lean())
            }
            Stmt::ZeroInit(p, t) => format!("CppStmt.zeroInit {} {}", p.lean(), t.lean()),
        }
    }
}

impl Terminator {
    pub(super) fn lean(&self) -> String {
        match self {
            Terminator::Goto(b) => format!("CppTerminator.goto {b}"),
            Terminator::Branch(c, t, f) => format!("CppTerminator.branch {} {t} {f}", c.lean()),
            Terminator::Call(callee, args, dst, next) => format!(
                "CppTerminator.call {} {} {} {next}",
                lean_str(callee),
                lean_list(args.iter().map(Expr::lean).collect()),
                match dst {
                    None => "none".to_owned(),
                    Some((p, t)) => format!("(some ({}, {}))", p.lean(), t.lean()),
                }
            ),
            Terminator::Ret => "CppTerminator.ret".to_owned(),
            Terminator::Unreachable => "CppTerminator.unreachable".to_owned(),
        }
    }
}

pub(super) fn lean_ident_suffix(s: &str) -> String {
    s.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect()
}

impl LocalDecl {
    pub(super) fn lean(&self) -> String {
        format!("{{ ty := {}, isParam := {} }}", self.ty.lean(), lean_bool(self.is_param))
    }
}

impl Signature {
    pub(super) fn lean(&self) -> String {
        let abi = if self.abi_cxx { "CppAbiKind.cxxItanium" } else { "CppAbiKind.c" };
        let params = lean_list(self.params.iter().map(Ty::lean).collect());
        if self.param_non_null.iter().any(|b| *b) {
            format!(
                "{{ abi := {abi}, params := {params}, ret := {}, paramNonNull := {} }}",
                self.ret.lean(),
                lean_list(self.param_non_null.iter().map(|b| lean_bool(*b).to_owned()).collect())
            )
        } else {
            format!("{{ abi := {abi}, params := {params}, ret := {} }}", self.ret.lean())
        }
    }
}
