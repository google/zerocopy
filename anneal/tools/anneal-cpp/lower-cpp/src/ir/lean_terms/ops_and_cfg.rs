// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Lean term renderers for operators, expressions, statements, terminators,
//! and CFG headers.

use super::*;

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
    pub(in super::super) fn lean(&self) -> String {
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
    pub(in super::super) fn lean(&self) -> String {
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

pub(in super::super) fn lean_ident_suffix(s: &str) -> String {
    s.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect()
}

impl LocalDecl {
    pub(in super::super) fn lean(&self) -> String {
        format!("{{ ty := {}, isParam := {} }}", self.ty.lean(), lean_bool(self.is_param))
    }
}

impl Signature {
    pub(in super::super) fn lean(&self) -> String {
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
