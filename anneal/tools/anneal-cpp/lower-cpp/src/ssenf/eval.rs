// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Expression footprint and sequencing checks (`Ssenf::check_full_expr`).

use super::*;

impl<'a> Ssenf<'a> {
    pub fn new(escaped: &'a HashSet<u32>) -> Self {
        Ssenf { escaped }
    }

    /// Checks one full-expression, returning its footprint.
    pub fn check_full_expr(&self, e: &RawExpr) -> Result<Footprint> {
        self.value(e)
    }

    fn read(&self, fp: &mut Footprint, loc: Loc) {
        match loc {
            Loc::Var(v) => {
                fp.reads.insert(v);
                if self.escaped.contains(&v) {
                    fp.mem_reads = true;
                }
            }
            Loc::Mem => fp.mem_reads = true,
        }
    }

    fn write(&self, fp: &mut Footprint, loc: Loc) {
        match loc {
            Loc::Var(v) => {
                fp.writes.insert(v);
                if self.escaped.contains(&v) {
                    fp.mem_writes += 1;
                }
            }
            Loc::Mem => fp.mem_writes += 1,
        }
    }

    /// The store to `loc` must not coincide with a write performed by an
    /// operand (C11 6.5.16p3: the store is sequenced only after the operands'
    /// value computations).
    fn check_store(&self, what: &str, loc: Loc, operands: &Footprint) -> Result<()> {
        match loc {
            Loc::Var(v) => {
                if operands.writes.contains(&v) {
                    return reject(
                        what,
                        format!(
                            "the store to variable #{v} is unsequenced with another write of it"
                        ),
                    );
                }
                if self.escaped.contains(&v) && operands.mem_writes > 0 {
                    return reject(
                        what,
                        format!("the store to address-taken variable #{v} is unsequenced with a memory write"),
                    );
                }
            }
            Loc::Mem => {
                if operands.mem_writes > 0 {
                    return reject(
                        what,
                        "a memory store is unsequenced with another memory write".to_owned(),
                    );
                }
                if operands.writes.iter().any(|v| self.escaped.contains(v)) {
                    return reject(
                        what,
                        "a memory store is unsequenced with a write to an address-taken local"
                            .to_owned(),
                    );
                }
            }
        }
        Ok(())
    }

    /// Footprint of computing the address designated by an lvalue.
    fn lvalue(&self, e: &RawExpr) -> Result<(Footprint, Loc)> {
        match &e.kind {
            // A reference designates some object in memory.
            RawExprKind::VarRef { is_ref_binding: true, .. } => {
                Ok((Footprint::default(), Loc::Mem))
            }
            RawExprKind::VarRef { var_id, .. } => Ok((Footprint::default(), Loc::Var(*var_id))),
            RawExprKind::Cast { kind: CastKind::Noop | CastKind::DerivedToBase { .. }, sub }
                if e.is_lvalue =>
            {
                self.lvalue(sub)
            }
            RawExprKind::MaterializeTemporary { sub, .. } => Ok((self.value(sub)?, Loc::Mem)),
            // A fresh unnamed object, conservatively treated as memory.
            RawExprKind::CompoundLiteral { init, .. } => Ok((self.value(init)?, Loc::Mem)),
            RawExprKind::GlobalRef { .. } => Ok((Footprint::default(), Loc::Mem)),
            RawExprKind::Paren { sub } | RawExprKind::ExprWithCleanups { sub } => self.lvalue(sub),
            RawExprKind::Unary { op: UnaryOp::Deref, sub } => Ok((self.value(sub)?, Loc::Mem)),
            RawExprKind::ArraySubscript { base, idx } => {
                let (b, loc) = match &strip_parens(base).kind {
                    // `local_array[i]` designates (part of) the local itself.
                    RawExprKind::Cast { kind: CastKind::ArrayToPointerDecay, sub } => {
                        let (fp, loc) = self.lvalue(sub)?;
                        (
                            fp,
                            match loc {
                                Loc::Var(v) if !self.escaped.contains(&v) => Loc::Var(v),
                                _ => Loc::Mem,
                            },
                        )
                    }
                    _ => (self.value(base)?, Loc::Mem),
                };
                let i = self.value(idx)?;
                check_siblings("array subscript", &[b.clone(), i.clone()])?;
                Ok((b.union(i), loc))
            }
            RawExprKind::Member { base, is_arrow, .. } => {
                if *is_arrow {
                    Ok((self.value(base)?, Loc::Mem))
                } else {
                    self.lvalue(base)
                }
            }
            // C++: an assignment is an lvalue designating its left operand,
            // after the store.
            RawExprKind::Binary {
                op: BinaryOp::Assign | BinaryOp::CompoundAssign(_), lhs, ..
            } if e.is_lvalue => {
                let fp = self.value(e)?;
                Ok((fp, self.lvalue(lhs)?.1))
            }
            // Any other lvalue form is rejected later by lowering; treat it as
            // an opaque memory location here.
            _ => Ok((self.value(e)?, Loc::Mem)),
        }
    }

    fn value(&self, e: &RawExpr) -> Result<Footprint> {
        match &e.kind {
            RawExprKind::IntLit { .. }
            | RawExprKind::BoolLit { .. }
            | RawExprKind::SizeofOrAlignof { .. }
            | RawExprKind::CxxThis
            | RawExprKind::NullptrLit
            | RawExprKind::ImplicitValueInit
            | RawExprKind::Unsupported { .. } => Ok(Footprint::default()),
            RawExprKind::ExprWithCleanups { sub }
            | RawExprKind::MaterializeTemporary { sub, .. }
            | RawExprKind::CompoundLiteral { init: sub, .. } => self.value(sub),
            RawExprKind::BindTemporary { sub, .. } => {
                let mut fp = self.value(sub)?;
                fp.calls += 1;
                fp.mem_reads = true;
                Ok(fp)
            }
            RawExprKind::BuiltinBitCast { sub, .. } => {
                let (mut fp, loc) = self.lvalue(sub)?;
                self.read(&mut fp, loc);
                Ok(fp)
            }
            RawExprKind::Construct { args, param_is_ref, is_trivial, is_copy_or_move, .. } => {
                let mut fps = Vec::with_capacity(args.len());
                for (i, a) in args.iter().enumerate() {
                    let by_ref = param_is_ref.get(i).copied().unwrap_or(false);
                    fps.push(if by_ref || (*is_trivial && *is_copy_or_move) {
                        let (mut fp, loc) = self.lvalue(a)?;
                        self.read(&mut fp, loc);
                        fp
                    } else {
                        self.value(a)?
                    });
                }
                check_siblings("constructor arguments", &fps)?;
                let mut fp = fps.into_iter().fold(Footprint::default(), Footprint::union);
                if !*is_trivial {
                    fp.calls += 1;
                    fp.mem_reads = true;
                }
                Ok(fp)
            }
            // An lvalue used without conversion contributes only its address.
            RawExprKind::VarRef { .. } | RawExprKind::GlobalRef { .. } => Ok(Footprint::default()),
            RawExprKind::Paren { sub } => self.value(sub),
            RawExprKind::Cast { kind, sub } => match kind {
                CastKind::LvalueToRvalue => {
                    let (mut fp, loc) = self.lvalue(sub)?;
                    self.read(&mut fp, loc);
                    Ok(fp)
                }
                CastKind::ArrayToPointerDecay => Ok(self.lvalue(sub)?.0),
                _ => self.value(sub),
            },
            RawExprKind::Unary { op, sub } => match op {
                UnaryOp::AddrOf => Ok(self.lvalue(sub)?.0),
                UnaryOp::Deref => self.value(sub),
                UnaryOp::PreInc | UnaryOp::PreDec | UnaryOp::PostInc | UnaryOp::PostDec => {
                    let (mut fp, loc) = self.lvalue(sub)?;
                    self.check_store("increment/decrement", loc, &fp)?;
                    self.read(&mut fp, loc);
                    self.write(&mut fp, loc);
                    Ok(fp)
                }
                UnaryOp::Plus | UnaryOp::Minus | UnaryOp::BitNot | UnaryOp::LogNot => {
                    self.value(sub)
                }
            },
            RawExprKind::Binary { op, lhs, rhs, .. } => match op {
                BinaryOp::LogAnd | BinaryOp::LogOr | BinaryOp::Comma => {
                    Ok(self.value(lhs)?.union(self.value(rhs)?))
                }
                BinaryOp::Assign | BinaryOp::CompoundAssign(_) => {
                    let (mut l, loc) = self.lvalue(lhs)?;
                    if matches!(op, BinaryOp::CompoundAssign(_)) {
                        self.read(&mut l, loc);
                    }
                    let r = self.value(rhs)?;
                    check_siblings("assignment", &[l.clone(), r.clone()])?;
                    let mut fp = l.union(r);
                    self.check_store("assignment", loc, &fp)?;
                    self.write(&mut fp, loc);
                    Ok(fp)
                }
                _ => {
                    let l = self.value(lhs)?;
                    let r = self.value(rhs)?;
                    check_siblings("binary operator", &[l.clone(), r.clone()])?;
                    Ok(l.union(r))
                }
            },
            RawExprKind::Conditional { cond, then_expr, else_expr } => {
                Ok(self.value(cond)?.union(self.value(then_expr)?).union(self.value(else_expr)?))
            }
            RawExprKind::ArraySubscript { .. } | RawExprKind::Member { .. } => {
                Ok(self.lvalue(e)?.0)
            }
            RawExprKind::Call {
                args,
                implicit_object,
                implicit_object_is_ptr,
                param_is_ref,
                ..
            } => {
                let mut fps = Vec::with_capacity(args.len() + 1);
                if let Some(o) = implicit_object {
                    fps.push(if *implicit_object_is_ptr {
                        self.value(o)?
                    } else {
                        self.lvalue(o)?.0
                    });
                }
                for (i, a) in args.iter().enumerate() {
                    if param_is_ref.get(i).copied().unwrap_or(false) {
                        fps.push(self.lvalue(a)?.0);
                    } else {
                        fps.push(self.value(a)?);
                    }
                }
                check_siblings("call arguments", &fps)?;
                let mut fp = fps.into_iter().fold(Footprint::default(), Footprint::union);
                fp.calls += 1;
                fp.mem_reads = true;
                Ok(fp)
            }
            RawExprKind::InitList { inits, .. } => {
                let mut fps = Vec::with_capacity(inits.len());
                for i in inits {
                    fps.push(self.value(i)?);
                }
                check_siblings("initializer list", &fps)?;
                Ok(fps.into_iter().fold(Footprint::default(), Footprint::union))
            }
        }
    }
}
