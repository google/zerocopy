// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Expression value-computation footprint and sequencing (`Ssenf::value`).

use super::*;

impl<'a> Ssenf<'a> {
    pub(super) fn value(&self, e: &RawExpr) -> Result<Footprint> {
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
