// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Single-function lowering driver and post-lowering record collection.

use std::collections::{BTreeSet, HashSet};

use super::{
    cxx_analysis::collect_escaped_stmt,
    helpers::collect_static_consts,
    policy::{checked_dtor, ptr_to},
    *,
};
use crate::{
    error::{malformed, unsupported, Result},
    ir::{Body, Expr, LocalDecl, Place, Proj, Signature, Stmt, Terminator, Ty},
    raw::{MethodKind, RawCtorInit, RawFunction, RawStmt, RawType},
    ssenf::{collect_escaped, collect_written_vars_expr, collect_written_vars_stmt},
};

pub(super) fn lower_function(shared: &mut Shared<'_>, f: &RawFunction) -> Result<Body> {
    let sig = shared.sig(&f.symbol)?;
    let (params, ret) = (sig.params.clone(), sig.ret.clone());
    let (abi_cxx, param_non_null) = (sig.abi_cxx, sig.param_non_null.clone());
    if !f.is_definition {
        return Ok(Body {
            identity: f.symbol.clone(),
            is_external: true,
            sig: Signature { params, ret, abi_cxx, param_non_null },
            locals: vec![],
            blocks: vec![],
            entry_block: 0,
        });
    }
    if sig.is_variadic {
        return unsupported(format!("variadic definition `{}`", f.symbol));
    }
    let body = f.body.as_ref().expect("definitions have bodies (checked at parse)");
    for p in &f.params {
        if p.dtor_symbol.is_some() {
            return unsupported(format!(
                "`{}`: by-value parameter `{}` with a non-trivial destructor",
                f.symbol, p.name
            ));
        }
    }
    let ret_is_ref = matches!(f.return_ty, RawType::Ref { .. });
    let mut escaped = HashSet::new();
    collect_escaped_stmt(body, ret_is_ref, &mut escaped);
    let mut written_vars = HashSet::new();
    collect_written_vars_stmt(body, &mut written_vars);
    for ci in &f.ctor_inits {
        if let RawCtorInit::Field { init, .. } | RawCtorInit::Base { init, .. } = ci {
            collect_escaped(init, &mut escaped);
            collect_written_vars_expr(init, &mut written_vars);
        }
    }
    let mut top_level_vars = HashSet::new();
    fn collect_top_level_decls(s: &RawStmt, out: &mut HashSet<u32>) {
        match s {
            RawStmt::Decl { var_id, .. } => {
                out.insert(*var_id);
            }
            RawStmt::DeclGroup(v) => {
                for d in v {
                    collect_top_level_decls(d, out);
                }
            }
            RawStmt::Label { sub, .. } => collect_top_level_decls(sub, out),
            _ => {}
        }
    }
    if let RawStmt::Compound(v) = body {
        for s in v {
            collect_top_level_decls(s, &mut top_level_vars);
        }
    }
    let mut locals =
        vec![LocalDecl { ty: ret.clone(), is_param: false, debug_name: "return".into() }];
    for (p, t) in f.params.iter().zip(&params) {
        locals.push(LocalDecl { ty: t.clone(), is_param: true, debug_name: p.name.clone() });
    }
    let mut fl = FnLower {
        shared,
        symbol: f.symbol.clone(),
        ret_ty: ret,
        num_params: params.len(),
        locals,
        var_map: HashMap::new(),
        blocks: vec![(Vec::new(), None)],
        cur: 0,
        targets: Vec::new(),
        switches: Vec::new(),
        labels: HashMap::new(),
        defined_labels: HashSet::new(),
        label_scopes: HashMap::new(),
        pending_gotos: Vec::new(),
        scope_ids: Vec::new(),
        next_scope_id: 0,
        escaped,
        written_vars,
        top_level_vars,
        temp_counter: 0,
        scopes: Vec::new(),
        fe_temps: Vec::new(),
        fe_entry_bb: None,
        cond_depth: 0,
        in_cond: false,
        has_this: f.params.first().is_some_and(|p| p.is_this),
        ret_is_ref,
        dtor_epilogue: Vec::new(),
        abi_cxx,
        param_non_null,
    };
    let mut statics = Vec::new();
    collect_static_consts(body, &mut statics);
    for s in statics {
        fl.hoist_static_const(s)?;
    }
    if fl.shared.cxx {
        // A virtual method's body is ordinary code; virtual dispatch is Rung 2
        // and is rejected at every call site (and every polymorphic record).
        if !f.ctor_inits.is_empty() {
            fl.ctor_inits(&f.ctor_inits)?;
        }
        if f.method_kind == MethodKind::Dtor {
            let this_ty = fl.this_ty()?;
            for d in &f.subobject_dtors {
                let dtor = checked_dtor(&d.dtor_symbol)?;
                let arg = match (d.field_idx, d.offset_bytes) {
                    (Some(idx), _) => {
                        if fl.record_def(&d.record_id)?.is_union {
                            return malformed(format!(
                                "union `{}` destructor has implicit member destructor",
                                d.record_id
                            ));
                        }
                        let base = Place::local(1).with(Proj::Deref);
                        let (fp, fty) = fl.field_place(base, &d.record_id, idx)?;
                        Expr::AddrOf(fp, ptr_to(&fty))
                    }
                    (None, Some(0)) => {
                        let bty = Ty::Record(d.record_id.clone());
                        Expr::PtrCast(
                            ptr_to(&bty),
                            Box::new(Expr::ReadPlace(Place::local(1), this_ty.clone())),
                        )
                    }
                    _ => {
                        return unsupported(format!(
                            "destructor of base `{}` at a non-zero or virtual offset",
                            d.record_id
                        ))
                    }
                };
                fl.dtor_epilogue.push((arg, dtor));
            }
        }
    } else if f.method_kind != MethodKind::Free || !f.ctor_inits.is_empty() {
        return malformed(format!("C++ member function `{}` in a C bundle", f.symbol));
    }
    fl.stmt(body)?;
    if fl.shared.cxx && fl.ret_ty == Ty::Void && fl.blocks[fl.cur].1.is_none() {
        fl.epilogue()?;
    }
    fl.finish()
}

/// Records whose layout the program depends on: every record type that
/// appears in a lowered body other than as the pointee of a pointer type,
/// closed under by-value fields.
pub(super) fn records_used_by_value(
    bodies: &[Body],
    records: &HashMap<String, Result<(RecordDef, BTreeSet<String>)>>,
) -> BTreeSet<String> {
    fn ty(t: &Ty, out: &mut BTreeSet<String>) {
        match t {
            Ty::Record(r) => {
                out.insert(r.clone());
            }
            Ty::Array(e, _) => ty(e, out),
            Ty::Void | Ty::Bool | Ty::Int(..) | Ty::Ptr(..) => {}
        }
    }
    fn place(p: &Place, out: &mut BTreeSet<String>) {
        for proj in &p.projs {
            match proj {
                Proj::Deref => {}
                Proj::Field(r, _, t) => {
                    out.insert(r.clone());
                    ty(t, out);
                }
                Proj::Index(t, _) => ty(t, out),
                Proj::Bitfield(r, ..) => {
                    out.insert(r.clone());
                }
            }
        }
    }
    fn expr(e: &Expr, out: &mut BTreeSet<String>) {
        match e {
            Expr::ConstInt(..) | Expr::ConstBool(_) => {}
            Expr::NullPtr(t) => ty(t, out),
            Expr::ReadPlace(p, t) | Expr::AddrOf(p, t) => {
                place(p, out);
                ty(t, out);
            }
            Expr::Unary(_, t, a) | Expr::PtrCast(t, a) => {
                ty(t, out);
                expr(a, out);
            }
            Expr::Binary(_, t, a, b) => {
                ty(t, out);
                expr(a, out);
                expr(b, out);
            }
            Expr::IntCast(.., a) | Expr::IntToBool(a) | Expr::BoolToInt(_, _, a) => expr(a, out),
            Expr::PtrAdd(el, t, a, b) => {
                ty(el, out);
                ty(t, out);
                expr(a, out);
                expr(b, out);
            }
            Expr::BitCast(f, t, a) => {
                ty(f, out);
                ty(t, out);
                expr(a, out);
            }
        }
    }
    let mut out = BTreeSet::new();
    for b in bodies {
        for t in b.sig.params.iter().chain([&b.sig.ret]).chain(b.locals.iter().map(|l| &l.ty)) {
            ty(t, &mut out);
        }
        for blk in &b.blocks {
            for st in &blk.stmts {
                match st {
                    Stmt::StorageLive(_) | Stmt::StorageDead(_) => {}
                    Stmt::Assign(p, t, e) => {
                        place(p, &mut out);
                        ty(t, &mut out);
                        expr(e, &mut out);
                    }
                    Stmt::ZeroInit(p, t) => {
                        place(p, &mut out);
                        ty(t, &mut out);
                    }
                }
            }
            match &blk.term {
                Terminator::Branch(c, ..) => expr(c, &mut out),
                Terminator::Call(_, args, dst, _) => {
                    for a in args {
                        expr(a, &mut out);
                    }
                    if let Some((p, t)) = dst {
                        place(p, &mut out);
                        ty(t, &mut out);
                    }
                }
                Terminator::Goto(_) | Terminator::Ret | Terminator::Unreachable => {}
            }
        }
    }
    let mut work: Vec<String> = out.iter().cloned().collect();
    while let Some(id) = work.pop() {
        if let Some(Ok((def, _))) = records.get(&id) {
            let mut fields = BTreeSet::new();
            for f in &def.fields {
                ty(&f.ty, &mut fields);
            }
            for r in fields {
                if out.insert(r.clone()) {
                    work.push(r);
                }
            }
        }
    }
    out
}
