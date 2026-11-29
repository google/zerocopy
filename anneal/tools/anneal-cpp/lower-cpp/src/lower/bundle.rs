// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Bundle-level lowering driver and record translation.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use super::{
    cxx_analysis::{ctor_observes_this, raw_type_record_ids},
    function::{lower_function, records_used_by_value},
    policy::{check_abi, check_policy, lower_record, lower_ty},
    *,
};
use crate::{
    error::{malformed, Result},
    ir::{Body, Program, Terminator, Ty},
    raw::{RawBundle, RawType},
};

/// A lowered function with the records it names and the global-load stubs
/// it calls.
type LoweredFn = (Body, BTreeSet<String>, BTreeMap<String, Ty>);

pub fn lower_bundle(b: &RawBundle, opts: &Options) -> Result<Program> {
    let policy = check_policy(&b.lang_policy)?;

    let mut records = HashMap::new();
    for r in &b.records {
        if records.insert(r.id.clone(), lower_record(r)).is_some() {
            return malformed(format!("duplicate record id `{}`", r.id));
        }
    }

    let cxx = b.lang_policy.is_cplusplus;
    let record_dtors: HashMap<String, Option<String>> =
        b.records.iter().map(|r| (r.id.clone(), r.dtor_symbol.clone())).collect();
    let record_subobjects: HashMap<&str, Vec<String>> = b
        .records
        .iter()
        .map(|r| {
            let mut subs = r.base_ids.clone();
            for f in &r.fields {
                raw_type_record_ids(&f.ty, &mut subs);
            }
            (r.id.as_str(), subs)
        })
        .collect();
    let close_records = |mut set: HashSet<String>| -> HashSet<String> {
        let mut changed = true;
        while changed {
            changed = false;
            for r in &b.records {
                if !set.contains(&r.id)
                    && record_subobjects
                        .get(r.id.as_str())
                        .is_some_and(|subs| subs.iter().any(|s| set.contains(s)))
                {
                    set.insert(r.id.clone());
                    changed = true;
                }
            }
        }
        set
    };
    let mutable_records =
        close_records(b.records.iter().filter(|r| r.has_mutable).map(|r| r.id.clone()).collect());
    let mut not_copyable_seed: HashSet<String> = b
        .records
        .iter()
        .filter(|r| {
            !r.is_trivially_copyable || r.dtor_symbol.is_some() || r.has_address_dependent_ctor
        })
        .map(|r| r.id.clone())
        .collect();
    if cxx {
        for f in &b.functions {
            if ctor_observes_this(f) {
                if let Some(p0) = f.params.first() {
                    if let RawType::Ptr { pointee, .. } = &p0.ty {
                        if let RawType::Record { id } = &**pointee {
                            not_copyable_seed.insert(id.clone());
                        }
                    }
                }
            }
        }
    }
    let not_copyable = close_records(not_copyable_seed);
    let mut sigs = HashMap::new();
    let mut sig_errors = HashMap::new();
    // Records named by each function's signature.
    let mut sig_records: HashMap<&str, BTreeSet<String>> = HashMap::new();
    for f in &b.functions {
        let mut used = BTreeSet::new();
        let sig = (|| {
            let mut params = Vec::with_capacity(f.params.len());
            let mut param_non_null = Vec::with_capacity(f.params.len());
            for p in &f.params {
                params.push(lower_ty(&p.ty, &mut used)?);
                param_non_null.push(p.is_this || matches!(p.ty, RawType::Ref { .. }));
            }
            let ret = lower_ty(&f.return_ty, &mut used)?;
            check_abi(f, &params, &ret, cxx, &not_copyable)?;
            Ok(FnSig {
                params,
                ret,
                is_variadic: f.is_variadic,
                abi_cxx: cxx && !f.is_extern_c,
                param_non_null,
            })
        })();
        let fresh = match sig {
            Ok(sig) => sigs.insert(f.symbol.clone(), sig).is_none(),
            Err(e) => sig_errors.insert(f.symbol.clone(), e).is_none(),
        };
        if !fresh || sig_records.insert(&f.symbol, used).is_some() {
            return malformed(format!("duplicate function symbol `{}`", f.symbol));
        }
    }

    let entry_def_id = match &opts.entry {
        None => 0,
        Some(sym) => {
            match b.functions.iter().position(|f| &f.symbol == sym || &f.unmangled_name == sym) {
                Some(i) => i,
                None => return malformed(format!("entry `{sym}` is not in the bundle")),
            }
        }
    };
    match b.functions.get(entry_def_id) {
        Some(f) if f.is_definition => {}
        _ => return malformed("entry function is missing or has no definition"),
    }

    let mut shared = Shared {
        cxx,
        record_dtors: &record_dtors,
        mutable_records: &mutable_records,
        not_copyable: &not_copyable,
        records: &records,
        sigs: &sigs,
        sig_errors: &sig_errors,
        used_records: BTreeSet::new(),
        global_stubs: BTreeMap::new(),
    };
    // Each function is lowered with its own record and global-stub
    // accumulators so that functions left out below contribute nothing.
    let mut lower_one = |f: &RawFunction| -> Result<LoweredFn> {
        shared.used_records = sig_records[f.symbol.as_str()].clone();
        shared.global_stubs = BTreeMap::new();
        let body = lower_function(&mut shared, f)?;
        Ok((
            body,
            std::mem::take(&mut shared.used_records),
            std::mem::take(&mut shared.global_stubs),
        ))
    };
    let mut lowered: Vec<Option<LoweredFn>> = b.functions.iter().map(|_| None).collect();
    if opts.entry.is_none() {
        for (i, f) in b.functions.iter().enumerate() {
            lowered[i] = Some(lower_one(f)?);
        }
    } else {
        // With an explicit entry, lower only the functions its lowered body
        // can call, transitively. Edges are read from the lowered IR, so
        // they include implicit constructor and destructor calls; a
        // function outside this set can never run, and constructs it alone
        // uses cannot block the entry.
        let index: HashMap<&str, usize> =
            b.functions.iter().enumerate().map(|(i, f)| (f.symbol.as_str(), i)).collect();
        let mut work = vec![entry_def_id];
        while let Some(i) = work.pop() {
            if lowered[i].is_some() {
                continue;
            }
            let l = lower_one(&b.functions[i])?;
            for blk in &l.0.blocks {
                if let Terminator::Call(sym, ..) = &blk.term {
                    match index.get(sym.as_str()) {
                        Some(j) => work.push(*j),
                        None if sym.starts_with(GLOBAL_LOAD_STUB_PREFIX) => {}
                        None => return malformed(format!("call to `{sym}` outside the bundle")),
                    }
                }
            }
            lowered[i] = Some(l);
        }
    }
    let mut bodies = Vec::with_capacity(b.functions.len());
    let mut used_records = BTreeSet::new();
    let mut global_stubs: BTreeMap<String, Ty> = BTreeMap::new();
    let mut entry_out = 0;
    for (i, l) in lowered.into_iter().enumerate() {
        let Some((body, used, stubs)) = l else { continue };
        if i == entry_def_id {
            entry_out = bodies.len();
        }
        bodies.push(body);
        used_records.extend(used);
        for (stub, ty) in stubs {
            match global_stubs.get(&stub) {
                Some(prev) if *prev != ty => {
                    return malformed(format!("global `{stub}` read at two types"))
                }
                _ => {
                    global_stubs.insert(stub, ty);
                }
            }
        }
    }
    for (stub, ty) in &global_stubs {
        if sigs.contains_key(stub) || sig_errors.contains_key(stub) {
            return malformed(format!("synthesized stub `{stub}` collides with a function"));
        }
        bodies.push(Body {
            identity: stub.clone(),
            is_external: true,
            sig: Signature::c(vec![], ty.clone()),
            locals: vec![],
            blocks: vec![],
            entry_block: 0,
        });
    }

    // Transitive closure of referenced records, emitted in bundle order. A
    // non-polymorphic record that cannot be lowered (for example, one with a
    // function-pointer field) is left out when the program only ever names
    // it as a pointee: no lowered operation needs its layout, and the
    // semantics fails closed on an unknown record if one ever does.
    let by_value = records_used_by_value(&bodies, &records);
    let polymorphic: BTreeSet<&str> =
        b.records.iter().filter(|r| r.is_polymorphic).map(|r| r.id.as_str()).collect();
    let mut needed = BTreeSet::new();
    let mut opaque = BTreeSet::new();
    let mut work: Vec<String> = used_records.into_iter().collect();
    while let Some(id) = work.pop() {
        if !needed.insert(id.clone()) {
            continue;
        }
        match records.get(&id) {
            None => return malformed(format!("reference to unknown record `{id}`")),
            Some(Err(e)) if by_value.contains(&id) || polymorphic.contains(id.as_str()) => {
                return Err(e.clone())
            }
            Some(Err(_)) => {
                opaque.insert(id);
            }
            Some(Ok((_, deps))) => work.extend(deps.iter().cloned()),
        }
    }
    let records_out = b
        .records
        .iter()
        .filter(|r| needed.contains(&r.id) && !opaque.contains(&r.id))
        .map(|r| match &records[&r.id] {
            Ok((def, _)) => def.clone(),
            Err(_) => unreachable!("checked during closure"),
        })
        .collect();

    Ok(Program {
        policy,
        is_partial: bodies.iter().any(|b| b.is_external),
        records: records_out,
        bodies,
        entry_def_id: entry_out,
    })
}
