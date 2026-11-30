// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Lowers Rust-syntax Anneal specifications, specification models, and type
//! invariants to `Spec.lean` and `spec-surface.golden.json`.
//!
//! The surface language attaches to Rust code in two forms that share one
//! grammar: inert inline attributes (`#[cfg_attr(anneal, anneal::spec(...))]`)
//! and out-of-tree companion files (`anneal::external_spec! { ... }`). Both
//! lower deterministically to a declarative `Spec.lean` built on
//! `Trusted.Framework.MirEnvelopeSpec`, accompanied by
//! `spec-surface.golden.json`, which `cargo-anneal`'s `spec-preflight` and
//! target audit check like any hand-written specification. Nothing here is
//! trusted: a lowering bug can only produce a `Spec.lean` that reviewers read
//! and the auditor checks.

pub mod ast;
pub mod check;
pub mod closure;
pub mod diag;
mod emit;
pub mod parse;
pub mod resolve;

use std::collections::{BTreeMap, BTreeSet};

pub use closure::{CapturedBodySummary, CapturedProgramSummary, Scope};
pub use diag::{Diagnostic, SourceMap, SrcSpan};
pub use emit::Lowered;
use proc_macro2::Span;

/// One Rust input file.
pub struct Source {
    /// The path recorded in diagnostics and `spec_span_map.json`.
    pub label: String,
    pub text: String,
    /// The module path of the file within its crate (empty for the crate
    /// root or for companion files that only contain `external_spec!`).
    pub module: Vec<String>,
}

/// A diagnostic and the index of the [`Source`] it refers to.
pub struct LowerError {
    pub file: usize,
    pub diag: Diagnostic,
}

impl LowerError {
    pub fn render(&self, sources: &[Source]) -> String {
        let src = &sources[self.file];
        self.diag.render(&src.label, &SourceMap::new(&src.text))
    }
}

/// Derives a module path from a source path relative to the crate's `src/`
/// directory, following Rust's file layout (`a/b.rs` and `a/b/mod.rs` are
/// `a::b`; `lib.rs` and `main.rs` are the root).
pub fn module_path(rel: &str) -> Vec<String> {
    let rel = rel.strip_suffix(".rs").unwrap_or(rel);
    let mut parts: Vec<String> =
        rel.split('/').filter(|p| !p.is_empty()).map(String::from).collect();
    if parts.len() == 1 && (parts[0] == "lib" || parts[0] == "main") {
        parts.clear();
    }
    if parts.last().is_some_and(|p| p == "mod") {
        parts.pop();
    }
    parts
}

/// The layout of the lowering's output.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Format {
    /// `Spec.lean` in namespace `Spec`, plus `spec_span_map.json` and
    /// `spec-surface.golden.json`.
    #[default]
    V1,
    /// One span-free Lean module, `Specs/<crate>/<claim>.lean`, in namespace
    /// `Specs.<crate>.<claim>`, plus `spec-surface.golden.json`. It records no
    /// Rust source positions, so edits elsewhere in the Rust file leave it
    /// unchanged.
    V2Module,
}

/// Which items to lower and how to write them.
#[derive(Clone, Debug, Default)]
pub struct Options {
    /// Lower only these items (`rust-path-v1` paths without the scheme).
    pub targets: Vec<String>,
    /// Lower only the items whose claim ([`ast::SpecFn::claim_id`]) is this.
    pub claim: Option<String>,
    pub format: Format,
    /// The crate component of the `Format::V2Module` namespace.
    pub crate_slug: Option<String>,
    /// Verification scope recorded in `MirEnvelopeSpec.gaps` (defaults to
    /// [`Scope::Unit`]; must match `capture.scope` when `capture` is `Some`).
    pub scope: Scope,
    /// Optional `capture.json` summary used to synthesize default UB-freedom
    /// entries for unannotated safe callees, synthesize Mode-A contracts for
    /// captured inline `#[anneal::pure]` functions, and reject unannotated
    /// `unsafe` callees.
    pub capture: Option<CapturedProgramSummary>,
}

impl Options {
    fn selecting(&self) -> bool {
        !self.targets.is_empty() || self.claim.is_some()
    }

    /// Checks that the options are consistent, returning the Lean namespace
    /// the output is written in.
    pub fn validate(&self) -> Result<String, String> {
        self.validate_names().map(|(ns, _)| ns)
    }

    fn validate_names(&self) -> Result<(String, String), String> {
        if let Some(cap) = &self.capture {
            if !matches!(cap.mir_profile_version, 1 | 2) {
                return Err(format!(
                    "unsupported capture `mir_profile_version` {} (expected 1 or 2)",
                    cap.mir_profile_version
                ));
            }
            if cap.scope != self.scope {
                return Err(format!(
                    "`Options::scope` ({:?}) conflicts with capture JSON scope ({:?})",
                    self.scope, cap.scope
                ));
            }
        }
        match self.format {
            Format::V1 if self.crate_slug.is_some() => {
                Err("`--crate-slug` needs `--format v2-module`".into())
            }
            Format::V1 => {
                let ns = check::SPEC_NAMESPACE.to_string();
                Ok((ns.clone(), ns))
            }
            Format::V2Module => {
                let (Some(slug), Some(claim)) = (&self.crate_slug, &self.claim) else {
                    return Err("`--format v2-module` needs `--crate-slug` and `--claim`".into());
                };
                for (what, id) in [("crate slug", slug), ("claim", claim)] {
                    if !parse::is_claim_ident(id) {
                        return Err(format!(
                            "`{}` is not a valid {what} for `--format v2-module`: use 1 to 64 \
                             ASCII letters, digits, and `_`, starting with a letter, other than \
                             a reserved Lean or Anneal name (give the item an explicit \
                             `claim = \"...\"` if its derived claim is not valid)",
                            id.escape_debug()
                        ));
                    }
                }
                Ok((
                    format!("{}.«{slug}».«{claim}»", check::SPECS_ROOT),
                    format!("{}.{slug}.{claim}", check::SPECS_ROOT),
                ))
            }
        }
    }
}

/// One specified item, as reported by [`list_targets`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TargetInfo {
    /// The item's `rust-path-v1` path, without the scheme.
    pub target: String,
    /// The claim the item belongs to.
    pub claim: String,
    /// The index of the [`Source`] that specifies it.
    pub file: usize,
    /// Whether it is specified in `anneal::external_spec!` (rather than by
    /// an inline attribute).
    pub external: bool,
}

/// Parses, checks, and lowers `sources` into one specification unit.
pub fn lower(sources: &[Source]) -> Result<Lowered, Vec<LowerError>> {
    lower_with(sources, &Options::default())
}

/// Lists every item `sources` specify, sorted by path; `sources` may specify
/// no items at all.
pub fn list_targets(sources: &[Source]) -> Result<Vec<TargetInfo>, Vec<LowerError>> {
    let (fns, _, _) = collect(sources)?;
    Ok(fns
        .iter()
        .map(|f| TargetInfo {
            target: f.path.clone(),
            claim: f.claim_id(),
            file: f.file,
            external: f.external,
        })
        .collect())
}

fn resolve_unannotated_callees(
    fns: &[(&ast::SpecFn, check::LoweredFn)],
    opts: &Options,
) -> Result<(Scope, Vec<CapturedBodySummary>), Vec<LowerError>> {
    let Some(cap) = &opts.capture else {
        return Ok((opts.scope, Vec::new()));
    };
    let annotated_ids: BTreeSet<String> =
        fns.iter().map(|(f, _)| format!("rust-path-v1::{}", f.path)).collect();
    let mut errors = Vec::new();
    let mut safe_callees = Vec::new();
    for body in &cap.bodies {
        if annotated_ids.contains(&body.identity) {
            continue;
        }
        if body.is_unsafe {
            let short = body.identity.strip_prefix("rust-path-v1::").unwrap_or(&body.identity);
            errors.push(LowerError {
                file: 0,
                diag: Diagnostic::new(
                    "E_ANNEAL_UNANNOTATED_UNSAFE_CALLEE",
                    Span::call_site(),
                    format!(
                        "captured `unsafe` body `{short}` has no `anneal::spec` contract; \
                         `unsafe` callees cannot receive an implicit contract"
                    ),
                )
                .help(
                    "add an explicit `#[cfg_attr(anneal, anneal::spec(...))]` or `external_spec!` \
                     entry",
                ),
            });
        } else {
            safe_callees.push(body.clone());
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    Ok((cap.scope, safe_callees))
}

fn collect_ty_model_deps(ty: &ast::Ty, out: &mut Vec<String>) {
    match ty {
        ast::Ty::Adt { path, args } => {
            out.push(path.clone());
            for a in args {
                collect_ty_model_deps(a, out);
            }
        }
        ast::Ty::Seq(i)
        | ast::Ty::Option(i)
        | ast::Ty::Array(i, _)
        | ast::Ty::Slice(i)
        | ast::Ty::Ref { inner: i, .. }
        | ast::Ty::RawPtr { inner: i, .. } => collect_ty_model_deps(i, out),
        ast::Ty::Result(ok, err) => {
            collect_ty_model_deps(ok, out);
            collect_ty_model_deps(err, out);
        }
        ast::Ty::Tuple(ts) => {
            for t in ts {
                collect_ty_model_deps(t, out);
            }
        }
        _ => {}
    }
}

fn direct_model_deps(m: &check::CheckedModel) -> Vec<String> {
    let mut deps = Vec::new();
    match &m.carrier {
        check::ModelCarrier::Abbrev(t) => collect_ty_model_deps(t, &mut deps),
        check::ModelCarrier::Struct(fs) => {
            for (_, fty) in fs {
                collect_ty_model_deps(fty, &mut deps);
            }
        }
        check::ModelCarrier::PayloadEnum(vars) => {
            for (_, vtys) in vars {
                for vt in vtys {
                    collect_ty_model_deps(vt, &mut deps);
                }
            }
        }
        _ => {}
    }
    deps.retain(|d| d != &m.path);
    deps.sort();
    deps.dedup();
    deps
}

fn ordered_models<'a>(
    models: &'a BTreeMap<String, check::CheckedModel>,
    keep: Option<&BTreeSet<String>>,
) -> Result<Vec<&'a check::CheckedModel>, Vec<LowerError>> {
    let keys: Vec<String> = models.keys().cloned().collect();
    let idx_of: BTreeMap<&str, usize> =
        keys.iter().enumerate().map(|(i, k)| (k.as_str(), i)).collect();
    let mut state = vec![0u8; keys.len()];
    let mut order = Vec::new();
    fn visit<'a>(
        i: usize,
        keys: &[String],
        models: &'a BTreeMap<String, check::CheckedModel>,
        idx_of: &BTreeMap<&str, usize>,
        state: &mut [u8],
        order: &mut Vec<&'a check::CheckedModel>,
    ) -> Result<(), LowerError> {
        match state[i] {
            2 => return Ok(()),
            1 => {
                let m = &models[&keys[i]];
                return Err(LowerError {
                    file: m.file,
                    diag: Diagnostic::new(
                        "E_ANNEAL_UNSUPPORTED_TYPE",
                        m.span,
                        format!("cyclic `#[anneal::model]` carrier dependency on `{}`", m.path),
                    ),
                });
            }
            _ => {}
        }
        state[i] = 1;
        let m = &models[&keys[i]];
        for dep in direct_model_deps(m) {
            if let Some(&j) = idx_of.get(dep.as_str()) {
                visit(j, keys, models, idx_of, state, order)?;
            }
        }
        state[i] = 2;
        order.push(m);
        Ok(())
    }
    for i in 0..keys.len() {
        if keep.is_none_or(|s| s.contains(&keys[i])) {
            visit(i, &keys, models, &idx_of, &mut state, &mut order).map_err(|e| vec![e])?;
        }
    }
    Ok(order)
}

/// Parses, checks, and lowers the items of `sources` that `opts` selects.
pub fn lower_with(sources: &[Source], opts: &Options) -> Result<Lowered, Vec<LowerError>> {
    let (namespace, lean_module) = opts.validate_names().map_err(|msg| {
        vec![LowerError {
            file: 0,
            diag: Diagnostic::new("E_ANNEAL_INVALID_OPTIONS", Span::call_site(), msg),
        }]
    })?;
    let a = analyze(sources, &namespace, opts.crate_slug.as_deref())?;
    if a.fns.is_empty() && a.models.is_empty() && a.mode_a_entries.is_empty() {
        return Err(vec![LowerError {
            file: 0,
            diag: Diagnostic::new(
                "E_ANNEAL_EMPTY_UNIT",
                Span::call_site(),
                "no `anneal::spec` or `anneal::model` items were found",
            ),
        }]);
    }
    let module_path = match (&opts.format, &opts.crate_slug, &opts.claim) {
        (Format::V2Module, Some(slug), Some(claim)) => {
            Some(format!("{}/{slug}/{claim}.lean", check::SPECS_ROOT))
        }
        _ => None,
    };
    let captured_ids: BTreeSet<String> = opts
        .capture
        .as_ref()
        .map(|c| c.bodies.iter().map(|b| b.identity.clone()).collect())
        .unwrap_or_default();

    if !opts.selecting() {
        let models_ordered = ordered_models(&a.models, None)?;
        let helpers: Vec<_> =
            a.helper_bodies.iter().map(|(i, lh)| (&a.helpers[*i], lh.clone())).collect();
        let mut fns: Vec<(&ast::SpecFn, check::LoweredFn)> =
            a.fns.iter().zip(a.lowered_fns.iter().cloned()).collect();
        for (sf, lf) in &a.mode_a_entries {
            if captured_ids.contains(&format!("rust-path-v1::{}", sf.path)) {
                fns.push((sf, lf.clone()));
            }
        }
        fns.sort_by(|x, y| x.0.path.cmp(&y.0.path));
        if fns.is_empty() && models_ordered.is_empty() {
            return Err(vec![LowerError {
                file: 0,
                diag: Diagnostic::new(
                    "E_ANNEAL_EMPTY_UNIT",
                    Span::call_site(),
                    "no `anneal::spec` items were found",
                ),
            }]);
        }
        let (eff_scope, safe_callees) = resolve_unannotated_callees(&fns, opts)?;
        return Ok(emit::emit(
            sources,
            &models_ordered,
            &a.models,
            &helpers,
            &fns,
            &safe_callees,
            opts.capture.as_ref(),
            eff_scope,
            &a.runtime,
            &namespace,
            &lean_module,
            module_path,
        ));
    }

    // Build combined candidate list (`SpecFn`s + Mode-A `#[anneal::pure]`
    // entries).
    let mut all_candidate_fns: Vec<&ast::SpecFn> = a.fns.iter().collect();
    for (sf, _) in &a.mode_a_entries {
        if opts.targets.contains(&sf.path)
            || opts.claim.as_deref() == Some(sf.claim_id().as_str())
            || captured_ids.contains(&format!("rust-path-v1::{}", sf.path))
        {
            all_candidate_fns.push(sf);
        }
    }
    all_candidate_fns.sort_by(|x, y| x.path.cmp(&y.path));
    let selected = select(&all_candidate_fns, opts)?;

    // Reachable helpers from selected items + models.
    let mut index: BTreeMap<&str, usize> = BTreeMap::new();
    for (i, h) in a.helpers.iter().enumerate() {
        index.insert(h.path.as_str(), i);
        index.entry(h.name.as_str()).or_insert(i);
    }
    let mut pending = Vec::new();
    for f in &selected {
        // If `f` is a synthesized Mode-A `#[anneal::pure]` entry, include its
        // own helper declaration directly.
        pending.push(f.path.clone());
        for c in &f.clauses {
            match &c.clause {
                ast::Clause::Requires(e)
                | ast::Clause::SafetyRequires(e)
                | ast::Clause::MaxSteps(e)
                | ast::Clause::Ensures { body: e, .. }
                | ast::Clause::AfterExpiry { body: e, .. } => check::calls_in(e, &mut pending),
                ast::Clause::Modifies(places) => {
                    for (pl, _) in places {
                        check::calls_in(pl, &mut pending);
                    }
                }
                ast::Clause::NoAutoInvariant
                | ast::Clause::Effect(_)
                | ast::Clause::Target(_)
                | ast::Clause::Claim(_)
                | ast::Clause::Instantiate(_) => {}
            }
        }
    }
    for rm in &a.raw_models {
        if let Some(dec) = &rm.model.decode {
            check::calls_in(&dec.body, &mut pending);
        }
        for (inv_e, _) in &rm.invariants {
            check::calls_in(inv_e, &mut pending);
        }
    }
    let mut reached = vec![false; a.helpers.len()];
    while let Some(name) = pending.pop() {
        if let Some(&i) = index.get(name.as_str()) {
            if !std::mem::replace(&mut reached[i], true) {
                check::calls_in(&a.helpers[i].body, &mut pending);
            }
        }
    }

    // Re-lower the selected items and their reached helpers/models with fresh
    // `Uses` so only referenced runtime definitions and models are emitted.
    let mut errors = Vec::new();
    let runtime = check::Uses::default();
    let mut helper_bodies = Vec::new();
    let mut sel_sigs: BTreeMap<String, check::HelperSig> = BTreeMap::new();
    for &i in a.order.iter().filter(|&&i| reached[i]) {
        let h = &a.helpers[i];
        match check::lower_helper(
            h,
            &namespace,
            opts.crate_slug.as_deref(),
            &a.models,
            &sel_sigs,
            &runtime,
        ) {
            Ok((lh, sig)) => {
                sel_sigs.insert(h.path.clone(), sig.clone());
                sel_sigs.entry(h.name.clone()).or_insert(sig);
                helper_bodies.push((h, lh));
            }
            Err(d) => errors.push(LowerError { file: h.file, diag: d }),
        }
    }
    // Re-check reached models against `runtime` once we know which models are
    // reached by `selected`!
    let mode_a_map: BTreeMap<&str, &check::LoweredFn> =
        a.mode_a_entries.iter().map(|(sf, lf)| (sf.path.as_str(), lf)).collect();
    let mut lowered_fns = Vec::new();
    for f in selected {
        if let Some(&lf) = mode_a_map.get(f.path.as_str()) {
            // Re-run `lower_fn` on `f` so `runtime` records its exact `Uses`.
            match check::lower_fn(
                f,
                &namespace,
                opts.crate_slug.as_deref(),
                &a.models,
                &sel_sigs,
                &runtime,
            ) {
                Ok(_) => lowered_fns.push((f, lf.clone())),
                Err(ds) => {
                    errors.extend(ds.into_iter().map(|d| LowerError { file: f.file, diag: d }))
                }
            }
        } else {
            match check::lower_fn(
                f,
                &namespace,
                opts.crate_slug.as_deref(),
                &a.models,
                &sel_sigs,
                &runtime,
            ) {
                Ok(l) => lowered_fns.push((f, l)),
                Err(ds) => {
                    errors.extend(ds.into_iter().map(|d| LowerError { file: f.file, diag: d }))
                }
            }
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }

    // Close `runtime.models` transitively over model carrier/decode/invariant
    // dependencies so nested model fields emit their `ModelLaw*` too.
    let mut keep_models: BTreeSet<String> = runtime.models.borrow().clone();
    let mut m_queue: Vec<String> = keep_models.iter().cloned().collect();
    while let Some(mp) = m_queue.pop() {
        if let Some(cm) = a.models.get(&mp) {
            for dep in direct_model_deps(cm) {
                if keep_models.insert(dep.clone()) {
                    m_queue.push(dep);
                }
            }
        }
    }
    if !keep_models.is_empty() {
        let kept_raw: Vec<ast::ModelItem> =
            a.raw_models.iter().filter(|rm| keep_models.contains(&rm.path)).cloned().collect();
        let _ = check::check_models(
            &kept_raw,
            opts.crate_slug.as_deref(),
            &namespace,
            &a.sigs,
            &runtime,
        );
    }
    let models_ordered = ordered_models(&a.models, Some(&keep_models))?;
    let (eff_scope, safe_callees) = resolve_unannotated_callees(&lowered_fns, opts)?;
    Ok(emit::emit(
        sources,
        &models_ordered,
        &a.models,
        &helper_bodies,
        &lowered_fns,
        &safe_callees,
        opts.capture.as_ref(),
        eff_scope,
        &runtime,
        &namespace,
        &lean_module,
        module_path,
    ))
}

/// The items `opts` selects from `fns`, in `fns`' order.
fn select<'a>(
    fns: &[&'a ast::SpecFn],
    opts: &Options,
) -> Result<Vec<&'a ast::SpecFn>, Vec<LowerError>> {
    let err = |code: &'static str, msg: String| LowerError {
        file: 0,
        diag: Diagnostic::new(code, Span::call_site(), msg),
    };
    let mut errors = Vec::new();
    for t in &opts.targets {
        match fns.iter().copied().find(|f| &f.path == t) {
            None => errors.push(err("E_ANNEAL_UNKNOWN_TARGET", format!("no item specifies `{t}`"))),
            Some(f) => {
                if let Some(c) = opts.claim.as_ref().filter(|c| **c != f.claim_id()) {
                    errors.push(err(
                        "E_ANNEAL_UNKNOWN_TARGET",
                        format!("`{t}` belongs to claim `{}`, not `{c}`", f.claim_id()),
                    ));
                }
            }
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    let selected: Vec<_> = fns
        .iter()
        .copied()
        .filter(|f| opts.targets.is_empty() || opts.targets.contains(&f.path))
        .filter(|f| opts.claim.as_ref().is_none_or(|c| *c == f.claim_id()))
        .collect();
    if selected.is_empty() {
        let c = opts.claim.as_deref().unwrap_or_default();
        return Err(vec![err("E_ANNEAL_EMPTY_CLAIM", format!("no item belongs to claim `{c}`"))]);
    }
    Ok(selected)
}

/// Every model, item, and helper of a set of sources, checked and lowered.
struct Analysis {
    raw_models: Vec<ast::ModelItem>,
    models: BTreeMap<String, check::CheckedModel>,
    /// Sorted by path.
    helpers: Vec<ast::PureFn>,
    /// Indices into `helpers`, each after the helpers it calls.
    order: Vec<usize>,
    sigs: BTreeMap<String, check::HelperSig>,
    /// `(index into helpers, LoweredHelper)` in `order`.
    helper_bodies: Vec<(usize, check::LoweredHelper)>,
    mode_a_entries: Vec<(ast::SpecFn, check::LoweredFn)>,
    /// Sorted by path.
    fns: Vec<ast::SpecFn>,
    /// Parallel to `fns`.
    lowered_fns: Vec<check::LoweredFn>,
    runtime: check::Uses,
}

/// Parses `sources` and collects their items (sorted by path), helpers, and
/// models, rejecting file-level misuse, duplicate targets, and colliding
/// claims.
#[allow(clippy::type_complexity)]
fn collect(
    sources: &[Source],
) -> Result<(Vec<ast::SpecFn>, Vec<ast::PureFn>, Vec<ast::ModelItem>), Vec<LowerError>> {
    let mut errors = Vec::new();
    let mut fns = Vec::new();
    let mut helpers = Vec::new();
    let mut models = Vec::new();
    for (i, src) in sources.iter().enumerate() {
        let file = match syn::parse_file(&src.text) {
            Ok(f) => f,
            Err(e) => {
                errors.push(LowerError { file: i, diag: e.into() });
                continue;
            }
        };
        let stream: proc_macro2::TokenStream = src.text.parse().expect("parsed by syn above");
        for span in parse::cfg_anneal_misuse(stream.clone()) {
            let diag = Diagnostic::new(
                "E_ANNEAL_BARE_OR_COMPOUND_CFG",
                span,
                "the `anneal` cfg may only enable `anneal::` specification attributes, and the \
                 identifier `anneal` is reserved for that use",
            )
            .help(
                "write `#[cfg_attr(anneal, anneal::spec(..))]`, `#[cfg_attr(anneal, \
                 anneal::pure)]`, `#[cfg_attr(anneal, anneal::model(..))]`, `#[cfg_attr(anneal, \
                 anneal::invariant(..))]`, or `#[cfg_attr(anneal, anneal::vacuous_ok(..))]`; \
                 code that is compiled only under `anneal` would make the specified crate differ \
                 from the built one",
            );
            errors.push(LowerError { file: i, diag });
        }
        let mut c = parse::Collected::default();
        if let Err(d) = parse::collect_items(&file.items, &src.module, &mut c) {
            errors.push(LowerError { file: i, diag: d });
            continue;
        }
        for (span, code) in parse::ignored_anneal_paths(stream, &c.handled) {
            let diag = if code == "E_ANNEAL_UNSUPPORTED_IMPORT" {
                Diagnostic::new(code, span, "importing or renaming `anneal` is not supported")
                    .help("write attributes with their full `anneal::` path")
            } else {
                Diagnostic::new(
                    code,
                    span,
                    "this `anneal::` item is not in a position `anneal-spec-lower` reads",
                )
                .help(
                    "write `#[anneal::...]` or `#[cfg_attr(anneal, anneal::...)]` on a struct, \
                     enum, free function, or impl method, and `anneal::external_spec!` at module \
                     level",
                )
            };
            errors.push(LowerError { file: i, diag });
        }
        fns.extend(c.fns.into_iter().map(|mut f| {
            f.file = i;
            f
        }));
        helpers.extend(c.helpers.into_iter().map(|mut h| {
            h.file = i;
            h
        }));
        models.extend(c.models.into_iter().map(|mut m| {
            m.file = i;
            m
        }));
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    fns.sort_by(|a, b| a.path.cmp(&b.path));
    for w in fns.windows(2) {
        if w[0].path == w[1].path {
            errors.push(LowerError {
                file: w[1].file,
                diag: Diagnostic::new(
                    "E_ANNEAL_DUPLICATE_TARGET",
                    w[1].sig_span,
                    format!("`{}` is specified more than once", w[1].path),
                ),
            });
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    let mut claims: BTreeMap<String, (Vec<&ast::SpecFn>, bool)> = BTreeMap::new();
    for f in &fns {
        let entry = claims.entry(f.claim_id()).or_default();
        if f.claim.is_some() {
            entry.1 = true;
        } else {
            entry.0.push(f);
        }
    }
    for (claim, (derived, explicit)) in &claims {
        if derived.len() + usize::from(*explicit) > 1 {
            for f in derived {
                errors.push(LowerError {
                    file: f.file,
                    diag: Diagnostic::new(
                        "E_ANNEAL_CLAIM_COLLISION",
                        f.sig_span,
                        format!(
                            "the claim `{claim}` derived from `{}` is also the claim of another \
                             item",
                            f.path
                        ),
                    )
                    .help("give the item an explicit `claim = \"...\"`"),
                });
            }
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    models.sort_by(|a, b| a.path.cmp(&b.path));
    Ok((fns, helpers, models))
}

fn analyze(
    sources: &[Source],
    namespace: &str,
    crate_slug: Option<&str>,
) -> Result<Analysis, Vec<LowerError>> {
    let (fns, mut helpers, raw_models) = collect(sources)?;
    let mut errors = Vec::new();

    // Detect duplicate helpers and compute call-graph order first.
    let mut seen_helpers = BTreeSet::new();
    for h in &helpers {
        if !seen_helpers.insert(h.path.clone()) {
            errors.push(LowerError {
                file: h.file,
                diag: Diagnostic::new(
                    "E_ANNEAL_DUPLICATE_HELPER",
                    h.span,
                    format!("`#[anneal::pure]` helper `{}` is defined twice", h.path),
                ),
            });
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    helpers.sort_by(|a, b| a.path.cmp(&b.path));
    let order = match helper_order(&helpers) {
        Ok(o) => o,
        Err(e) => {
            errors.push(e);
            return Err(errors);
        }
    };

    let runtime = check::Uses::default();
    // Bootstrap model carriers/types first (with empty helper map if needed),
    // then elaborate helpers, then re-elaborate model custom `decode` and
    // `invariant` clauses so helpers and models can reference one another!
    let mut prelim_sigs = BTreeMap::new();
    let known_model_paths: BTreeSet<String> = raw_models.iter().map(|m| m.path.clone()).collect();
    for h in &helpers {
        let mut rparams = Vec::new();
        let mut ok_sig = true;
        for p in &h.params {
            match check::resolve_ty(&p.ty, &h.module, crate_slug, &known_model_paths, p.span) {
                Ok(rt) => rparams.push(rt),
                Err(_) => ok_sig = false,
            }
        }
        if let Ok(rret) =
            check::resolve_ty(&h.ret, &h.module, crate_slug, &known_model_paths, h.span)
        {
            if ok_sig {
                let suffix = check::helper_decl_suffix(h);
                let sig = check::HelperSig {
                    decl_suffix: suffix.clone(),
                    lean_name: check::helper_lean_name(namespace, &suffix),
                    lean_pre_name: None,
                    params: rparams,
                    ret: rret,
                    inline_exec: h.inline_exec,
                };
                prelim_sigs.insert(h.path.clone(), sig.clone());
                prelim_sigs.entry(h.name.clone()).or_insert(sig);
            }
        }
    }

    let prelim_models =
        match check::check_models(&raw_models, crate_slug, namespace, &prelim_sigs, &runtime) {
            Ok(m) => m,
            Err(ds) => {
                return Err(ds.into_iter().map(|(file, diag)| LowerError { file, diag }).collect());
            }
        };

    let mut sigs: BTreeMap<String, check::HelperSig> = BTreeMap::new();
    let mut helper_bodies = Vec::new();
    let mut mode_a_entries = Vec::new();
    for &idx in &order {
        let h = &helpers[idx];
        match check::lower_helper(h, namespace, crate_slug, &prelim_models, &sigs, &runtime) {
            Ok((mut lh, sig)) => {
                sigs.insert(h.path.clone(), sig.clone());
                sigs.entry(h.name.clone()).or_insert(sig);
                if let Some(ve) = lh.verified_entry.take() {
                    mode_a_entries.push(ve);
                }
                helper_bodies.push((idx, lh));
            }
            Err(d) => errors.push(LowerError { file: h.file, diag: d }),
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }

    // Re-elaborate models with finalized `sigs` (including `pure_pre_<canon>`
    // guards from Mode-A/B helpers!).
    let models = match check::check_models(&raw_models, crate_slug, namespace, &sigs, &runtime) {
        Ok(m) => m,
        Err(ds) => {
            return Err(ds.into_iter().map(|(file, diag)| LowerError { file, diag }).collect());
        }
    };
    let _ = ordered_models(&models, None)?;

    let mut lowered_fns = Vec::new();
    for f in &fns {
        match check::lower_fn(f, namespace, crate_slug, &models, &sigs, &runtime) {
            Ok(l) => lowered_fns.push(l),
            Err(ds) => errors.extend(ds.into_iter().map(|d| LowerError { file: f.file, diag: d })),
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    Ok(Analysis {
        raw_models,
        models,
        helpers,
        order,
        sigs,
        helper_bodies,
        mode_a_entries,
        fns,
        lowered_fns,
        runtime,
    })
}

fn helper_order(helpers: &[ast::PureFn]) -> Result<Vec<usize>, LowerError> {
    let mut index: BTreeMap<&str, usize> = BTreeMap::new();
    for (i, h) in helpers.iter().enumerate() {
        index.insert(h.path.as_str(), i);
        index.entry(h.name.as_str()).or_insert(i);
    }
    // 0 = unvisited, 1 = on the current path, 2 = done.
    let mut state = vec![0u8; helpers.len()];
    let mut order = Vec::new();
    fn visit(
        i: usize,
        helpers: &[ast::PureFn],
        index: &BTreeMap<&str, usize>,
        state: &mut [u8],
        order: &mut Vec<usize>,
    ) -> Result<(), LowerError> {
        match state[i] {
            2 => return Ok(()),
            1 => {
                return Err(LowerError {
                    file: helpers[i].file,
                    diag: Diagnostic::new(
                        "E_ANNEAL_PURE_RECURSION",
                        helpers[i].span,
                        format!("`#[anneal::pure]` helper `{}` is recursive", helpers[i].path),
                    )
                    .help("helpers must not call themselves, directly or indirectly"),
                })
            }
            _ => {}
        }
        state[i] = 1;
        let mut calls = Vec::new();
        check::calls_in(&helpers[i].body, &mut calls);
        calls.sort();
        calls.dedup();
        for c in calls {
            if let Some(&j) = index.get(c.as_str()) {
                visit(j, helpers, index, state, order)?;
            }
        }
        state[i] = 2;
        order.push(i);
        Ok(())
    }
    for i in 0..helpers.len() {
        visit(i, helpers, &index, &mut state, &mut order)?;
    }
    Ok(order)
}
