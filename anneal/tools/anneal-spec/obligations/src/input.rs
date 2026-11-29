// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Ledger inputs and the listing of `anneal::spec` targets.

use super::*;

/// Lists the `anneal::spec` targets in `sources` as one [`Input::Spec`] per
/// file, labeled with the file's [`Source::label`]. The files are checked
/// together, with the same file-level, duplicate-target, and claim-collision
/// checks as `anneal-spec-lower --list-targets`.
pub fn spec_inputs(sources: &[Source]) -> Result<Vec<LabeledInput>, String> {
    let targets = list_targets(sources).map_err(|errors| {
        let display_sources: Vec<Source> = sources
            .iter()
            .map(|s| Source {
                label: escape_controls(&s.label),
                text: s.text.clone(),
                module: s.module.clone(),
            })
            .collect();
        let rendered: String = errors.iter().map(|e| e.render(&display_sources)).collect();
        escape_diagnostic_lines(&rendered)
    })?;
    let shared: Arc<[Source]> = sources
        .iter()
        .map(|s| Source { label: s.label.clone(), text: s.text.clone(), module: s.module.clone() })
        .collect::<Vec<_>>()
        .into();
    let whole_v1 = anneal_spec_lower::lower_with(&shared, &anneal_spec_lower::Options::default())
        .ok()
        .map(|l| binding::single_module_spec_manifest_sha256("Spec", &l.spec_lean));
    let mut by_file: BTreeMap<usize, Vec<(String, String)>> = BTreeMap::new();
    for target in targets {
        by_file.entry(target.file).or_default().push((target.target, target.claim));
    }
    Ok(sources
        .iter()
        .enumerate()
        .map(|(i, source)| LabeledInput {
            label: source.label.clone(),
            input: Input::Spec(SpecSource::from_lowered(
                i,
                &shared,
                by_file.remove(&i).unwrap_or_default(),
                whole_v1.as_deref(),
            )),
        })
        .collect())
}

/// One parsed input to [`build`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Input {
    Receipt(Receipt),
    Request(Request),
    /// The targets and lowered specification digests of one file's
    /// `anneal::spec` items (see [`spec_inputs`]).
    Spec(SpecSource),
}

impl Input {
    pub(crate) fn kind(&self) -> &'static str {
        match self {
            Input::Receipt(_) => "receipt",
            Input::Request(_) => "request",
            Input::Spec(_) => "spec",
        }
    }
}

/// An [`Input`] and the path it was read from, which the ledger reports.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LabeledInput {
    pub label: String,
    pub input: Input,
}
