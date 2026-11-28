// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `ANNEAL_BLESS` patching under the stage and polarity locks.

use super::*;

/// Apply `patches` to fixture files on disk after enforcing defense-in-depth
/// polarity-lock validation on every modified directive line.
///
/// Validates all patches before writing any file: attempting to flip
/// `//@ pass` <-> `//@ fail(...)` returns an error without altering disk state.
pub fn apply_bless_patches(patches: &[BlessPatch]) -> TestResult {
    let mut by_file: BTreeMap<PathBuf, Vec<&BlessPatch>> = BTreeMap::new();
    for patch in patches {
        by_file
            .entry(patch.file_path.clone())
            .or_default()
            .push(patch);
    }

    let mut staged_writes: Vec<(PathBuf, String)> = Vec::with_capacity(by_file.len());
    for (path, file_patches) in by_file {
        let content = fs::read_to_string(&path)
            .map_err(|e| format!("failed to read {} for bless: {e}", path.display()))?;
        let mut lines: Vec<String> = content.lines().map(str::to_owned).collect();
        for patch in file_patches {
            if patch.line_idx >= lines.len() {
                return Err(format!(
                    "bless line index {} out of bounds for {}",
                    patch.line_idx,
                    path.display()
                ));
            }
            let old_trimmed = lines[patch.line_idx].trim();
            let new_trimmed = patch.replacement.trim();
            let old_dir = old_trimmed.strip_prefix("//@").map(str::trim).ok_or_else(|| {
                format!(
                    "bless target {} line {} is not a `//@` directive",
                    path.display(),
                    patch.line_idx + 1
                )
            })?;
            let new_dir = new_trimmed.strip_prefix("//@").map(str::trim).ok_or_else(|| {
                format!(
                    "bless replacement {:?} is not a `//@` directive",
                    patch.replacement
                )
            })?;
            let loc = format!("{}:{}", path.display(), patch.line_idx + 1);
            let old_exp = parse_primary_directive(old_dir, &loc)?;
            let new_exp = parse_primary_directive(new_dir, &loc)?;
            match (&old_exp, &new_exp) {
                (
                    PrimaryExpectation::Fail { stage: old_stage, .. },
                    PrimaryExpectation::Fail { stage: new_stage, .. },
                ) if old_stage == new_stage => {}
                (
                    PrimaryExpectation::Fail { stage: old_stage, .. },
                    PrimaryExpectation::Fail { stage: new_stage, .. },
                ) => {
                    return Err(format!(
                        "{loc}: stage-lock refusal: ANNEAL_BLESS cannot shift fail({old_stage:?}) -> fail({new_stage:?})"
                    ));
                }
                (old, new) => match (old.polarity_kind(), new.polarity_kind()) {
                    (PolarityKind::KnownBug, PolarityKind::KnownBug)
                    | (PolarityKind::KnownBug, PolarityKind::Pass) => {}
                    (old_pol, new_pol) => {
                        return Err(format!(
                            "{loc}: polarity-lock refusal: ANNEAL_BLESS cannot flip {old_pol:?} -> {new_pol:?}"
                        ));
                    }
                },
            }
            lines[patch.line_idx] = patch.replacement.clone();
        }
        let mut out = lines.join("\n");
        out.push('\n');
        staged_writes.push((path, out));
    }

    for (path, out) in staged_writes {
        fs::write(&path, out)
            .map_err(|e| format!("failed to write blessed {}: {e}", path.display()))?;
    }
    Ok(())
}
