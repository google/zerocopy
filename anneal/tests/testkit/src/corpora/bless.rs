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

#[cfg(test)]
mod tests {
    use super::*;

    fn patch(file_path: &Path, line_idx: usize, replacement: &str) -> BlessPatch {
        BlessPatch { file_path: file_path.to_path_buf(), line_idx, replacement: replacement.into() }
    }

    #[test]
    fn apply_bless_patches_validates_bounds_directives_and_known_bug_polarity() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let f = tmp.path().join("case.rs");
        fs::write(&f, "//@ known_bug(#123, capture): \"old\"\nfn f() {}\n").expect("write");

        let oob = apply_bless_patches(&[patch(&f, 2, "//@ pass")]).unwrap_err();
        assert!(oob.contains("bless line index 2 out of bounds"), "{oob}");

        let bad_target = apply_bless_patches(&[patch(&f, 1, "//@ pass")]).unwrap_err();
        assert!(bad_target.contains("is not a `//@` directive"), "{bad_target}");

        let bad_repl = apply_bless_patches(&[patch(&f, 0, "fn bad() {}")]).unwrap_err();
        assert!(bad_repl.contains("is not a `//@` directive"), "{bad_repl}");

        let kb_to_fail =
            apply_bless_patches(&[patch(&f, 0, "//@ fail(capture): \"old\"")]).unwrap_err();
        assert!(kb_to_fail.contains("polarity-lock refusal"), "{kb_to_fail}");

        fs::write(&f, "//@ fail(capture): \"old\"\n").expect("write");
        let fail_to_kb =
            apply_bless_patches(&[patch(&f, 0, "//@ known_bug(#123, capture): \"old\"")])
                .unwrap_err();
        assert!(fail_to_kb.contains("polarity-lock refusal"), "{fail_to_kb}");

        fs::write(&f, "//@ known_bug(#123, capture): \"old\"\n").expect("write");
        apply_bless_patches(&[patch(&f, 0, "//@ known_bug(#123, spec): \"new\"")]).expect("kb");
        assert_eq!(fs::read_to_string(&f).expect("read"), "//@ known_bug(#123, spec): \"new\"\n");
    }

    #[test]
    fn apply_bless_patches_stages_transact_across_multiple_files() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let fa = tmp.path().join("a.rs");
        let fb = tmp.path().join("b.rs");
        let orig_a = "//@ fail(capture): \"a_old\"\n";
        fs::write(&fa, orig_a).expect("write a");
        fs::write(&fb, "//@ fail(capture): \"b_old\"\n").expect("write b");

        let err = apply_bless_patches(&[
            patch(&fa, 0, "//@ fail(capture): \"a_new\""),
            patch(&fb, 1, "//@ fail(capture): \"b_new\""),
        ])
        .unwrap_err();
        assert!(err.contains("out of bounds"), "{err}");
        assert_eq!(fs::read_to_string(&fa).expect("read a"), orig_a);
    }
}
