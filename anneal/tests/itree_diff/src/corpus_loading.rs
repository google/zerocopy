// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Non-symlink seed corpus directory validation and loading helpers.

use std::{
    ffi::OsStr,
    fs,
    path::{Path, PathBuf},
};

use crate::{fuzzer::FuzzProgram, spec::TraceTestCase};

fn validate_non_symlink_corpus_dir(dir: &Path) -> Result<PathBuf, String> {
    if dir.as_os_str().is_empty() {
        return Err("corpus dir path must be non-empty".to_string());
    }
    let mut cur = PathBuf::new();
    let mut saw_non_prefix = false;
    for comp in dir.components() {
        match comp {
            std::path::Component::Prefix(p) => cur.push(p.as_os_str()),
            std::path::Component::RootDir => cur.push(comp.as_os_str()),
            std::path::Component::CurDir => {
                if cur.as_os_str().is_empty() {
                    cur.push(".");
                }
                saw_non_prefix = true;
            }
            std::path::Component::ParentDir => {
                cur.push("..");
                saw_non_prefix = true;
            }
            std::path::Component::Normal(seg) => {
                cur.push(seg);
                saw_non_prefix = true;
            }
        }
        if !saw_non_prefix {
            continue;
        }
        // On macOS, root `/var`, `/tmp`, and `/etc` are immutable system
        // symlinks into `/private/*` (including `std::env::temp_dir()`).
        if cfg!(target_os = "macos") && matches!(cur.to_str(), Some("/tmp" | "/var" | "/etc")) {
            continue;
        }
        let meta = fs::symlink_metadata(&cur).map_err(|e| {
            format!("read corpus dir component {} (for {}): {e}", cur.display(), dir.display())
        })?;
        if meta.file_type().is_symlink() || !meta.is_dir() {
            return Err(format!(
                "corpus dir component {} (for {}) must be a regular non-symlink directory",
                cur.display(),
                dir.display()
            ));
        }
    }
    if !saw_non_prefix {
        let meta = fs::symlink_metadata(&cur)
            .map_err(|e| format!("read corpus dir {}: {e}", dir.display()))?;
        if meta.file_type().is_symlink() || !meta.is_dir() {
            return Err(format!(
                "corpus dir {} must be a regular non-symlink directory",
                dir.display()
            ));
        }
    }
    Ok(cur)
}

/// Load serialized [`FuzzProgram`] seed records (`.json` or `.jsonl`/`.ndjson`)
/// deterministically from a local corpus directory (`--corpus-dir` or
/// `ANNEAL_CORPUS_DIR`). Fails closed on invalid directory paths, symlinked
/// path components or seed entries, or malformed JSON seed records.
pub fn load_fuzz_programs_from_dir(dir: &Path) -> Result<Vec<FuzzProgram>, String> {
    let norm_dir = validate_non_symlink_corpus_dir(dir)?;
    let mut entries = fs::read_dir(&norm_dir)
        .map_err(|e| format!("list corpus dir {}: {e}", dir.display()))?
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| format!("iterate corpus dir {}: {e}", dir.display()))?;
    entries.sort_by_key(|e| e.file_name());

    let mut out = Vec::new();
    for entry in entries {
        let path = entry.path();
        let entry_meta = fs::symlink_metadata(&path)
            .map_err(|e| format!("stat seed {}: {e}", path.display()))?;
        if entry_meta.file_type().is_symlink() {
            return Err(format!(
                "seed entry {} in corpus dir {} must not be a symlink",
                path.display(),
                dir.display()
            ));
        }
        if !entry_meta.is_file() {
            continue;
        }
        let ext = path.extension().and_then(OsStr::to_str).unwrap_or("");
        if ext == "jsonl" || ext == "ndjson" {
            let text = read_regular_non_symlink_to_string(&path)?;
            for (idx, line) in text.lines().enumerate() {
                let trimmed = line.trim();
                if trimmed.is_empty() {
                    continue;
                }
                let prog: FuzzProgram = serde_json::from_str(trimmed).map_err(|e| {
                    format!("parse seed {}:{} as FuzzProgram: {e}", path.display(), idx + 1)
                })?;
                prog.validate()
                    .map_err(|e| format!("invalid seed {}:{}: {e}", path.display(), idx + 1))?;
                out.push(prog);
            }
        } else if ext == "json" {
            let text = read_regular_non_symlink_to_string(&path)?;
            if text.trim_start().starts_with('[') {
                let progs: Vec<FuzzProgram> = serde_json::from_str(&text)
                    .map_err(|e| format!("parse seed array {}: {e}", path.display()))?;
                for (idx, prog) in progs.iter().enumerate() {
                    prog.validate().map_err(|e| {
                        format!("invalid seed array {}[{idx}]: {e}", path.display())
                    })?;
                }
                out.extend(progs);
            } else {
                let prog: FuzzProgram = serde_json::from_str(&text)
                    .map_err(|e| format!("parse seed {}: {e}", path.display()))?;
                prog.validate().map_err(|e| format!("invalid seed {}: {e}", path.display()))?;
                out.push(prog);
            }
        }
    }
    let mut seen_case_ids = std::collections::BTreeSet::new();
    for prog in &out {
        let case_id = format!("fuzz_s{}_i{:03}", prog.seed, prog.index);
        if !seen_case_ids.insert(case_id.clone()) {
            return Err(format!(
                "duplicate corpus FuzzProgram case_id `{case_id}` in {}",
                dir.display()
            ));
        }
    }
    Ok(out)
}

/// Load serialized [`FuzzProgram`] seed files (`.json` or `.jsonl`/`.ndjson`)
/// deterministically from a local corpus directory (`--corpus-dir` or
/// `ANNEAL_CORPUS_DIR`), lowering each into a [`TraceTestCase`].
pub fn load_fuzz_seeds_from_dir(dir: &Path) -> Result<Vec<TraceTestCase>, String> {
    Ok(load_fuzz_programs_from_dir(dir)?.into_iter().map(|p| p.to_trace_test_case()).collect())
}

fn read_regular_non_symlink_to_string(path: &Path) -> Result<String, String> {
    let lmeta =
        fs::symlink_metadata(path).map_err(|e| format!("stat seed {}: {e}", path.display()))?;
    if lmeta.file_type().is_symlink() || !lmeta.is_file() {
        return Err(format!("seed entry {} must be a regular non-symlink file", path.display()));
    }
    let mut file =
        fs::File::open(path).map_err(|e| format!("open seed {}: {e}", path.display()))?;
    let fmeta = file.metadata().map_err(|e| format!("fstat seed {}: {e}", path.display()))?;
    if !fmeta.is_file() {
        return Err(format!("seed entry {} must be a regular file", path.display()));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if (lmeta.dev(), lmeta.ino()) != (fmeta.dev(), fmeta.ino()) {
            return Err(format!(
                "seed entry {} changed identity between stat and open",
                path.display()
            ));
        }
    }
    let mut text = String::new();
    std::io::Read::read_to_string(&mut file, &mut text)
        .map_err(|e| format!("read seed file {}: {e}", path.display()))?;
    Ok(text)
}
