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

#[cfg(test)]
mod tests {
    #[cfg(unix)]
    use std::os::unix::fs::symlink;

    use tempfile::tempdir;

    use super::*;
    use crate::fuzzer::{DeterministicRng, FuzzStep};

    fn jp(seed: u64, index: usize) -> String {
        let p = FuzzProgram::generate(seed, index, &mut DeterministicRng::new(seed));
        serde_json::to_string(&p).unwrap()
    }

    fn err_has<T: std::fmt::Debug>(res: Result<T, String>, pat: &str) {
        assert!(res.unwrap_err().contains(pat));
    }

    #[test]
    fn validate_dir_and_read_regular_reject_invalid_and_symlinks() {
        let tmp = tempdir().unwrap();
        let root = fs::canonicalize(tmp.path()).unwrap();
        err_has(validate_non_symlink_corpus_dir(Path::new("")), "non-empty");
        err_has(validate_non_symlink_corpus_dir(&root.join("missing")), "read corpus dir");
        let file = root.join("file.txt");
        fs::write(&file, "hi").unwrap();
        err_has(validate_non_symlink_corpus_dir(&file), "non-symlink directory");
        let sub = root.join("sub");
        fs::create_dir(&sub).unwrap();
        assert_eq!(validate_non_symlink_corpus_dir(&sub).unwrap(), sub);
        assert_eq!(read_regular_non_symlink_to_string(&file).unwrap(), "hi");
        err_has(read_regular_non_symlink_to_string(&sub), "regular non-symlink file");
        #[cfg(unix)]
        {
            let link_dir = root.join("link_dir");
            symlink(&sub, &link_dir).unwrap();
            err_has(validate_non_symlink_corpus_dir(&link_dir), "non-symlink directory");
            err_has(validate_non_symlink_corpus_dir(&link_dir.join("x")), "non-symlink directory");
            let link_file = root.join("link_file");
            symlink(&file, &link_file).unwrap();
            err_has(read_regular_non_symlink_to_string(&link_file), "regular non-symlink file");
        }
    }

    #[test]
    fn load_programs_and_seeds_sort_filenames_and_ignore_non_seeds() {
        let tmp = tempdir().unwrap();
        let d = fs::canonicalize(tmp.path()).unwrap();
        fs::create_dir(d.join("nested.json")).unwrap();
        fs::write(d.join("00_skip.txt"), "not json").unwrap();
        fs::write(d.join("01_one.json"), jp(1, 0)).unwrap();
        fs::write(d.join("02_arr.json"), format!("[{},{}]", jp(2, 1), jp(3, 2))).unwrap();
        fs::write(d.join("03_a.jsonl"), format!("\n  \n{}\n{}\n", jp(4, 3), jp(5, 4))).unwrap();
        fs::write(d.join("04_b.ndjson"), format!("{}\n\n", jp(6, 5))).unwrap();
        let ids: Vec<_> =
            load_fuzz_programs_from_dir(&d).unwrap().iter().map(|p| (p.seed, p.index)).collect();
        let want = [(1, 0), (2, 1), (3, 2), (4, 3), (5, 4), (6, 5)];
        assert_eq!(ids, want);
        let cases: Vec<_> =
            load_fuzz_seeds_from_dir(&d).unwrap().into_iter().map(|c| c.id).collect();
        assert_eq!(cases, want.map(|(s, i)| format!("fuzz_s{s}_i{i:03}")));
    }

    #[test]
    fn load_programs_rejects_bad_json_invalid_seed_duplicates_and_symlinks() {
        let tmp = tempdir().unwrap();
        let root = fs::canonicalize(tmp.path()).unwrap();
        let mk = |name: &str, f: &str, txt: &str| {
            let d = root.join(name);
            fs::create_dir(&d).unwrap();
            fs::write(d.join(f), txt).unwrap();
            d
        };
        err_has(load_fuzz_programs_from_dir(&mk("j", "a.json", "{bad")), "parse seed");
        err_has(load_fuzz_programs_from_dir(&mk("ja", "a.json", "[{bad]")), "parse seed array");
        err_has(load_fuzz_programs_from_dir(&mk("jl", "a.jsonl", "{bad\n")), "parse seed");
        let mut bad = FuzzProgram::generate(1, 0, &mut DeterministicRng::new(1));
        bad.steps = vec![FuzzStep::HelperCall { callee_idx: 99, bias: 1 }];
        let bad_txt = serde_json::to_string(&bad).unwrap();
        err_has(load_fuzz_programs_from_dir(&mk("inv", "a.json", &bad_txt)), "invalid seed");
        let dup = mk("dup", "a.json", &jp(7, 1));
        fs::write(dup.join("b.ndjson"), jp(7, 1)).unwrap();
        err_has(load_fuzz_programs_from_dir(&dup), "duplicate corpus FuzzProgram case_id");
        #[cfg(unix)]
        {
            let target = root.join("real.txt");
            fs::write(&target, jp(8, 0)).unwrap();
            let sym_d = root.join("sym");
            fs::create_dir(&sym_d).unwrap();
            symlink(&target, sym_d.join("a.json")).unwrap();
            err_has(load_fuzz_programs_from_dir(&sym_d), "must not be a symlink");
        }
    }
}
