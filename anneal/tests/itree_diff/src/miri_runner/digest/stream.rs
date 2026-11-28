// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Streaming SHA-256 of files and of sorted hashed-tree entries.

use super::*;

pub(in crate::miri_runner) fn sha256_file(path: &Path) -> Result<String, String> {
    let mut buf = vec![0u8; STREAM_HASH_BUF_BYTES];
    let (_, digest) = stream_sha256_file_with_buf(path, &mut buf)?;
    Ok(sha256_hex(&digest))
}

pub(in crate::miri_runner) fn sha256_file_pair(
    primary: &Path,
    secondary: &Path,
) -> Result<String, String> {
    let mut buf = vec![0u8; STREAM_HASH_BUF_BYTES];
    let (len_a, sha_a) = stream_sha256_file_with_buf(primary, &mut buf)?;
    let (len_b, sha_b) = stream_sha256_file_with_buf(secondary, &mut buf)?;
    let mut hasher = Sha256::new();
    hasher.update(b"anneal-itree-rustc-wrapper-pair-v1\0");
    hasher.update(len_a.to_le_bytes());
    hasher.update(sha_a);
    hasher.update(len_b.to_le_bytes());
    hasher.update(sha_b);
    Ok(sha256_hex(&hasher.finalize()))
}

fn stream_sha256_file_with_buf(path: &Path, buf: &mut [u8]) -> Result<(u64, [u8; 32]), String> {
    let mut file = File::open(path).map_err(|e| format!("open {}: {e}", path.display()))?;
    let mut hasher = Sha256::new();
    let mut total_bytes = 0u64;
    loop {
        match file.read(buf) {
            Ok(0) => break,
            Ok(n) => {
                hasher.update(&buf[..n]);
                total_bytes += n as u64;
            }
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(format!("read {}: {e}", path.display())),
        }
    }
    let digest = hasher.finalize();
    let mut out = [0u8; 32];
    out.copy_from_slice(&digest);
    Ok((total_bytes, out))
}

type HashedTreeEntry = (String, u64, [u8; 32]);

pub(super) fn stream_hash_sorted_entries(
    entries: &[(String, PathBuf)],
) -> Result<Vec<HashedTreeEntry>, String> {
    if entries.is_empty() {
        return Ok(Vec::new());
    }
    let workers = thread::available_parallelism()
        .map(|n| n.get().clamp(1, MAX_TREE_HASH_WORKERS))
        .unwrap_or(1)
        .min(entries.len());
    if workers <= 1 {
        let mut buf = vec![0u8; STREAM_HASH_BUF_BYTES];
        return entries
            .iter()
            .map(|(rel, path)| {
                let (len, sha) = stream_sha256_file_with_buf(path, &mut buf)?;
                Ok((rel.clone(), len, sha))
            })
            .collect();
    }

    let chunk_size = entries.len().div_ceil(workers);
    let chunk_results: Vec<Result<Vec<HashedTreeEntry>, String>> = thread::scope(|scope| {
        let mut handles = Vec::with_capacity(workers);
        for chunk in entries.chunks(chunk_size) {
            handles.push(scope.spawn(move || {
                let mut buf = vec![0u8; STREAM_HASH_BUF_BYTES];
                let mut local = Vec::with_capacity(chunk.len());
                for (rel, path) in chunk {
                    let (len, sha) = stream_sha256_file_with_buf(path, &mut buf)?;
                    local.push((rel.clone(), len, sha));
                }
                Ok(local)
            }));
        }
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or_else(|_| Err("Miri tree hash worker panicked".to_string())))
            .collect()
    });

    let mut out = Vec::with_capacity(entries.len());
    for res in chunk_results {
        out.extend(res?);
    }
    Ok(out)
}

pub(super) fn update_len_prefixed(hasher: &mut Sha256, field: &[u8]) {
    hasher.update((field.len() as u64).to_le_bytes());
    hasher.update(field);
}
