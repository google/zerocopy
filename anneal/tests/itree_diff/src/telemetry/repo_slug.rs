// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Strict Git repository slug validation and credential/host stripping.

fn is_valid_slug_segment(seg: &str) -> bool {
    !seg.is_empty()
        && seg != "."
        && seg != ".."
        && seg.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
}

/// Strictly validate and normalize a remote URL or explicit `<org>/<repo>`
/// slug, failing closed on empty strings, `file://` URLs, local paths,
/// multi-segment non-host paths, or invalid characters.
pub fn try_normalize_repo_slug(raw: &str) -> Result<String, String> {
    let trimmed = raw.trim();
    let without_query = trimmed.split(&['?', '#'][..]).next().unwrap_or("").trim_end_matches('/');
    if without_query.is_empty() {
        return Err("repository slug or URL must not be empty".to_string());
    }

    let path_part = if let Some((scheme, after_scheme)) = without_query.split_once("://") {
        if scheme.eq_ignore_ascii_case("file") {
            return Err(format!("local file:// repository URIs are rejected: {raw:?}"));
        }
        let without_creds =
            after_scheme.rsplit_once('@').map(|(_, rest)| rest).unwrap_or(after_scheme);
        let Some((_host_port, rest_path)) = without_creds.split_once('/') else {
            return Err(format!("repository URL is missing owner/repo path: {raw:?}"));
        };
        rest_path
    } else if without_query.get(..5).is_some_and(|p| p.eq_ignore_ascii_case("file:")) {
        return Err(format!("local file: repository URIs are rejected: {raw:?}"));
    } else if without_query.starts_with('/')
        || without_query.starts_with("./")
        || without_query.starts_with("../")
        || without_query.contains('\\')
        || is_windows_drive_path(without_query)
    {
        return Err(format!("local filesystem repository paths are rejected: {raw:?}"));
    } else {
        let without_creds =
            without_query.rsplit_once('@').map(|(_, rest)| rest).unwrap_or(without_query);
        let colon_pos = without_creds.find(':');
        let slash_pos = without_creds.find('/');
        if let Some(c_idx) = colon_pos
            && slash_pos.is_none_or(|s_idx| c_idx < s_idx)
        {
            let host = &without_creds[..c_idx];
            if host.eq_ignore_ascii_case("file")
                || !(host.contains('.') || host.eq_ignore_ascii_case("localhost"))
            {
                return Err(format!(
                    "repository URI requires a valid remote host before `:`, got {raw:?}"
                ));
            }
            &without_creds[c_idx + 1..]
        } else {
            let segs: Vec<&str> = without_creds.split('/').filter(|s| !s.is_empty()).collect();
            if segs.len() >= 3
                && (segs[0].contains('.') || segs[0].eq_ignore_ascii_case("localhost"))
            {
                let prefix_len = without_creds.find('/').map(|i| i + 1).unwrap_or(0);
                &without_creds[prefix_len..]
            } else if segs.len() == 2 && colon_pos.is_none() {
                without_creds
            } else {
                return Err(format!(
                    "expected `<org>/<repo>` slug or remote repository URL, got {raw:?}"
                ));
            }
        }
    };

    let mut clean_path = path_part.trim_matches('/');
    for suffix in [".git", ".bundle"] {
        if let Some(stem) = clean_path.strip_suffix(suffix) {
            clean_path = stem.trim_end_matches('/');
        }
    }
    let segs: Vec<&str> = clean_path.split('/').filter(|s| !s.is_empty()).collect();
    if segs.len() < 2 {
        return Err(format!("repository specifier must include `<org>/<repo>`: {raw:?}"));
    }
    let org = segs[segs.len() - 2];
    let repo = segs[segs.len() - 1];
    if !is_valid_slug_segment(org) || !is_valid_slug_segment(repo) {
        return Err(format!("invalid characters in normalized slug `{org}/{repo}` from {raw:?}"));
    }
    Ok(format!("{org}/{repo}"))
}

/// Normalize remote URLs or slugs into strictly `<org>/<repo>` with zero
/// credential, scheme, hostname, port, query, or local-path leakage, falling
/// back to `google/zerocopy` when automatic origin discovery sees an unusable
/// remote string.
pub fn normalize_repo_slug(raw: &str) -> String {
    try_normalize_repo_slug(raw).unwrap_or_else(|_| "google/zerocopy".to_string())
}

fn is_windows_drive_path(s: &str) -> bool {
    let b = s.as_bytes();
    b.len() >= 2 && b[0].is_ascii_alphabetic() && b[1] == b':'
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repo_slug_rejects_dots_file_drive_paths_and_normalizes_localhost() {
        for bad in [
            "https://example.com/./repo",
            "https://example.com/org/..",
            "org/.",
            "org/..",
            "../org/repo",
            "./org/repo",
            r"org\repo",
            "intranet:org/repo",
        ] {
            assert!(try_normalize_repo_slug(bad).is_err(), "{bad}");
        }

        for file_uri in ["FILE:org/repo", "file:user@example.com/org/repo"] {
            let err = try_normalize_repo_slug(file_uri).unwrap_err();
            assert!(err.contains("local file:"), "{file_uri}: {err}");
        }

        for drive in ["C:/org/repo", "z:/org/repo", "C:user@example.com/org/repo"] {
            let err = try_normalize_repo_slug(drive).unwrap_err();
            assert!(err.contains("local filesystem repository paths"), "{drive}: {err}");
        }

        assert_eq!(try_normalize_repo_slug("localhost:org/repo.bundle").as_deref(), Ok("org/repo"));
        assert_eq!(try_normalize_repo_slug("localhost/org/repo.git").as_deref(), Ok("org/repo"));
        assert_eq!(normalize_repo_slug("localhost:org/repo.bundle"), "org/repo");
        assert_eq!(normalize_repo_slug("intranet:org/repo"), "google/zerocopy");
    }
}
