// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Comment, string, and `#[cfg(test)]` stripping, source file discovery,
//! and the Rust tokenizer the scan uses.

use super::*;

fn skip_comment_or_string(bytes: &[u8], i: usize) -> Option<usize> {
    let b = bytes[i];
    if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
        let mut j = i + 2;
        while j < bytes.len() && bytes[j] != b'\n' {
            j += 1;
        }
        return Some(j);
    }
    if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
        let mut j = i + 2;
        let mut depth = 1usize;
        while j < bytes.len() && depth > 0 {
            if bytes[j] == b'/' && j + 1 < bytes.len() && bytes[j + 1] == b'*' {
                depth += 1;
                j += 2;
            } else if bytes[j] == b'*' && j + 1 < bytes.len() && bytes[j + 1] == b'/' {
                depth -= 1;
                j += 2;
            } else {
                j += 1;
            }
        }
        return Some(j);
    }
    if (b == b'r' || (b == b'b' && i + 1 < bytes.len() && bytes[i + 1] == b'r'))
        && i + 1 < bytes.len()
    {
        let mut j = if b == b'b' { i + 2 } else { i + 1 };
        let mut hashes = 0usize;
        while j < bytes.len() && bytes[j] == b'#' {
            hashes += 1;
            j += 1;
        }
        if j < bytes.len() && bytes[j] == b'"' {
            j += 1;
            while j < bytes.len() {
                if bytes[j] == b'"'
                    && j + 1 + hashes <= bytes.len()
                    && bytes[j + 1..j + 1 + hashes].iter().all(|&c| c == b'#')
                {
                    j += 1 + hashes;
                    break;
                }
                j += 1;
            }
            return Some(j);
        }
    }
    if b == b'"' {
        let mut j = i + 1;
        while j < bytes.len() {
            if bytes[j] == b'\\' {
                j += 2;
            } else if bytes[j] == b'"' {
                j += 1;
                break;
            } else {
                j += 1;
            }
        }
        return Some(j);
    }
    if b == b'\'' {
        if i + 2 < bytes.len() && bytes[i + 1] == b'\\' {
            if let Some(end) = bytes[i + 2..].iter().position(|&c| c == b'\'') {
                return Some(i + 2 + end + 1);
            }
        } else if i + 2 < bytes.len() && bytes[i + 2] == b'\'' {
            return Some(i + 3);
        }
    }
    None
}

pub(super) fn strip_cfg_test_blocks(source: &str) -> String {
    let bytes = source.as_bytes();
    let mut out = String::with_capacity(source.len());
    let mut i = 0usize;
    let mut chunk_start = 0usize;
    const NEEDLE: &[u8] = b"#[cfg(test)]";
    while i < bytes.len() {
        if let Some(next) = skip_comment_or_string(bytes, i) {
            i = next;
            continue;
        }
        if bytes[i..].starts_with(NEEDLE) {
            out.push_str(&source[chunk_start..i]);
            let mut j = i + NEEDLE.len();
            // Advance past the annotated item: stop at `;` if this is a
            // semicolon-terminated item (`#[cfg(test)] mod tests;`), or strip
            // the balanced `{ ... }` block outside comments and strings.
            let mut brace_depth = 0usize;
            while j < bytes.len() {
                if let Some(next) = skip_comment_or_string(bytes, j) {
                    j = next;
                    continue;
                }
                match bytes[j] {
                    b';' if brace_depth == 0 => {
                        j += 1;
                        break;
                    }
                    b'{' => {
                        brace_depth += 1;
                        j += 1;
                    }
                    b'}' if brace_depth > 0 => {
                        brace_depth -= 1;
                        j += 1;
                        if brace_depth == 0 {
                            break;
                        }
                    }
                    _ => j += 1,
                }
            }
            i = j;
            chunk_start = i;
            continue;
        }
        i += 1;
    }
    out.push_str(&source[chunk_start..]);
    out
}

pub(super) fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        if path.is_dir() {
            collect_rs_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "rs") {
            out.push(path);
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum RustTok<'a> {
    Ident(&'a str),
    ColonColon,
    LBrace,
    RBrace,
    Comma,
    Semi,
    Other,
}

pub(super) fn tokenize_rust(src: &str) -> Vec<RustTok<'_>> {
    let bytes = src.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // Line comment.
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Block comment (supports nesting).
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            i += 2;
            let mut depth = 1usize;
            while i < bytes.len() && depth > 0 {
                if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if bytes[i] == b'*' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        // Raw string literal: r#"..."# or br#"..."#.
        if (b == b'r' || (b == b'b' && i + 1 < bytes.len() && bytes[i + 1] == b'r'))
            && i + 1 < bytes.len()
        {
            let mut j = if b == b'b' { i + 2 } else { i + 1 };
            let mut hashes = 0usize;
            while j < bytes.len() && bytes[j] == b'#' {
                hashes += 1;
                j += 1;
            }
            if j < bytes.len() && bytes[j] == b'"' {
                j += 1;
                while j < bytes.len() {
                    if bytes[j] == b'"'
                        && j + 1 + hashes <= bytes.len()
                        && bytes[j + 1..j + 1 + hashes].iter().all(|&c| c == b'#')
                    {
                        j += 1 + hashes;
                        break;
                    }
                    j += 1;
                }
                i = j;
                out.push(RustTok::Other);
                continue;
            }
        }
        // Normal string literal.
        if b == b'"' {
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            out.push(RustTok::Other);
            continue;
        }
        // Char literal (avoid confusing `'"'` with a string start).
        if b == b'\'' {
            if i + 2 < bytes.len() && bytes[i + 1] == b'\\' {
                if let Some(end) = bytes[i + 2..].iter().position(|&c| c == b'\'') {
                    i = i + 2 + end + 1;
                    out.push(RustTok::Other);
                    continue;
                }
            } else if i + 2 < bytes.len() && bytes[i + 2] == b'\'' {
                i += 3;
                out.push(RustTok::Other);
                continue;
            }
            i += 1;
            out.push(RustTok::Other);
            continue;
        }
        if b == b':' && i + 1 < bytes.len() && bytes[i + 1] == b':' {
            out.push(RustTok::ColonColon);
            i += 2;
            continue;
        }
        if b == b'{' {
            out.push(RustTok::LBrace);
            i += 1;
            continue;
        }
        if b == b'}' {
            out.push(RustTok::RBrace);
            i += 1;
            continue;
        }
        if b == b',' {
            out.push(RustTok::Comma);
            i += 1;
            continue;
        }
        if b == b';' {
            out.push(RustTok::Semi);
            i += 1;
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            out.push(RustTok::Ident(&src[start..i]));
            continue;
        }
        out.push(RustTok::Other);
        i += 1;
    }
    out
}
