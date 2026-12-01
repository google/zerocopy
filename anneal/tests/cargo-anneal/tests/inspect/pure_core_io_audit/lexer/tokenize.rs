// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Minimal Rust tokenizer for pure-core OS I/O path scanning.

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in super::super) enum RustTok<'a> {
    Ident(&'a str),
    ColonColon,
    LBrace,
    RBrace,
    Comma,
    Semi,
    Other,
}

pub(in super::super) fn tokenize_rust(src: &str) -> Vec<RustTok<'_>> {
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

#[test]
fn tokenize_skips_line_and_nested_block_comments() {
    let src = "pre // std::fs\n/* outer /* std::fs */ still comment */ _real_id1";
    assert_eq!(tokenize_rust(src), vec![RustTok::Ident("pre"), RustTok::Ident("_real_id1")]);
    assert_eq!(tokenize_rust("keep /* /* unclosed std::fs"), vec![RustTok::Ident("keep")]);
}

#[test]
fn tokenize_handles_raw_strings_and_r_br_identifiers() {
    let src =
        r###"r"std::fs" r##"inner "std::fs" "# still"## br#"std::fs"# let raw_val = br_val;"###;
    assert_eq!(
        tokenize_rust(src),
        vec![
            RustTok::Other,
            RustTok::Other,
            RustTok::Other,
            RustTok::Ident("let"),
            RustTok::Ident("raw_val"),
            RustTok::Other,
            RustTok::Ident("br_val"),
            RustTok::Semi,
        ]
    );
}

#[test]
fn tokenize_handles_escaped_strings_chars_and_lifetimes() {
    let src = r#""escaped \" std::fs \" end" '"' '\\' 'a' &'a x"#;
    assert_eq!(
        tokenize_rust(src),
        vec![
            RustTok::Other,
            RustTok::Other,
            RustTok::Other,
            RustTok::Other,
            RustTok::Other,
            RustTok::Other,
            RustTok::Ident("a"),
            RustTok::Ident("x"),
        ]
    );
}

#[test]
fn tokenize_distinguishes_punctuation_and_ident_chars() {
    let src = "std::fs : { _a1 , b_2 } ; 9x!";
    assert_eq!(
        tokenize_rust(src),
        vec![
            RustTok::Ident("std"),
            RustTok::ColonColon,
            RustTok::Ident("fs"),
            RustTok::Other,
            RustTok::LBrace,
            RustTok::Ident("_a1"),
            RustTok::Comma,
            RustTok::Ident("b_2"),
            RustTok::RBrace,
            RustTok::Semi,
            RustTok::Other,
            RustTok::Ident("x"),
            RustTok::Other,
        ]
    );
}
