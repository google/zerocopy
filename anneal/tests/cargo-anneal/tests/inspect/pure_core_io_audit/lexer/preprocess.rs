// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Comment, string, `#[cfg(test)]` stripping, and Rust source file
//! discovery helpers.

use super::super::*;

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

pub(in super::super) fn strip_cfg_test_blocks(source: &str) -> String {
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

pub(in super::super) fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn skip_comment_or_string_handles_comments_raw_strings_escapes_and_chars() {
        let line = b"// hi\nrest";
        assert_eq!(skip_comment_or_string(line, 0), Some(5));

        let nested = b"/* a /* b */ c */x";
        assert_eq!(skip_comment_or_string(nested, 0), Some(nested.len() - 1));

        let raw = br###"r##"a"#b"##x"###;
        assert_eq!(skip_comment_or_string(raw, 0), Some(raw.len() - 1));
        let braw = br##"br#"a"b"#z"##;
        assert_eq!(skip_comment_or_string(braw, 0), Some(braw.len() - 1));

        let esc = br#""a\"b\\"x"#;
        assert_eq!(skip_comment_or_string(esc, 0), Some(esc.len() - 1));

        assert_eq!(skip_comment_or_string(b"'\\n'x", 0), Some(4));
        assert_eq!(skip_comment_or_string(b"'\\x7f'x", 0), Some(6));
        assert_eq!(skip_comment_or_string(b"'a'x", 0), Some(3));
        assert_eq!(skip_comment_or_string(b"'life", 0), None);
        assert_eq!(skip_comment_or_string(b"r_ident", 0), None);
    }

    #[test]
    fn strip_cfg_test_blocks_strips_items_and_respects_strings_and_comments() {
        let src = concat!(
            "fn keep_top() {}\n",
            "const S: &str = \"#[cfg(test)]\";\n",
            "// #[cfg(test)]\n",
            "#[cfg(not(test))]\nfn keep_attr() {}\n",
            "#[cfg(test)] mod external;\n",
            "fn keep_mid() {}\n",
            "#[cfg(test)]\nmod tests {\n",
            "    fn helper() { let _ = \"}}\"; /* } */ }\n",
            "    fn inside_after() {}\n",
            "}\n",
            "fn keep_bottom() {}\n",
        );
        let stripped = strip_cfg_test_blocks(src);
        assert!(stripped.contains("fn keep_top() {}"));
        assert!(stripped.contains("const S: &str = \"#[cfg(test)]\";"));
        assert!(stripped.contains("// #[cfg(test)]"));
        assert!(stripped.contains("#[cfg(not(test))]\nfn keep_attr() {}"));
        assert!(stripped.contains("fn keep_mid() {}"));
        assert!(stripped.contains("fn keep_bottom() {}"));
        assert!(!stripped.contains("mod external"));
        assert!(!stripped.contains("mod tests"));
        assert!(!stripped.contains("fn helper"));
        assert!(!stripped.contains("fn inside_after"));
    }

    #[test]
    fn collect_rs_files_recurses_and_filters_non_rust_files() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        fs::create_dir_all(root.join("sub/deep")).unwrap();
        fs::write(root.join("lib.rs"), "fn a() {}\n").unwrap();
        fs::write(root.join("sub/deep/mod.rs"), "fn b() {}\n").unwrap();
        fs::write(root.join("notes.md"), "skip\n").unwrap();
        fs::write(root.join("sub/foo.rs.bak"), "skip\n").unwrap();

        let mut got = Vec::new();
        collect_rs_files(root, &mut got);
        got.sort();
        assert_eq!(got, vec![root.join("lib.rs"), root.join("sub/deep/mod.rs")]);
    }
}
