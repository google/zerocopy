// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Parsing of callable census paths into segments, trait headers, and
//! character literals.

use super::*;

pub(super) fn parse_callable_segments(path: &str) -> Option<Vec<PathSegment>> {
    let raw_segs = split_raw_segments(path)?;
    let mut out = Vec::with_capacity(raw_segs.len());
    for raw in raw_segs {
        out.push(parse_segment(raw)?);
    }
    if !matches!(out.last(), Some(PathSegment::Ident { .. })) {
        return None;
    }
    Some(out)
}

fn parse_segment(raw: &str) -> Option<PathSegment> {
    if raw.starts_with('<') {
        if !raw.ends_with('>') || skip_angle_group(raw, 0) != Some(raw.len()) {
            return None;
        }
        let inner = raw[1..raw.len() - 1].trim();
        if let Some(after_impl) =
            inner.strip_prefix("impl").filter(|rest| rest.starts_with(' ') || rest.starts_with('<'))
        {
            let rest = if after_impl.starts_with('<') {
                let end = skip_angle_group(after_impl, 0)?;
                &after_impl[end..]
            } else {
                after_impl
            }
            .trim();
            if rest.is_empty() {
                return None;
            }
            if let Some(for_idx) = find_top_level_keyword(rest, " for ") {
                let trait_str = rest[..for_idx].trim();
                let self_str = rest[for_idx + 5..].trim();
                if trait_str.is_empty() || self_str.is_empty() {
                    return None;
                }
                let (trait_base, trait_args) = parse_trait_header(trait_str)?;
                let self_ty = parse_ty_str(self_str, ArgMode::Compiler)?;
                return Some(PathSegment::ImplTrait { trait_base, trait_args, self_ty });
            }
            let self_ty = parse_ty_str(rest, ArgMode::Compiler)?;
            return Some(PathSegment::ImplInherent { self_ty });
        }
        let as_idx = find_top_level_keyword(inner, " as ")?;
        let self_str = inner[..as_idx].trim();
        let trait_str = inner[as_idx + 4..].trim();
        if self_str.is_empty() || trait_str.is_empty() {
            return None;
        }
        let self_ty = parse_ty_str(self_str, ArgMode::Compiler)?;
        let (trait_base, trait_args) = parse_trait_header(trait_str)?;
        return Some(PathSegment::QualifiedAs { trait_base, trait_args, self_ty });
    }
    if let Some(lt_idx) = raw.find('<') {
        let prefix = &raw[..lt_idx];
        let base = prefix.strip_suffix("::").unwrap_or(prefix);
        if base.is_empty() || base.contains(':') || base.contains('>') {
            return None;
        }
        if skip_angle_group(raw, lt_idx) != Some(raw.len()) {
            return None;
        }
        let generic_args = parse_angle_args_str(&raw[lt_idx..], ArgMode::Compiler)?;
        Some(PathSegment::Ident {
            base: strip_raw_ident(base).to_owned(),
            generic_args: Some(generic_args),
        })
    } else {
        if raw.is_empty() || raw.contains(':') || raw.contains('>') {
            return None;
        }
        Some(PathSegment::Ident { base: strip_raw_ident(raw).to_owned(), generic_args: None })
    }
}

fn strip_raw_ident(s: &str) -> &str {
    s.strip_prefix("r#")
        .filter(|rest| rest.chars().next().is_some_and(|c| c.is_alphabetic() || c == '_'))
        .unwrap_or(s)
}

fn parse_trait_header(trait_str: &str) -> Option<(Vec<String>, Vec<CheckedArg>)> {
    let s = trait_str.strip_prefix("::").unwrap_or(trait_str);
    let raw_segs = split_raw_segments(s)?;
    let mut idents = Vec::with_capacity(raw_segs.len());
    let mut last_args = Vec::new();
    for (idx, raw) in raw_segs.iter().enumerate() {
        let is_last = idx + 1 == raw_segs.len();
        match parse_segment(raw)? {
            PathSegment::Ident { base, generic_args } => {
                idents.push(base);
                if let Some(args) = generic_args {
                    if !is_last {
                        return None;
                    }
                    last_args = args;
                }
            }
            _ => return None,
        }
    }
    if idents.is_empty() {
        None
    } else {
        Some((idents, last_args))
    }
}

pub(super) fn split_raw_segments(s: &str) -> Option<Vec<&str>> {
    if s.is_empty() {
        return None;
    }
    let bytes = s.as_bytes();
    let mut segs = Vec::new();
    let mut seg_start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'<' {
            i = skip_angle_group(s, i)?;
        } else if i + 2 <= bytes.len() && &bytes[i..i + 2] == b"::" {
            let after = &s[i + 2..];
            let turbofish_end = if after.starts_with('<') && i > seg_start && bytes[i - 1] != b'>' {
                let group_end = skip_angle_group(after, 0)?;
                let inner = after[1..group_end - 1].trim();
                let is_impl = inner
                    .strip_prefix("impl")
                    .is_some_and(|r| r.starts_with(' ') || r.starts_with('<'));
                let is_qualified_as = !is_impl && find_top_level_keyword(inner, " as ").is_some();
                (!is_impl && !is_qualified_as).then_some(i + 2 + group_end)
            } else {
                None
            };
            if let Some(next_i) = turbofish_end {
                i = next_i;
            } else {
                if i == seg_start {
                    return None;
                }
                segs.push(&s[seg_start..i]);
                i += 2;
                seg_start = i;
                if seg_start == bytes.len() {
                    return None;
                }
            }
        } else if bytes[i] == b'>' {
            return None;
        } else {
            let ch = s[i..].chars().next()?;
            i += ch.len_utf8();
        }
    }
    if seg_start == bytes.len() {
        return None;
    }
    segs.push(&s[seg_start..]);
    Some(segs)
}

fn find_top_level_keyword(s: &str, kw: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let kw_bytes = kw.as_bytes();
    let mut depth = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\'' {
            if let Some((_, next)) = parse_char_lit_at(s, i) {
                i = next;
                continue;
            }
        }
        if i + 2 <= bytes.len() && &bytes[i..i + 2] == b"->" {
            i += 2;
            continue;
        }
        match bytes[i] {
            b'<' => {
                depth += 1;
                i += 1;
            }
            b'>' => {
                depth = depth.checked_sub(1)?;
                i += 1;
            }
            _ => {
                if depth == 0
                    && i + kw_bytes.len() <= bytes.len()
                    && &bytes[i..i + kw_bytes.len()] == kw_bytes
                {
                    return Some(i);
                }
                let ch = s[i..].chars().next()?;
                i += ch.len_utf8();
            }
        }
    }
    None
}

pub(super) fn parse_char_lit_at(s: &str, pos: usize) -> Option<(char, usize)> {
    let rest = s.get(pos..)?;
    if !rest.starts_with('\'') {
        return None;
    }
    let mut chars = rest[1..].char_indices();
    let (_, ch0) = chars.next()?;
    if ch0 == '\'' {
        return None;
    }
    let (decoded, after_idx) = if ch0 == '\\' {
        let (_, esc) = chars.next()?;
        match esc {
            'n' => ('\n', 3),
            'r' => ('\r', 3),
            't' => ('\t', 3),
            '\\' => ('\\', 3),
            '\'' => ('\'', 3),
            '"' => ('"', 3),
            '0' => ('\0', 3),
            'x' => {
                let (_, h1) = chars.next()?;
                let (_, h2) = chars.next()?;
                let byte = u8::from_str_radix(&format!("{h1}{h2}"), 16).ok()?;
                if byte > 0x7f {
                    return None;
                }
                (char::from(byte), 5)
            }
            'u' => {
                let (_, open) = chars.next()?;
                if open != '{' {
                    return None;
                }
                let mut hex = String::new();
                let mut close_off = None;
                for (off, c) in chars {
                    if c == '}' {
                        close_off = Some(1 + off + 1);
                        break;
                    }
                    if hex.len() >= 6 || !c.is_ascii_hexdigit() {
                        return None;
                    }
                    hex.push(c);
                }
                let end_brace = close_off?;
                if hex.is_empty() {
                    return None;
                }
                let code = u32::from_str_radix(&hex, 16).ok()?;
                (char::from_u32(code)?, end_brace)
            }
            _ => return None,
        }
    } else {
        (ch0, 1 + ch0.len_utf8())
    };
    rest.get(after_idx..)?.starts_with('\'').then_some((decoded, pos + after_idx + 1))
}

pub(super) fn skip_angle_group(s: &str, start_lt: usize) -> Option<usize> {
    let bytes = s.as_bytes();
    if bytes.get(start_lt) != Some(&b'<') {
        return None;
    }
    let mut depth = 0usize;
    let mut i = start_lt;
    while i < bytes.len() {
        if bytes[i] == b'\'' {
            if let Some((_, next)) = parse_char_lit_at(s, i) {
                i = next;
                continue;
            }
        }
        if depth > 0 && i + 2 <= bytes.len() && &bytes[i..i + 2] == b"->" {
            i += 2;
            continue;
        }
        match bytes[i] {
            b'<' => {
                depth += 1;
                i += 1;
            }
            b'>' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(i + 1);
                }
                i += 1;
            }
            _ => {
                let ch = s[i..].chars().next()?;
                i += ch.len_utf8();
            }
        }
    }
    None
}
