// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The parser for generic argument and type strings.

mod fn_ptr;
mod generic_args;
mod ty;

use super::*;

#[cfg(test)]
pub(crate) fn normalize_uint_word(word: &str) -> String {
    let Some(first) = word.bytes().next() else {
        return word.to_owned();
    };
    if !first.is_ascii_digit() {
        return word.to_owned();
    }
    let mut p = ArgParser { src: word, pos: 0, mode: ArgMode::Request };
    match p.parse_uint_lit() {
        Some(n) if p.rest().is_empty() => n.to_string(),
        _ => word.to_owned(),
    }
}

pub(super) fn parse_arg_str(s: &str, mode: ArgMode) -> Option<CheckedArg> {
    let mut p = ArgParser { src: s, pos: 0, mode };
    let out = p.parse_arg(0)?;
    p.skip_ws();
    p.rest().is_empty().then_some(out)
}

pub(super) fn parse_ty_str(s: &str, mode: ArgMode) -> Option<CheckedArg> {
    let mut p = ArgParser { src: s, pos: 0, mode };
    let out = p.parse_ty(0)?;
    p.skip_ws();
    p.rest().is_empty().then_some(out)
}

pub(super) fn parse_angle_args_str(s: &str, mode: ArgMode) -> Option<Vec<CheckedArg>> {
    let mut p = ArgParser { src: s, pos: 0, mode };
    let out = p.parse_angle_args(0)?;
    p.skip_ws();
    p.rest().is_empty().then_some(out)
}

struct ArgParser<'a> {
    src: &'a str,
    pos: usize,
    mode: ArgMode,
}

impl<'a> ArgParser<'a> {
    fn rest(&self) -> &'a str {
        &self.src[self.pos..]
    }

    fn skip_ws(&mut self) {
        while let Some(ch) = self.rest().chars().next() {
            if ch.is_whitespace() {
                self.pos += ch.len_utf8();
            } else {
                break;
            }
        }
    }

    fn eat(&mut self, prefix: &str) -> bool {
        self.skip_ws();
        if self.rest().starts_with(prefix) {
            self.pos += prefix.len();
            true
        } else {
            false
        }
    }

    fn peek_kw(&mut self, kw: &str) -> bool {
        self.skip_ws();
        let Some(after) = self.rest().strip_prefix(kw) else {
            return false;
        };
        !after.chars().next().is_some_and(|c| c.is_alphanumeric() || c == '_')
    }

    fn eat_kw(&mut self, kw: &str) -> bool {
        if self.peek_kw(kw) {
            self.pos += kw.len();
            true
        } else {
            false
        }
    }

    fn eat_ident(&mut self) -> Option<String> {
        self.skip_ws();
        let rest = self.rest();
        if let Some(after_raw) = rest.strip_prefix("r#") {
            let mut chars = after_raw.char_indices();
            let (_, first) = chars.next()?;
            if !(first.is_alphabetic() || first == '_') {
                return None;
            }
            let mut end = first.len_utf8();
            for (idx, ch) in chars {
                if ch.is_alphanumeric() || ch == '_' {
                    end = idx + ch.len_utf8();
                } else {
                    break;
                }
            }
            self.pos += 2 + end;
            return Some(after_raw[..end].to_owned());
        }
        let mut chars = rest.char_indices();
        let (_, first) = chars.next()?;
        if !(first.is_alphabetic() || first == '_') {
            return None;
        }
        let mut end = first.len_utf8();
        for (idx, ch) in chars {
            if ch.is_alphanumeric() || ch == '_' {
                end = idx + ch.len_utf8();
            } else {
                break;
            }
        }
        self.pos += end;
        Some(rest[..end].to_owned())
    }

    fn eat_region(&mut self) -> Option<()> {
        self.skip_ws();
        let rest = self.rest();
        if !rest.starts_with('\'') || parse_char_lit_at(self.src, self.pos).is_some() {
            return None;
        }
        match self.mode {
            ArgMode::Request => {
                for kw in ["'static", "'_"] {
                    if let Some(after) = rest.strip_prefix(kw) {
                        if !after.chars().next().is_some_and(|c| c.is_alphanumeric() || c == '_') {
                            self.pos += kw.len();
                            return Some(());
                        }
                    }
                }
                None
            }
            ArgMode::Compiler => {
                let after_quote = &rest[1..];
                let mut chars = after_quote.char_indices();
                let (_, first) = chars.next()?;
                if !(first.is_alphabetic() || first == '_') {
                    return None;
                }
                let mut end = first.len_utf8();
                for (idx, ch) in chars {
                    if ch.is_alphanumeric() || ch == '_' {
                        end = idx + ch.len_utf8();
                    } else {
                        break;
                    }
                }
                self.pos += 1 + end;
                Some(())
            }
        }
    }
}
