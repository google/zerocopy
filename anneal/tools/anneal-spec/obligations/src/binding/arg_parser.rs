// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The parser for generic argument and type strings.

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

    fn parse_angle_args(&mut self, depth: usize) -> Option<Vec<CheckedArg>> {
        if depth > 32 || !self.eat("<") {
            return None;
        }
        let mut args = Vec::new();
        self.skip_ws();
        if self.eat(">") {
            return Some(args);
        }
        loop {
            args.push(self.parse_arg(depth + 1)?);
            self.skip_ws();
            if self.eat(",") {
                self.skip_ws();
                if self.eat(">") {
                    break;
                }
                continue;
            }
            if self.eat(">") {
                break;
            }
            return None;
        }
        Some(args)
    }

    fn parse_arg(&mut self, depth: usize) -> Option<CheckedArg> {
        if depth > 32 {
            return None;
        }
        self.skip_ws();
        if self.eat_region().is_some() {
            return Some(CheckedArg::Region);
        }
        if let Some((ch, next)) = parse_char_lit_at(self.src, self.pos) {
            self.pos = next;
            return Some(CheckedArg::ConstChar(ch));
        }
        if self.rest().starts_with('-')
            || self.rest().chars().next().is_some_and(|c| c.is_ascii_digit())
        {
            let negative = self.eat("-");
            let mag = self.parse_uint_lit()?;
            return Some(CheckedArg::ConstInt { negative: negative && mag != 0, magnitude: mag });
        }
        if self.mode == ArgMode::Compiler && self.rest().starts_with('{') {
            return self.eat_compiler_only_expr();
        }
        let saved = self.pos;
        if let Some(id) = self.eat_ident() {
            self.skip_ws();
            if !self.rest().starts_with("::") && !self.rest().starts_with('<') {
                match id.as_str() {
                    "true" => return Some(CheckedArg::ConstBool(true)),
                    "false" => return Some(CheckedArg::ConstBool(false)),
                    _ => {}
                }
            }
            self.pos = saved;
        }
        self.parse_ty(depth + 1)
    }

    fn parse_uint_lit(&mut self) -> Option<u128> {
        self.skip_ws();
        let rest = self.rest();
        let (radix, digit_start) = if rest.starts_with("0x") || rest.starts_with("0X") {
            (16u32, 2)
        } else if rest.starts_with("0b") || rest.starts_with("0B") {
            (2u32, 2)
        } else if rest.starts_with("0o") || rest.starts_with("0O") {
            (8u32, 2)
        } else {
            (10u32, 0)
        };
        let mut idx = digit_start;
        let mut digits = String::new();
        for (off, ch) in rest[digit_start..].char_indices() {
            if ch == '_' {
                idx = digit_start + off + 1;
            } else if ch.is_digit(radix) {
                digits.push(ch);
                idx = digit_start + off + ch.len_utf8();
            } else {
                break;
            }
        }
        if digits.is_empty() {
            return None;
        }
        let magnitude = u128::from_str_radix(&digits, radix).ok()?;
        self.pos += idx;
        if self.rest().chars().next().is_some_and(|c| c.is_alphanumeric() || c == '_') {
            let suffix = self.eat_ident()?;
            if !matches!(
                suffix.as_str(),
                "u8" | "u16"
                    | "u32"
                    | "u64"
                    | "u128"
                    | "usize"
                    | "i8"
                    | "i16"
                    | "i32"
                    | "i64"
                    | "i128"
                    | "isize"
            ) {
                return None;
            }
        }
        Some(magnitude)
    }

    fn parse_ty(&mut self, depth: usize) -> Option<CheckedArg> {
        if depth > 32 {
            return None;
        }
        self.skip_ws();
        if self.eat("!") {
            return Some(CheckedArg::Never);
        }
        if self.eat("(") {
            self.skip_ws();
            if self.eat(")") {
                return Some(CheckedArg::Unit);
            }
            let first = self.parse_ty(depth + 1)?;
            self.skip_ws();
            if self.eat(")") {
                return Some(first);
            }
            if !self.eat(",") {
                return None;
            }
            let mut elems = vec![first];
            loop {
                self.skip_ws();
                if self.eat(")") {
                    break;
                }
                elems.push(self.parse_ty(depth + 1)?);
                self.skip_ws();
                if self.eat(")") {
                    break;
                }
                if !self.eat(",") {
                    return None;
                }
            }
            return Some(CheckedArg::Tuple(elems));
        }
        if self.eat("[") {
            let elem = self.parse_ty(depth + 1)?;
            self.skip_ws();
            if self.eat(";") {
                self.skip_ws();
                let len = if self.rest().chars().next().is_some_and(|c| c.is_ascii_digit()) {
                    let saved = self.pos;
                    let n = u64::try_from(self.parse_uint_lit()?).ok()?;
                    let lit_raw = &self.src[saved..self.pos];
                    if let Some(suf) = [
                        "u128", "i128", "isize", "u64", "i64", "u32", "i32", "u16", "i16", "u8",
                        "i8",
                    ]
                    .into_iter()
                    .find(|suf| lit_raw.ends_with(suf))
                    {
                        let _ = suf;
                        if self.mode == ArgMode::Request {
                            return None;
                        }
                    }
                    ArrayLen::Const(n)
                } else if self.mode == ArgMode::Compiler {
                    let saved = self.pos;
                    let param_opt = self.eat_ident().filter(|_| {
                        self.skip_ws();
                        self.rest().starts_with(']')
                    });
                    if let Some(param) = param_opt {
                        ArrayLen::Param(param)
                    } else {
                        self.pos = saved;
                        let _ = self.eat_compiler_only_expr()?;
                        if !self.eat("]") {
                            return None;
                        }
                        return Some(CheckedArg::CompilerOnly("[array; expr]".into()));
                    }
                } else {
                    return None;
                };
                if !self.eat("]") {
                    return None;
                }
                return Some(CheckedArg::Array(Box::new(elem), len));
            }
            if !self.eat("]") {
                return None;
            }
            return Some(CheckedArg::Slice(Box::new(elem)));
        }
        if self.eat("&") {
            let _ = self.eat_region();
            let mutable = self.eat_kw("mut");
            let elem = self.parse_ty(depth + 1)?;
            return Some(CheckedArg::Ref { mutable, elem: Box::new(elem) });
        }
        if self.eat("*") {
            let mutable = if self.eat_kw("const") {
                false
            } else if self.eat_kw("mut") {
                true
            } else {
                return None;
            };
            let elem = self.parse_ty(depth + 1)?;
            return Some(CheckedArg::RawPtr { mutable, elem: Box::new(elem) });
        }
        if let Some(fn_ptr) = self.try_parse_fn_ptr(depth + 1) {
            return Some(fn_ptr);
        }
        if self.mode == ArgMode::Compiler
            && (self.rest().starts_with('<')
                || self.peek_kw("dyn")
                || self.peek_kw("impl")
                || self.rest().starts_with('{'))
        {
            return self.eat_compiler_only_expr();
        }
        let leading_colons = self.eat("::");
        let first = self.eat_ident()?;
        self.skip_ws();
        if !leading_colons && !self.rest().starts_with("::") && !self.rest().starts_with('<') {
            let prim = match first.as_str() {
                "bool" => Some("bool"),
                "char" => Some("char"),
                "str" => Some("str"),
                "u8" => Some("u8"),
                "u16" => Some("u16"),
                "u32" => Some("u32"),
                "u64" => Some("u64"),
                "u128" => Some("u128"),
                "usize" => Some("usize"),
                "i8" => Some("i8"),
                "i16" => Some("i16"),
                "i32" => Some("i32"),
                "i64" => Some("i64"),
                "i128" => Some("i128"),
                "isize" => Some("isize"),
                "f16" => Some("f16"),
                "f32" => Some("f32"),
                "f64" => Some("f64"),
                "f128" => Some("f128"),
                _ => None,
            };
            if let Some(kw) = prim {
                return Some(CheckedArg::Prim(kw));
            }
        }
        let mut path = vec![first];
        while self.eat("::") {
            self.skip_ws();
            if self.mode == ArgMode::Compiler && self.rest().starts_with('<') {
                break;
            }
            path.push(self.eat_ident()?);
        }
        self.skip_ws();
        let args = if self.rest().starts_with('<') {
            self.parse_angle_args(depth + 1)?
        } else {
            Vec::new()
        };
        if args.is_empty() {
            if let Some(prim) = stdlib_nonzero_alias_prim(leading_colons, &path) {
                return Some(CheckedArg::Adt {
                    leading_colons: false,
                    path: vec!["core".into(), "num".into(), "NonZero".into()],
                    args: vec![CheckedArg::Prim(prim)],
                });
            }
        }
        Some(CheckedArg::Adt { leading_colons, path, args })
    }

    fn try_parse_fn_ptr(&mut self, depth: usize) -> Option<CheckedArg> {
        let saved = self.pos;
        let saved_mode = self.mode;
        let has_hrtbs = if self.eat_kw("for") {
            self.skip_ws();
            let Some(end) = skip_angle_group(self.src, self.pos) else {
                self.pos = saved;
                return None;
            };
            self.pos = end;
            true
        } else {
            false
        };
        let is_unsafe = self.eat_kw("unsafe");
        let abi = if self.eat_kw("extern") {
            self.skip_ws();
            if self.rest().starts_with('"') {
                let Some(parsed_abi) = self.eat_abi_str() else {
                    self.pos = saved;
                    return None;
                };
                parsed_abi
            } else {
                "C".to_owned()
            }
        } else {
            "Rust".to_owned()
        };
        if !self.eat_kw("fn") || !self.eat("(") {
            self.pos = saved;
            return None;
        }
        if has_hrtbs {
            self.mode = ArgMode::Compiler;
        }
        let parsed = (|| {
            let mut inputs = Vec::new();
            let mut c_variadic = false;
            self.skip_ws();
            if !self.eat(")") {
                loop {
                    if abi != "Rust" && self.eat("...") {
                        c_variadic = true;
                        if !self.eat(")") {
                            return None;
                        }
                        break;
                    }
                    inputs.push(self.parse_ty(depth + 1)?);
                    self.skip_ws();
                    if self.eat(",") {
                        self.skip_ws();
                        if self.eat(")") {
                            break;
                        }
                        continue;
                    }
                    if self.eat(")") {
                        break;
                    }
                    return None;
                }
            }
            let output = if self.eat("->") { self.parse_ty(depth + 1)? } else { CheckedArg::Unit };
            Some(CheckedArg::FnPtr { is_unsafe, abi, inputs, c_variadic, output: Box::new(output) })
        })();
        self.mode = saved_mode;
        if parsed.is_none() {
            self.pos = saved;
        }
        parsed
    }

    fn eat_abi_str(&mut self) -> Option<String> {
        let rest = self.rest();
        if !rest.starts_with('"') {
            return None;
        }
        let mut chars = rest[1..].char_indices();
        let mut out = String::new();
        let mut end_off = None;
        while let Some((off, ch)) = chars.next() {
            if ch == '"' {
                end_off = Some(1 + off + 1);
                break;
            }
            if ch == '\\' {
                let (_, esc) = chars.next()?;
                match esc {
                    '\\' => out.push('\\'),
                    '"' => out.push('"'),
                    'x' => {
                        let (_, h1) = chars.next()?;
                        let (_, h2) = chars.next()?;
                        let byte = u8::from_str_radix(&format!("{h1}{h2}"), 16).ok()?;
                        if byte > 0x7f {
                            return None;
                        }
                        out.push(char::from(byte));
                    }
                    'u' => {
                        let (_, open) = chars.next()?;
                        if open != '{' {
                            return None;
                        }
                        let mut hex = String::new();
                        let mut closed = false;
                        for (_, c) in chars.by_ref() {
                            if c == '}' {
                                closed = true;
                                break;
                            }
                            if hex.len() >= 6 || !c.is_ascii_hexdigit() {
                                return None;
                            }
                            hex.push(c);
                        }
                        if !closed || hex.is_empty() {
                            return None;
                        }
                        let code = u32::from_str_radix(&hex, 16).ok()?;
                        out.push(char::from_u32(code)?);
                    }
                    _ => return None,
                }
            } else {
                out.push(ch);
            }
        }
        let consumed = end_off?;
        if out.is_empty() || !out.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-') {
            return None;
        }
        self.pos += consumed;
        Some(out)
    }

    fn eat_compiler_only_expr(&mut self) -> Option<CheckedArg> {
        let start = self.pos;
        let mut angle = 0usize;
        let mut paren = 0usize;
        let mut bracket = 0usize;
        let mut brace = 0usize;
        while !self.rest().is_empty() {
            if let Some((_, next)) = parse_char_lit_at(self.src, self.pos) {
                self.pos = next;
                continue;
            }
            if self.rest().starts_with("->") {
                self.pos += 2;
                continue;
            }
            let ch = self.rest().chars().next()?;
            match ch {
                '<' => angle += 1,
                '>' => {
                    if angle == 0 && paren == 0 && bracket == 0 && brace == 0 {
                        break;
                    }
                    angle = angle.checked_sub(1)?;
                }
                '(' => paren += 1,
                ')' => {
                    if angle == 0 && paren == 0 && bracket == 0 && brace == 0 {
                        break;
                    }
                    paren = paren.checked_sub(1)?;
                }
                '[' => bracket += 1,
                ']' => {
                    if angle == 0 && paren == 0 && bracket == 0 && brace == 0 {
                        break;
                    }
                    bracket = bracket.checked_sub(1)?;
                }
                '{' => brace += 1,
                '}' => {
                    brace = brace.checked_sub(1)?;
                }
                ',' if angle == 0 && paren == 0 && bracket == 0 && brace == 0 => break,
                _ => {}
            }
            self.pos += ch.len_utf8();
        }
        if angle != 0 || paren != 0 || bracket != 0 || brace != 0 {
            return None;
        }
        let raw = self.src[start..self.pos].trim();
        (!raw.is_empty()).then(|| CheckedArg::CompilerOnly(raw.to_owned()))
    }
}

fn stdlib_nonzero_alias_prim(leading_colons: bool, path: &[String]) -> Option<&'static str> {
    let leaf = match path {
        [root, m, leaf] if matches!(root.as_str(), "core" | "std") && m == "num" => leaf.as_str(),
        [leaf] if !leading_colons => leaf.as_str(),
        _ => return None,
    };
    Some(match leaf {
        "NonZeroU8" => "u8",
        "NonZeroU16" => "u16",
        "NonZeroU32" => "u32",
        "NonZeroU64" => "u64",
        "NonZeroU128" => "u128",
        "NonZeroUsize" => "usize",
        "NonZeroI8" => "i8",
        "NonZeroI16" => "i16",
        "NonZeroI32" => "i32",
        "NonZeroI64" => "i64",
        "NonZeroI128" => "i128",
        "NonZeroIsize" => "isize",
        _ => return None,
    })
}
