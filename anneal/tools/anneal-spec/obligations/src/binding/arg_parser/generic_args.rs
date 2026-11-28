// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Generic arguments: the angle-bracketed list, each argument, integer
//! literals, and compiler-only const expressions.

use super::*;

impl ArgParser<'_> {
    pub(super) fn parse_angle_args(&mut self, depth: usize) -> Option<Vec<CheckedArg>> {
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

    pub(super) fn parse_arg(&mut self, depth: usize) -> Option<CheckedArg> {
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

    pub(super) fn parse_uint_lit(&mut self) -> Option<u128> {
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

    pub(super) fn eat_compiler_only_expr(&mut self) -> Option<CheckedArg> {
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
