// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Function pointer types and their `extern` ABI strings.

use super::*;

impl ArgParser<'_> {
    pub(super) fn try_parse_fn_ptr(&mut self, depth: usize) -> Option<CheckedArg> {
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
}
