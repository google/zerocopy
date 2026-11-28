// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Types, including the `NonZero*` integer aliases, which normalize to
//! `core::num::NonZero<_>`.

use super::*;

impl ArgParser<'_> {
    pub(super) fn parse_ty(&mut self, depth: usize) -> Option<CheckedArg> {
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
