// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Lean rendering helpers and type/place AST node renderers.

use super::*;

mod ops_and_cfg;
pub(super) use self::ops_and_cfg::lean_ident_suffix;

// -------------------------------------------------------------------------
// Lean rendering
// -------------------------------------------------------------------------

pub(super) fn lean_str(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            ' '..='~' => out.push(c),
            c if (c as u32) < 0x80 => {
                let _ = write!(out, "\\x{:02x}", c as u32);
            }
            // Every other Basic Multilingual Plane character, including all
            // bidirectional and other format controls, is escaped so the
            // emitted source reads the same in every viewer. Lean has no
            // escape for supplementary-plane characters; none of them is a
            // bidirectional control, and inside a string literal they cannot
            // end the literal.
            c if (c as u32) <= 0xffff => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Text from the bundle made safe to place inside a Lean comment: anything
/// but printable ASCII becomes `?` (so no newline ends a line comment and no
/// format character hides text), and `-/` and `/-` are split so a block
/// comment can neither close nor nest.
pub(crate) fn comment_text(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        let c = if matches!(c, ' '..='~') { c } else { '?' };
        if matches!((out.chars().last(), c), (Some('-'), '/') | (Some('/'), '-')) {
            out.push(' ');
        }
        out.push(c);
    }
    out
}

pub(super) fn lean_bool(b: bool) -> &'static str {
    if b {
        "true"
    } else {
        "false"
    }
}

/// `Int` literals are spelled with constructors so the file needs no `Neg` /
/// `OfNat Int` instances beyond the prelude.
fn lean_int(v: i128) -> String {
    if v >= 0 {
        format!("(Int.ofNat {v})")
    } else {
        format!("(Int.negSucc {})", (-(v + 1)) as u128)
    }
}

pub(super) fn lean_list(items: Vec<String>) -> String {
    if items.is_empty() {
        "[]".to_owned()
    } else {
        format!("[{}]", items.join(", "))
    }
}

impl Width {
    fn lean(self) -> &'static str {
        match self {
            Width::W8 => "CppIntWidth.w8",
            Width::W16 => "CppIntWidth.w16",
            Width::W32 => "CppIntWidth.w32",
            Width::W64 => "CppIntWidth.w64",
            Width::W128 => "CppIntWidth.w128",
        }
    }
}

impl Sign {
    fn lean(self) -> &'static str {
        match self {
            Sign::Signed => "Signedness.signed",
            Sign::Unsigned => "Signedness.unsigned",
        }
    }
}

impl Ty {
    pub fn lean(&self) -> String {
        match self {
            Ty::Void => "CppTy.void".to_owned(),
            Ty::Bool => "CppTy.bool".to_owned(),
            Ty::Int(w, s, c) => format!("(CppTy.int {} {} {})", w.lean(), s.lean(), lean_bool(*c)),
            Ty::Ptr(p, c, r, a) => format!(
                "(CppTy.ptr {} {} {} {})",
                p.lean(),
                lean_bool(*c),
                lean_bool(*r),
                lean_bool(*a)
            ),
            Ty::Array(e, n) => format!("(CppTy.array {} {n})", e.lean()),
            Ty::Record(id) => format!("(CppTy.record {})", lean_str(id)),
        }
    }
}

impl Proj {
    fn lean(&self) -> String {
        match self {
            Proj::Deref => "CppProjElem.deref".to_owned(),
            Proj::Field(r, i, t) => format!("(CppProjElem.field {} {i} {})", lean_str(r), t.lean()),
            Proj::Index(t, l) => format!("(CppProjElem.index {} {l})", t.lean()),
            Proj::Bitfield(r, i, o, w, s) => {
                format!("(CppProjElem.bitfield {} {i} {o} {w} {})", lean_str(r), lean_bool(*s))
            }
        }
    }
}

impl Place {
    fn lean(&self) -> String {
        format!(
            "{{ base := {}, projs := {} }}",
            self.base,
            lean_list(self.projs.iter().map(Proj::lean).collect())
        )
    }
}
