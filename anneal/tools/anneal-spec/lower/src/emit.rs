// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Deterministic `Spec.lean`, `spec_span_map.json`, and
//! `spec-surface.golden.json` emission over
//! `Trusted.Framework.MirEnvelopeSpec`.
//!
//! `Spec.lean` carries no Rust line or column information, so reformatting
//! the Rust source leaves its bytes (and every proof cache keyed on them)
//! unchanged. Source positions live only in the sideband span map.

use std::collections::BTreeMap;

use proc_macro2::Span;
use serde_json::{json, Value};

use crate::{
    ast::{ModelCard, PureFn, SpecFn, Ty},
    check::{
        lean_ident, mir_ty_expr, model_lean_ty, CheckedModel, LoweredFn, LoweredHelper,
        ModelCarrier, Uses, VAL,
    },
    closure::{
        render_spec_closure_golden, CapturedBodySummary, CapturedProgramSummary, ClosureDecl,
        ClosureEntry, ClosureLawHead, Scope,
    },
    diag::SourceMap,
    resolve::lean_field_ident,
    Source,
};

const LICENSE_HEADER: &[&str] = &[
    "-- Copyright 2026 The Fuchsia Authors",
    "--",
    "-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0",
    "-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT",
    "-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.",
    "-- This file may not be copied, modified, or distributed except according to",
    "-- those terms.",
];

const DOWNSTREAM_GAP_TAGS: &[&str] = &[
    "unverifiedDownstream(rustc_mir_opt)",
    "unverifiedDownstream(llvm_codegen)",
    "unverifiedDownstream(linker)",
    "unverifiedDownstream(microarch_timing)",
];

/// The generated outputs of one specification unit.
pub struct Lowered {
    /// The Lean specification module.
    pub spec_lean: String,
    /// Pretty-printed `spec_span_map.json`, ending in a newline; empty for a
    /// span-free `Format::V2Module` lowering.
    pub span_map: String,
    /// Pretty-printed `spec-surface.golden.json`, ending in a newline.
    pub spec_closure: String,
    /// Where a `Format::V2Module` lowering's module goes, relative to the
    /// output directory (`Specs/<crate>/<claim>.lean`); `None` for
    /// `Format::V1`.
    pub module_path: Option<String>,
}

impl Lowered {
    /// The files to write, as paths relative to the output directory and
    /// their contents.
    pub fn outputs(&self) -> Vec<(&str, &str)> {
        match &self.module_path {
            None => vec![
                ("Spec.lean", &self.spec_lean),
                ("spec_span_map.json", &self.span_map),
                ("spec-surface.golden.json", &self.spec_closure),
            ],
            Some(path) => {
                vec![(path, &self.spec_lean), ("spec-surface.golden.json", &self.spec_closure)]
            }
        }
    }
}

struct Writer<'a> {
    text: String,
    line: usize,
    entries: Vec<Value>,
    decls: Vec<ClosureDecl>,
    sources: &'a [Source],
    namespace: &'a str,
    /// Whether to record Rust provenance in `entries`.
    spans: bool,
}

impl Writer<'_> {
    fn push(&mut self, s: &str) {
        self.text.push_str(s);
        self.text.push('\n');
        self.line += s.matches('\n').count() + 1;
    }

    /// Emits a generated runtime declaration without a Rust span.
    fn runtime_def(&mut self, name: &str, decl: &str) {
        self.push(decl);
        self.decls.push(ClosureDecl { name: name.to_string(), kind: "def" });
    }

    /// Emits `decl` (one or more lines), records it in `decls` with `kind`, and
    /// records its Rust provenance in `span_map` when enabled.
    fn decl_kind(&mut self, name: &str, kind: &'static str, decl: &str, file: usize, span: Span) {
        let start = self.line;
        self.push(decl);
        self.decls.push(ClosureDecl { name: name.to_string(), kind });
        if !self.spans {
            return;
        }
        let src = &self.sources[file];
        let s = SourceMap::new(&src.text).span(span);
        self.entries.push(json!({
            "lean_decl": format!("{}.{name}", self.namespace),
            "lean_line_start": start,
            "lean_line_end": self.line - 1,
            "rust": {
                "file": src.label,
                "start_byte": s.start_byte,
                "end_byte": s.end_byte,
                "lo_line": s.lo_line,
                "lo_col": s.lo_col,
                "hi_line": s.hi_line,
                "hi_col": s.hi_col,
            },
        }));
    }

    fn decl(&mut self, name: &str, decl: &str, file: usize, span: Span) {
        self.decl_kind(name, "def", decl, file, span);
    }
}

/// The Lean type of a helper parameter or result.
fn helper_lean_ty(t: &Ty, namespace: &str, models: &BTreeMap<String, CheckedModel>) -> String {
    match t {
        Ty::Bool => "Prop".into(),
        Ty::Unit | Ty::Never => VAL.into(),
        _ => model_lean_ty(t, namespace, models),
    }
}

fn lean_string(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Text for a doc comment. Lean block comments nest, so both `/-` and `-/`
/// are defused; otherwise user-derived text could close the comment and
/// inject commands.
fn doc_text(s: &str) -> String {
    s.replace("/-", "/ -").replace("-/", "- /")
}

/// Renders `text` (already defused by `doc_text`) as a `/-- ... -/` doc
/// comment that wraps at 80 columns. Words are split only at spaces outside
/// backtick code spans, so a code span is never broken across lines. A word
/// wider than 80 columns gets a line of its own. The closing `-/` is attached
/// to the last word, so it never sits alone on a line.
fn doc_comment(text: &str) -> String {
    const WIDTH: usize = 80;
    let mut words = vec![String::from("/--")];
    let mut word = String::new();
    let mut in_code = false;
    for c in text.chars() {
        if c == '`' {
            in_code = !in_code;
        }
        if c == ' ' && !in_code {
            if !word.is_empty() {
                words.push(std::mem::take(&mut word));
            }
        } else {
            word.push(c);
        }
    }
    if !word.is_empty() {
        words.push(word);
    }
    // Keep the closing `-/` on the same line as the last word.
    let last = words.last_mut().expect("starts with `/--`");
    last.push_str(" -/");
    let mut out = String::new();
    let mut col = 0;
    for w in words {
        let n = w.chars().count();
        if col > 0 && col + 1 + n > WIDTH {
            out.push('\n');
            col = 0;
        } else if col > 0 {
            out.push(' ');
            col += 1;
        }
        out.push_str(&w);
        col += n;
    }
    out
}

fn mir_signature_record(
    f: &SpecFn,
    namespace: &str,
    models: &BTreeMap<String, CheckedModel>,
) -> String {
    let params: Vec<String> =
        f.params.iter().map(|p| mir_ty_expr(&p.ty, namespace, models)).collect();
    format!(
        "{{ isUnsafe := {}, abi := .rust, params := [{}], ret := {} }}",
        f.is_unsafe,
        params.join(", "),
        mir_ty_expr(&f.ret, namespace, models)
    )
}

fn captured_mir_signature_record(b: &CapturedBodySummary) -> String {
    format!(
        "{{ isUnsafe := {}, abi := .rust, params := [{}], ret := {} }}",
        b.is_unsafe,
        b.params_lean.join(", "),
        b.ret_lean
    )
}

fn signature(f: &SpecFn) -> String {
    let params: Vec<String> =
        f.params.iter().map(|p| format!("{}: {}", p.name, p.ty.describe())).collect();
    let unsafety = if f.is_unsafe { "unsafe " } else { "" };
    format!("{unsafety}fn {}({}) -> {}", f.path, params.join(", "), f.ret.describe())
}

#[allow(clippy::too_many_arguments)]
pub fn emit(
    sources: &[Source],
    models: &[&CheckedModel],
    all_models: &BTreeMap<String, CheckedModel>,
    helpers: &[(&PureFn, LoweredHelper)],
    fns: &[(&SpecFn, LoweredFn)],
    unannotated_safe_callees: &[CapturedBodySummary],
    capture: Option<&CapturedProgramSummary>,
    scope: Scope,
    runtime: &Uses,
    namespace: &str,
    lean_module: &str,
    module_path: Option<String>,
) -> Lowered {
    let module = module_path.is_some();
    let mut w = Writer {
        text: String::new(),
        line: 1,
        entries: Vec::new(),
        decls: Vec::new(),
        sources,
        namespace,
        spans: !module,
    };
    for line in LICENSE_HEADER {
        w.push(line);
    }
    w.push("");
    w.push("-- Generated by `anneal-spec-lower` from Rust `anneal::spec` items. Do not edit;");
    w.push("-- change the Rust specification and regenerate instead.");
    if module {
        w.push("module");
        w.push("prelude");
        w.push("public import Trusted.MirSemantics");
        w.push("public import Trusted.Framework.Bridge");
        w.push("");
        w.push("@[expose] public section");
    } else {
        w.push("prelude");
        w.push("import Trusted.MirSemantics");
        w.push("import Trusted.Framework.Bridge");
    }
    w.push("");
    w.push(&format!("namespace {namespace}"));
    w.push("");
    w.push("open Trusted.MirAst Trusted.MirSemantics Trusted.Framework");

    let any_max_steps = fns.iter().any(|(_, l)| l.max_steps.is_some());
    if runtime.val_int.get() {
        w.push("");
        w.runtime_def(
            "specInt",
            "/-- Mathematical value of an integer `Val` (`0` for any other value, which a\n\
             well-typed argument or return value never is). -/\n\
             noncomputable def specInt : Val → Int\n  \
             | .scalar _s__anneal => scalarAsInt _s__anneal\n  \
             | _ => 0",
        );
    }
    if runtime.val_nat.get() {
        w.push("");
        w.runtime_def(
            "specNat",
            "/-- Mathematical value of an unsigned integer `Val` as `Nat` (`0` for any\n\
             other or negative value, which a well-typed unsigned argument never is). -/\n\
             noncomputable def specNat : Val → Nat\n  \
             | .scalar _s__anneal => (scalarAsInt _s__anneal).toNat\n  \
             | _ => 0",
        );
    }
    if runtime.val_bool.get() {
        w.push("");
        w.runtime_def(
            "specBool",
            "/-- Payload of a `bool` `Val` (`false` for any other value, which a\n\
             well-typed argument or return value never is). -/\n\
             noncomputable def specBool : Val → Bool\n  \
             | .bool _b__anneal => _b__anneal\n  \
             | _ => false",
        );
    }
    if runtime.arg.get() {
        w.push("");
        w.runtime_def(
            "specArg",
            "/-- The `i`-th entry argument (`()` when absent, which `ValidEntryArgs` rules\n\
             out). -/\n\
             noncomputable def specArg (_q__anneal : Query) (_i__anneal : Nat) : Val :=\n  \
             match Trusted.MirSemantics.getElem? _q__anneal.args _i__anneal with\n  \
             | some _v__anneal => _v__anneal\n  \
             | none => .unit",
        );
    }
    if runtime.deref_v2.get() {
        w.push("");
        w.runtime_def(
            "specDerefV2",
            "/-- Profile v2 typed thin-pointer or reference dereference in `cm` (supporting\n\
             both provenance-backed allocations and aligned non-null ZST pointers). -/\n\
             noncomputable def specDerefV2 (_cm__anneal : CallerMemory)\n    \
             (_ty__anneal : MirTy) (_v__anneal : Val) : Option Val :=\n  \
             match _v__anneal with\n  \
             | .ptr { allocId := some _id__anneal, offsetBytes := _off__anneal, .. } =>\n    \
             match loadIndirectV2 (entryMemoryWithCaller _cm__anneal) _ty__anneal\n        \
             { allocId := _id__anneal, offset := _off__anneal.toNat } with\n    \
             | .ok (some _out__anneal) => some _out__anneal\n    \
             | _ => none\n  \
             | .ptr { allocId := none, offsetBytes := _off__anneal, .. } =>\n    \
             match layoutOfTyV2 _ty__anneal with\n    \
             | some _ly__anneal =>\n      \
             if !Nat.beq _off__anneal.toNat 0 && Nat.beq _ly__anneal.size 0 &&\n          \
             Nat.beq\n            \
             (Nat.mod _off__anneal.toNat (Nat.pow 2 _ly__anneal.alignLog2)) 0\n      \
             then\n        \
             match decodeValV2 profileV2TargetEndian _ty__anneal [] with\n        \
             | .ok (some _out__anneal) => some _out__anneal\n        \
             | _ => none\n      \
             else\n        \
             none\n    \
             | none => none\n  \
             | _ => none",
        );
    }
    if runtime.decode_int.get() {
        w.push("");
        w.runtime_def(
            "specDecodeInt",
            "/-- Canonical primitive integer decoder (`0` `ModelView` law tax). -/\n\
             @[reducible] noncomputable def specDecodeInt\n    \
             (_w__anneal : IntWidth) (_signed__anneal : Bool)\n    \
             (_v__anneal : Val) (_cm__anneal : CallerMemory) : Option Int :=\n  \
             if checkValV2 _v__anneal (.int _w__anneal _signed__anneal) then\n    \
             match _v__anneal with\n    \
             | .scalar _s__anneal => some (decodeScalar _s__anneal)\n    \
             | _ => none\n  \
             else\n    \
             none",
        );
    }
    if runtime.decode_bool.get() {
        w.push("");
        w.runtime_def(
            "specDecodeBool",
            "/-- Canonical primitive `bool` decoder (`0` `ModelView` law tax). -/\n\
             @[reducible] def specDecodeBool\n    \
             (_v__anneal : Val) (_cm__anneal : CallerMemory) : Option Bool :=\n  \
             match _v__anneal with\n  \
             | .bool _b__anneal => some _b__anneal\n  \
             | _ => none",
        );
    }
    if runtime.decode_char.get() {
        w.push("");
        w.runtime_def(
            "specDecodeChar",
            "/-- Canonical primitive `char` decoder (`0` `ModelView` law tax). -/\n\
             @[reducible] def specDecodeChar\n    \
             (_v__anneal : Val) (_cm__anneal : CallerMemory) : Option Char :=\n  \
             match _v__anneal with\n  \
             | .char _c__anneal => some _c__anneal\n  \
             | _ => none",
        );
    }
    if runtime.decode_unit.get() {
        w.push("");
        w.runtime_def(
            "specDecodeUnit",
            "/-- Canonical primitive `()` / ZST unit decoder (`0` `ModelView` law tax). -/\n\
             @[reducible] def specDecodeUnit\n    \
             (_v__anneal : Val) (_cm__anneal : CallerMemory) : Option Unit :=\n  \
             match _v__anneal with\n  \
             | .unit | .tuple [] => some ()\n  \
             | _ => none",
        );
    }
    if runtime.decode_option.get() {
        w.push("");
        w.runtime_def(
            "specDecodeOption",
            "/-- Canonical `Option<T>` structural decoder combinator. -/\n\
             @[reducible] noncomputable def specDecodeOption {_α__anneal : Type}\n    \
             (_dec__anneal : Val → CallerMemory → Option _α__anneal)\n    \
             (_v__anneal : Val) (_cm__anneal : CallerMemory) :\n    \
             Option (Option _α__anneal) :=\n  \
             match _v__anneal with\n  \
             | .optionVal none => some none\n  \
             | .optionVal (some _inner__anneal) =>\n    \
             match _dec__anneal _inner__anneal _cm__anneal with\n    \
             | some _a__anneal => some (some _a__anneal)\n    \
             | none => none\n  \
             | _ => none",
        );
    }
    if runtime.decode_pair.get() {
        w.push("");
        w.runtime_def(
            "specDecodePair",
            "/-- Canonical binary tuple `(A, B)` structural decoder combinator. -/\n\
             @[reducible] noncomputable def specDecodePair {_α__anneal _β__anneal : Type}\n    \
             (_decA__anneal : Val → CallerMemory → Option _α__anneal)\n    \
             (_decB__anneal : Val → CallerMemory → Option _β__anneal)\n    \
             (_v__anneal : Val) (_cm__anneal : CallerMemory) :\n    \
             Option (_α__anneal × _β__anneal) :=\n  \
             match _v__anneal with\n  \
             | .tuple [_va__anneal, _vb__anneal] =>\n    \
             match _decA__anneal _va__anneal _cm__anneal,\n        \
             _decB__anneal _vb__anneal _cm__anneal with\n    \
             | some _a__anneal, some _b__anneal => some (_a__anneal, _b__anneal)\n    \
             | _, _ => none\n  \
             | _ => none",
        );
    }
    if runtime.ptr_of.get() {
        w.push("");
        w.runtime_def(
            "specPtrOf",
            "/-- Underlying `PtrVal` of a reference, slice reference, or raw pointer\n\
             `Val`. -/\n\
             noncomputable def specPtrOf : Val → PtrVal\n  \
             | .ptr _pv__anneal => _pv__anneal\n  \
             | .slicePtr _pv__anneal _ => _pv__anneal\n  \
             | _ => { allocId := none, offsetBytes := 0, width := .isize }",
        );
    }
    if runtime.alloc_id_of.get() {
        w.push("");
        w.runtime_def(
            "specAllocIdOf",
            "/-- Mathematical allocation identifier of `pv` (`none` when provenance-free). -/\n\
             def specAllocIdOf (_pv__anneal : PtrVal) : Option Int :=\n  \
             match _pv__anneal.allocId with\n  \
             | some _aid__anneal => some (Int.ofNat _aid__anneal)\n  \
             | none => none",
        );
    }
    if runtime.offset_of.get() {
        w.push("");
        w.runtime_def(
            "specOffsetOf",
            "/-- Byte offset within the allocation (or raw address) of `pv`. -/\n\
             def specOffsetOf (_pv__anneal : PtrVal) : Int :=\n  \
             Int.ofNat _pv__anneal.offsetBytes.toNat",
        );
    }
    if runtime.ptr_is_null.get() {
        w.push("");
        w.runtime_def(
            "specPtrIsNull",
            "/-- Returns `true` iff `pv` has no provenance and zero byte address. -/\n\
             def specPtrIsNull (_pv__anneal : PtrVal) : Bool :=\n  \
             _pv__anneal.allocId.isNone && Nat.beq _pv__anneal.offsetBytes.toNat 0",
        );
    }
    if runtime.ptr_is_aligned.get() {
        w.push("");
        w.runtime_def(
            "specPtrIsAligned",
            "/-- Provenance-aware alignment check for `2 ^ k` bytes in `cm`. -/\n\
             noncomputable def specPtrIsAligned (_cm__anneal : CallerMemory)\n    \
             (_pv__anneal : PtrVal) (_k__anneal : Nat) : Bool :=\n  \
             match _pv__anneal.allocId with\n  \
             | some _aid__anneal =>\n    \
             match findAllocation _aid__anneal _cm__anneal.allocations with\n    \
             | some _alloc__anneal =>\n      \
             isAligned _alloc__anneal _pv__anneal.offsetBytes.toNat _k__anneal\n    \
             | none => false\n  \
             | none =>\n    \
             Nat.beq (Nat.mod _pv__anneal.offsetBytes.toNat (Nat.pow 2 _k__anneal)) 0",
        );
    }
    if runtime.slice_len.get() {
        w.push("");
        w.runtime_def(
            "specSliceLen",
            "/-- Element count metadata of a slice reference or slice pointer `Val`. -/\n\
             def specSliceLen : Val → Nat\n  \
             | .slicePtr _ _len__anneal => _len__anneal.toNat\n  \
             | _ => 0",
        );
    }
    if runtime.tuple_elem.get() {
        w.push("");
        w.runtime_def(
            "specTupleElem",
            "/-- Extracts the `idx`-th component of a `.tuple` `Val` (`.unit` otherwise). -/\n\
             noncomputable def specTupleElem (_v__anneal : Val) (_idx__anneal : Nat) :\n    \
             Val :=\n  \
             match _v__anneal with\n  \
             | .tuple _vs__anneal =>\n    \
             match Trusted.MirSemantics.getElem? _vs__anneal _idx__anneal with\n    \
             | some _e__anneal => _e__anneal\n    \
             | none => .unit\n  \
             | _ => .unit",
        );
    }
    if runtime.decode_array.get() {
        w.push("");
        w.runtime_def(
            "specDecodeArray",
            "/-- Canonical `[T; n]` array decoder combinator. -/\n\
             noncomputable def specDecodeArray {_α__anneal : Type}\n    \
             (_dec__anneal : Val → CallerMemory → Option _α__anneal)\n    \
             (_n__anneal : Nat) (_v__anneal : Val) (_cm__anneal : CallerMemory) :\n    \
             Option (List _α__anneal) :=\n  \
             match _v__anneal with\n  \
             | .array _elems__anneal =>\n    \
             if Nat.beq _elems__anneal.length _n__anneal then\n      \
             @List.rec Val (fun _ => Option (List _α__anneal))\n        \
             (some [])\n        \
             (fun _hd__anneal _ _ih__anneal =>\n          \
             match _dec__anneal _hd__anneal _cm__anneal, _ih__anneal with\n          \
             | some _x__anneal, some _xs__anneal =>\n            \
             some (_x__anneal :: _xs__anneal)\n          \
             | _, _ => none)\n        \
             _elems__anneal\n    \
             else\n      \
             none\n  \
             | _ => none",
        );
    }
    if runtime.decode_slice.get() {
        w.push("");
        w.runtime_def(
            "specDecodeSlice",
            "/-- Canonical `&[T]` and `&mut [T]` slice decoder combinator\n\
             (supporting aligned non-null empty and ZST slices). -/\n\
             noncomputable def specDecodeSlice {_α__anneal : Type}\n    \
             (_elemTy__anneal : MirTy)\n    \
             (_dec__anneal : Val → CallerMemory → Option _α__anneal)\n    \
             (_v__anneal : Val) (_cm__anneal : CallerMemory) :\n    \
             Option (List _α__anneal) :=\n  \
             match _v__anneal, layoutOfTyV2 _elemTy__anneal with\n  \
             | .slicePtr { allocId := some _id__anneal, offsetBytes := _off__anneal, .. }\n      \
             _len__anneal, some _ly__anneal =>\n    \
             let _mem__anneal := entryMemoryWithCaller _cm__anneal\n    \
             if Nat.beq _len__anneal.toNat 0 then\n      \
             match readBytes _mem__anneal\n          \
             { allocId := _id__anneal, offset := _off__anneal.toNat }\n          \
             0 _ly__anneal.alignLog2 with\n      \
             | .ok _ => some []\n      \
             | .error _ => none\n    \
             else\n      \
             (@Nat.rec (fun _ => Nat → Option (List _α__anneal))\n        \
             (fun _ => some [])\n        \
             (fun _ _ih__anneal _curOff__anneal =>\n          \
             match loadIndirectV2 _mem__anneal _elemTy__anneal\n              \
             { allocId := _id__anneal, offset := _curOff__anneal } with\n          \
             | .ok (some _ev__anneal) =>\n            \
             match _dec__anneal _ev__anneal _cm__anneal,\n                \
             _ih__anneal (_curOff__anneal + _ly__anneal.size) with\n            \
             | some _x__anneal, some _xs__anneal =>\n              \
             some (_x__anneal :: _xs__anneal)\n            \
             | _, _ => none\n          \
             | _ => none)\n        \
             _len__anneal.toNat) _off__anneal.toNat\n  \
             | .slicePtr { allocId := none, offsetBytes := _off__anneal, .. }\n      \
             _len__anneal, some _ly__anneal =>\n    \
             if !Nat.beq _off__anneal.toNat 0 &&\n        \
             Nat.beq\n          \
             (Nat.mod _off__anneal.toNat (Nat.pow 2 _ly__anneal.alignLog2)) 0\n    \
             then\n      \
             if Nat.beq _len__anneal.toNat 0 then\n        \
             some []\n      \
             else if Nat.beq _ly__anneal.size 0 then\n        \
             match decodeValV2 profileV2TargetEndian _elemTy__anneal [] with\n        \
             | .ok (some _ev__anneal) =>\n          \
             match _dec__anneal _ev__anneal _cm__anneal with\n          \
             | some _x__anneal =>\n            \
             some (@Nat.rec (fun _ => List _α__anneal) []\n              \
             (fun _ _ih__anneal => _x__anneal :: _ih__anneal)\n              \
             _len__anneal.toNat)\n          \
             | none => none\n        \
             | _ => none\n      \
             else\n        \
             none\n    \
             else\n      \
             none\n  \
             | _, _ => none",
        );
    }
    if runtime.mut_spans.get() {
        w.push("");
        w.decl_kind(
            "SpecByteSpan",
            "abbrev",
            "/-- Mutable byte window `(allocId, offset, len)` in `CallerMemory`. -/\n\
             abbrev SpecByteSpan : Type := AllocId × Nat × Nat",
            0,
            Span::call_site(),
        );
        w.entries.pop();
        w.push("");
        w.runtime_def(
            "specMutSpans",
            "/-- Extracts mutable byte windows across references, tuples, arrays, and\n\
             options. -/\n\
             noncomputable def specMutSpans (_ty__anneal : MirTy) (_v__anneal : Val) :\n    \
             List SpecByteSpan :=\n  \
             @List.rec (Bool × AllocId × Nat × Nat) (fun _ => List SpecByteSpan)\n    \
             []\n    \
             (fun _hd__anneal _ _ih__anneal =>\n      \
             if _hd__anneal.1 then\n        \
             (_hd__anneal.2.1, _hd__anneal.2.2.1, _hd__anneal.2.2.2) :: _ih__anneal\n      \
             else\n        \
             _ih__anneal)\n    \
             (refAccessSpans _ty__anneal _v__anneal)",
        );
        w.push("");
        w.runtime_def(
            "specReadCallerByte",
            "/-- Reads byte `idx` of live allocation `aid` in `cm` (`none` otherwise). -/\n\
             noncomputable def specReadCallerByte (_cm__anneal : CallerMemory)\n    \
             (_aid__anneal : AllocId) (_idx__anneal : Nat) : Option AllocByte :=\n  \
             match findAllocation _aid__anneal _cm__anneal.allocations with\n  \
             | some _alloc__anneal =>\n    \
             if _alloc__anneal.live then\n      \
             Trusted.MirSemantics.getElem? _alloc__anneal.bytes _idx__anneal\n    \
             else\n      \
             none\n  \
             | none => none",
        );
        w.push("");
        w.runtime_def(
            "specByteInSpans",
            "/-- Returns `true` iff `(aid, idx)` lies inside a window of `spans`. -/\n\
             noncomputable def specByteInSpans (_spans__anneal : List SpecByteSpan)\n    \
             (_aid__anneal : AllocId) (_idx__anneal : Nat) : Bool :=\n  \
             @List.rec SpecByteSpan (fun _ => Bool)\n    \
             false\n    \
             (fun _s__anneal _ _ih__anneal =>\n      \
             (Nat.beq _s__anneal.1 _aid__anneal &&\n        \
             Nat.ble _s__anneal.2.1 _idx__anneal &&\n        \
             Nat.blt _idx__anneal (_s__anneal.2.1 + _s__anneal.2.2)) ||\n      \
             _ih__anneal)\n    \
             _spans__anneal",
        );
        w.push("");
        w.runtime_def(
            "specCallerFrameOutside",
            "/-- Frame condition asserting every caller byte outside `modSpans` is\n\
             unchanged between `cm1` and `cm2`. -/\n\
             noncomputable def specCallerFrameOutside\n    \
             (_modSpans__anneal : List SpecByteSpan)\n    \
             (_cm1__anneal _cm2__anneal : CallerMemory) : Prop :=\n  \
             ∀ (_aid__anneal : AllocId) (_idx__anneal : Nat),\n    \
             specByteInSpans _modSpans__anneal _aid__anneal _idx__anneal = false →\n      \
             specReadCallerByte _cm1__anneal _aid__anneal _idx__anneal =\n        \
             specReadCallerByte _cm2__anneal _aid__anneal _idx__anneal",
        );
        w.push("");
        w.runtime_def(
            "specAgreeOn",
            "/-- Asserts `cm1` and `cm2` agree on every byte inside `keptSpans` (excluding\n\
             allocations retired in `retiredAllocs`), leaving other allocations free. -/\n\
             noncomputable def specAgreeOn (_keptSpans__anneal : List SpecByteSpan)\n    \
             (_retiredAllocs__anneal : List AllocId)\n    \
             (_cm1__anneal _cm2__anneal : CallerMemory) : Prop :=\n  \
             ∀ (_aid__anneal : AllocId) (_off__anneal _len__anneal : Nat),\n    \
             (_aid__anneal, _off__anneal, _len__anneal) ∈ _keptSpans__anneal →\n      \
             _aid__anneal ∉ _retiredAllocs__anneal →\n        \
             ∀ (_k__anneal : Nat), _k__anneal < _len__anneal →\n          \
             specReadCallerByte _cm1__anneal _aid__anneal\n              \
             (_off__anneal + _k__anneal) =\n            \
             specReadCallerByte _cm2__anneal _aid__anneal\n              \
             (_off__anneal + _k__anneal)",
        );
    }
    if runtime.after_expiry_frame.get() {
        w.push("");
        w.runtime_def(
            "specSpansContained",
            "/-- Asserts every byte in `inner` lies inside `outer`. -/\n\
             def specSpansContained (_inner__anneal _outer__anneal : List SpecByteSpan) :\n    \
             Prop :=\n  \
             ∀ (_aid__anneal : AllocId) (_off__anneal _len__anneal : Nat),\n    \
             (_aid__anneal, _off__anneal, _len__anneal) ∈ _inner__anneal →\n      \
             ∀ (_k__anneal : Nat), _k__anneal < _len__anneal →\n        \
             specByteInSpans _outer__anneal _aid__anneal\n            \
             (_off__anneal + _k__anneal) = true",
        );
        w.push("");
        w.runtime_def(
            "specSpansDiff",
            "/-- Byte-exact set difference `lenders \\\\ retSpans`. -/\n\
             noncomputable def specSpansDiff (_lenders__anneal _retSpans__anneal : List SpecByteSpan) :\n    \
             List SpecByteSpan :=\n  \
             @List.rec SpecByteSpan (fun _ => List SpecByteSpan)\n    \
             []\n    \
             (fun _s__anneal _ _ihList__anneal =>\n      \
             (@Nat.rec (fun _ => Nat → List SpecByteSpan)\n        \
             (fun _ => _ihList__anneal)\n        \
             (fun _ _ihNat__anneal _curOff__anneal =>\n          \
             let _rest__anneal := _ihNat__anneal (_curOff__anneal + 1)\n          \
             if specByteInSpans _retSpans__anneal _s__anneal.1 _curOff__anneal\n          \
             then\n            \
             _rest__anneal\n          \
             else\n            \
             (_s__anneal.1, _curOff__anneal, 1) :: _rest__anneal)\n        \
             _s__anneal.2.2) _s__anneal.2.1)\n    \
             _lenders__anneal",
        );
    }
    if runtime.seq_index.get() {
        w.push("");
        w.runtime_def(
            "specSeqGet",
            "/-- Total sequence indexing with explicit fallback (`wd` guards `0 ≤ i < len`).\n\
             -/\n\
             def specSeqGet {_α__anneal : Type} (_xs__anneal : List _α__anneal)\n    \
             (_i__anneal : Nat) (_dflt__anneal : _α__anneal) : _α__anneal :=\n  \
             (_xs__anneal.drop _i__anneal).head?.getD _dflt__anneal",
        );
    }
    if runtime.seq_subslice.get() {
        w.push("");
        w.runtime_def(
            "specSeqSlice",
            "/-- Half-open subslice `xs[lo..hi]` (`wd` guards `0 ≤ lo ≤ hi ≤ len`). -/\n\
             def specSeqSlice {_α__anneal : Type} (_xs__anneal : List _α__anneal)\n    \
             (_lo__anneal _hi__anneal : Nat) : List _α__anneal :=\n  \
             (_xs__anneal.drop _lo__anneal).take (_hi__anneal - _lo__anneal)",
        );
    }
    if runtime.int_cmp_bool.get() {
        w.push("");
        w.runtime_def(
            "specIntEq",
            "/-- Computable `Int` equality (`0` `Classical.choice`). -/\n\
             def specIntEq (_a__anneal _b__anneal : Int) : Bool :=\n  \
             decide (_a__anneal = _b__anneal)",
        );
        w.push("");
        w.runtime_def(
            "specIntLt",
            "/-- Computable `Int` strict inequality (`0` `Classical.choice`). -/\n\
             def specIntLt (_a__anneal _b__anneal : Int) : Bool :=\n  \
             decide (_a__anneal < _b__anneal)",
        );
        w.push("");
        w.runtime_def(
            "specIntLe",
            "/-- Computable `Int` non-strict inequality (`0` `Classical.choice`). -/\n\
             def specIntLe (_a__anneal _b__anneal : Int) : Bool :=\n  \
             decide (_a__anneal ≤ _b__anneal)",
        );
    }

    fn ty_uses_v2(ty: &Ty, all_models: &BTreeMap<String, CheckedModel>) -> (bool, bool) {
        match ty {
            Ty::Ref { inner, .. } | Ty::Slice(inner) | Ty::Array(inner, _) | Ty::Option(inner) => {
                let (_, rp) = ty_uses_v2(inner, all_models);
                (true, rp)
            }
            Ty::RawPtr { .. } => (true, true),
            Ty::Tuple(ts) => {
                let mut rp = false;
                for t in ts {
                    rp |= ty_uses_v2(t, all_models).1;
                }
                (!ts.is_empty(), rp)
            }
            Ty::Adt { path, .. } => match all_models.get(path) {
                Some(m) => match &m.carrier {
                    ModelCarrier::Abbrev(inner) => ty_uses_v2(inner, all_models),
                    ModelCarrier::Struct(fs) => {
                        let mut v2 = fs.len() >= 2;
                        let mut rp = false;
                        for (_, ft) in fs {
                            let (fv, fr) = ty_uses_v2(ft, all_models);
                            v2 |= fv;
                            rp |= fr;
                        }
                        (v2, rp)
                    }
                    _ => (false, false),
                },
                None => (false, false),
            },
            _ => (false, false),
        }
    }
    let mut sig_v2 = false;
    let mut sig_raw_ptr = false;
    for (f, _) in fns {
        for p in &f.params {
            let (v2, rp) = ty_uses_v2(&p.ty, all_models);
            sig_v2 |= v2;
            sig_raw_ptr |= rp;
        }
        let (v2, rp) = ty_uses_v2(&f.ret, all_models);
        sig_v2 |= v2;
        sig_raw_ptr |= rp;
    }
    let is_profile_v2 = capture.map_or(sig_v2, |c| c.mir_profile_version == 2);
    let has_raw_ptr = capture
        .map_or(sig_raw_ptr, |c| sig_raw_ptr || c.bodies.iter().any(|b| b.has_raw_ptr_local));
    if any_max_steps {
        w.push("");
        if is_profile_v2 {
            w.runtime_def(
                "reachesDoneWithin",
                "/-- State `s` reaches `.done out` satisfying `post out` within at most `bound`\n\
                 Profile v2 MIR small steps (`StepV2`), without faulting. Bounds abstract MIR\n\
                 transitions, not physical wall-clock time or hardware cycles. -/\n\
                 noncomputable def reachesDoneWithin (_p__anneal : Program)\n    \
                 (_post__anneal : TerminalOut → Prop) : Nat → State → Prop :=\n  \
                 @Nat.rec (fun _ => State → Prop)\n    \
                 (fun _ => False)\n    \
                 (fun _ _ih__anneal _s__anneal =>\n      \
                 (∃ _out__anneal : TerminalOut,\n        \
                 StepV2 _p__anneal _s__anneal (.done _out__anneal) ∧\n        \
                 _post__anneal _out__anneal) ∨\n      \
                 (∃ _sNext__anneal : State,\n        \
                 StepV2 _p__anneal _s__anneal (.step _sNext__anneal) ∧\n        \
                 _ih__anneal _sNext__anneal))",
            );
        } else {
            w.runtime_def(
                "reachesDoneWithin",
                "/-- State `s` reaches `.done out` satisfying `post out` within at most `bound`\n\
                 deterministic MIR small steps (`Step`), without faulting. Bounds abstract MIR\n\
                 transitions, not physical wall-clock time or hardware cycles. -/\n\
                 noncomputable def reachesDoneWithin (_p__anneal : Program)\n    \
                 (_post__anneal : TerminalOut → Prop) : Nat → State → Prop :=\n  \
                 @Nat.rec (fun _ => State → Prop)\n    \
                 (fun _ => False)\n    \
                 (fun _ _ih__anneal _s__anneal =>\n      \
                 (∃ _out__anneal : TerminalOut,\n        \
                 Step _p__anneal _s__anneal (.done _out__anneal) ∧\n        \
                 _post__anneal _out__anneal) ∨\n      \
                 (∃ _sNext__anneal : State,\n        \
                 Step _p__anneal _s__anneal (.step _sNext__anneal) ∧\n        \
                 _ih__anneal _sNext__anneal))",
            );
        }
        w.push("");
        w.runtime_def(
            "contractTerminalPost",
            "/-- Terminal-outcome predicate of `c : Trusted.Framework.FnContract` on entry\n\
             `q` (gating `.aborted` by `c.effects.noAbort = false`, `.unwound` by\n\
             `c.effects.noUnwind = false`, and checking `c.postReturn` on normal return). -/\n\
             noncomputable def contractTerminalPost\n    \
             (_c__anneal : Trusted.Framework.FnContract Query Val CallerMemory)\n    \
             (_q__anneal : Query) (_out__anneal : TerminalOut) : Prop :=\n  \
             match _out__anneal with\n  \
             | .returned _retOut__anneal =>\n    \
             _c__anneal.postReturn _q__anneal _retOut__anneal.ret _retOut__anneal.callerMem\n  \
             | .unwound _uwMem__anneal =>\n    \
             _c__anneal.effects.noUnwind = false ∧\n      \
             _c__anneal.postUnwind _q__anneal _uwMem__anneal\n  \
             | .aborted _abMem__anneal =>\n    \
             _c__anneal.effects.noAbort = false ∧\n      \
             _c__anneal.postAbort _q__anneal _abMem__anneal",
        );
        w.push("");
        if is_profile_v2 {
            w.runtime_def(
                "entrySatisfiesStepBound",
                "/-- Bounded-step adequacy obligation for one `MirVerifiedEntry` under Profile\n\
                 v2: the body in `p` matching `identity` and `sig` initializes cleanly and\n\
                 reaches a contract-admissible terminal outcome within `bound q` Profile v2\n\
                 MIR small steps on every valid entry `q` in `c.effectiveBehaviorPre`. -/\n\
                 noncomputable def entrySatisfiesStepBound (_p__anneal : Program)\n    \
                 (_identity__anneal : String) (_sig__anneal : MirSignature)\n    \
                 (_c__anneal : Trusted.Framework.FnContract Query Val CallerMemory)\n    \
                 (_bound__anneal : Query → Nat) : Prop :=\n  \
                 ∃ (_defId__anneal : DefId) (_body__anneal : Body),\n    \
                 Trusted.MirSemantics.getElem? _p__anneal.bodies _defId__anneal =\n      \
                 some _body__anneal ∧\n    \
                 stringBeq _body__anneal.identity _identity__anneal = true ∧\n    \
                 bodyMatchesMirSignature _body__anneal _sig__anneal = true ∧\n    \
                 ∀ _q__anneal : Query,\n      \
                 ValidEntryArgsV2 _body__anneal _q__anneal →\n      \
                 _c__anneal.effectiveBehaviorPre _body__anneal.isUnsafe _q__anneal →\n      \
                 ∃ _s0__anneal : State,\n        \
                 initStateV2 (entryProgForBody _p__anneal _defId__anneal)\n          \
                 _q__anneal = .ok _s0__anneal ∧\n        \
                 reachesDoneWithin (entryProgForBody _p__anneal _defId__anneal)\n          \
                 (contractTerminalPost _c__anneal _q__anneal)\n          \
                 (_bound__anneal _q__anneal) _s0__anneal",
            );
        } else {
            w.runtime_def(
                "entrySatisfiesStepBound",
                "/-- Bounded-step adequacy obligation for one `MirVerifiedEntry` under Profile\n\
                 v1: the body in `p` matching `identity` and `sig` initializes cleanly and\n\
                 reaches a contract-admissible terminal outcome within `bound { args := args }`\n\
                 MIR small steps on every valid entry in `c.effectiveBehaviorPre`. -/\n\
                 noncomputable def entrySatisfiesStepBound (_p__anneal : Program)\n    \
                 (_identity__anneal : String) (_sig__anneal : MirSignature)\n    \
                 (_c__anneal : Trusted.Framework.FnContract Query Val CallerMemory)\n    \
                 (_bound__anneal : Query → Nat) : Prop :=\n  \
                 ∃ (_defId__anneal : DefId) (_body__anneal : Body),\n    \
                 Trusted.MirSemantics.getElem? _p__anneal.bodies _defId__anneal =\n      \
                 some _body__anneal ∧\n    \
                 stringBeq _body__anneal.identity _identity__anneal = true ∧\n    \
                 bodyMatchesMirSignature _body__anneal _sig__anneal = true ∧\n    \
                 ∀ _args__anneal : List Val,\n      \
                 ValidEntryArgs _body__anneal _args__anneal →\n      \
                 _c__anneal.effectiveBehaviorPre _body__anneal.isUnsafe\n        \
                 { args := _args__anneal } →\n      \
                 ∃ _s0__anneal : State,\n        \
                 initState (entryProgForBody _p__anneal _defId__anneal)\n          \
                 { args := _args__anneal } = .ok _s0__anneal ∧\n        \
                 reachesDoneWithin (entryProgForBody _p__anneal _defId__anneal)\n          \
                 (contractTerminalPost _c__anneal { args := _args__anneal })\n          \
                 (_bound__anneal { args := _args__anneal }) _s0__anneal",
            );
        }
    }

    let mut gap_lean_prefix = Vec::new();
    let mut gap_tags = Vec::new();
    let mut law_decls = Vec::new();
    let mut law_heads = Vec::new();

    if scope == Scope::Unit {
        gap_lean_prefix.push(".selectedUnitScope".to_string());
        gap_tags.push("selectedUnitScope".to_string());
    }
    if is_profile_v2 {
        gap_lean_prefix.push(".unbridgedSemantics \"mir_profile_v2\"".to_string());
        gap_tags.push("unbridgedSemantics(mir_profile_v2)".to_string());
        gap_lean_prefix.push(".callerMemoryThreadIsolation \"mir_profile_v2\"".to_string());
        gap_tags.push("callerMemoryThreadIsolation(mir_profile_v2)".to_string());
        if has_raw_ptr {
            gap_lean_prefix.push(".callerRawPtrAliasing \"mir_profile_v2\"".to_string());
            gap_tags.push("callerRawPtrAliasing(mir_profile_v2)".to_string());
        }
    }

    // Emit `#[anneal::model]` carriers, MIR types, decoders, invariants,
    // `ModelView`s, and `ModelLaw*` obligations in topological order.
    for m in models {
        let c = &m.canon;
        let model_name = format!("Model_{c}");
        w.push("");
        let (carrier_kind, carrier_decl) = match &m.carrier {
            ModelCarrier::Abbrev(inner) => (
                "abbrev",
                format!(
                    "{}\nabbrev {model_name} : Type :=\n  {}",
                    doc_comment(&format!(
                        "Specification model carrier of `{}`.",
                        doc_text(&m.path)
                    )),
                    model_lean_ty(inner, namespace, all_models)
                ),
            ),
            ModelCarrier::Unit => (
                "abbrev",
                format!(
                    "{}\nabbrev {model_name} : Type := Unit",
                    doc_comment(&format!(
                        "Singleton specification model carrier of `{}`.",
                        doc_text(&m.path)
                    ))
                ),
            ),
            ModelCarrier::Empty => (
                "abbrev",
                format!(
                    "{}\nabbrev {model_name} : Type := Empty",
                    doc_comment(&format!(
                        "Uninhabited specification model carrier of `{}`.",
                        doc_text(&m.path)
                    ))
                ),
            ),
            ModelCarrier::FieldlessEnum(vars) => {
                let ctors: Vec<String> =
                    vars.iter().map(|(vn, _)| format!("  | {}", lean_field_ident(vn))).collect();
                (
                    "inductive",
                    format!(
                        "{}\ninductive {model_name} : Type where\n{}",
                        doc_comment(&format!(
                            "Specification model carrier of `{}`.",
                            doc_text(&m.path)
                        )),
                        ctors.join("\n")
                    ),
                )
            }
            ModelCarrier::PayloadEnum(vars) => {
                let ctors: Vec<String> = vars
                    .iter()
                    .map(|(vn, vtys)| {
                        if vtys.is_empty() {
                            format!("  | {}", lean_field_ident(vn))
                        } else {
                            let args: Vec<String> = vtys
                                .iter()
                                .enumerate()
                                .map(|(idx, vt)| {
                                    format!(
                                        "(f{idx} : {})",
                                        model_lean_ty(vt, namespace, all_models)
                                    )
                                })
                                .collect();
                            format!("  | {} {}", lean_field_ident(vn), args.join(" "))
                        }
                    })
                    .collect();
                (
                    "inductive",
                    format!(
                        "{}\ninductive {model_name} : Type where\n{}",
                        doc_comment(&format!(
                            "Specification model carrier of `{}`.",
                            doc_text(&m.path)
                        )),
                        ctors.join("\n")
                    ),
                )
            }
            ModelCarrier::Struct(fields) => {
                let flds: Vec<String> = fields
                    .iter()
                    .map(|(fnm, fty)| {
                        format!(
                            "  {} : {}",
                            lean_field_ident(fnm),
                            model_lean_ty(fty, namespace, all_models)
                        )
                    })
                    .collect();
                (
                    "structure",
                    format!(
                        "{}\nstructure {model_name} : Type where\n{}",
                        doc_comment(&format!(
                            "Specification model carrier of `{}`.",
                            doc_text(&m.path)
                        )),
                        flds.join("\n")
                    ),
                )
            }
        };
        w.decl_kind(&model_name, carrier_kind, &carrier_decl, m.file, m.span);

        w.push("");
        let ty_name = format!("ty_{c}");
        let ty_decl = format!(
            "{}\nabbrev {ty_name} : MirTy :=\n  {}",
            doc_comment(&format!("Concrete MIR representation type of `{}`.", doc_text(&m.path))),
            m.mir_ty_lean
        );
        w.decl_kind(&ty_name, "abbrev", &ty_decl, m.file, m.span);

        w.push("");
        let dec_name = format!("decode_{c}");
        let dec_decl = format!(
            "{}\nnoncomputable def {dec_name} (_v__anneal : Val)\n    \
             (_cm__anneal : CallerMemory) : Option {model_name} :=\n  {}",
            doc_comment(&format!("Raw model decoder of `{}`.", doc_text(&m.path))),
            m.decode_body_lean
        );
        w.decl(&dec_name, &dec_decl, m.file, m.span);

        if let Some(inv_wd) = &m.inv_wd_lean {
            w.push("");
            let inv_wd_name = format!("inv_wd_{c}");
            let inv_wd_decl = format!(
                "{}\nnoncomputable def {inv_wd_name} (_self__anneal : {model_name}) : Prop :=\n  \
                 {inv_wd}",
                doc_comment(&format!(
                    "Well-definedness side-condition of `{}`'s invariant.",
                    doc_text(&m.path)
                )),
            );
            w.decl(&inv_wd_name, &inv_wd_decl, m.file, m.span);
        }

        w.push("");
        let inv_name = format!("inv_{c}");
        let inv_decl = format!(
            "{}\nnoncomputable def {inv_name} (_self__anneal : {model_name}) : Prop :=\n  {}",
            doc_comment(&format!("Type invariant of `{}`.", doc_text(&m.path))),
            m.inv_body_lean
        );
        w.decl(&inv_name, &inv_decl, m.file, m.span);

        w.push("");
        let view_name = format!("view_{c}");
        let view_decl = format!(
            "{}\nnoncomputable def {view_name} : ModelView {model_name} :=\n  \
             Trusted.Framework.ModelView.mk {ty_name} {dec_name} {inv_name} {}",
            doc_comment(&format!("Ring-0 `ModelView` bundle of `{}`.", doc_text(&m.path))),
            m.total_dec
        );
        w.decl(&view_name, &view_decl, m.file, m.span);

        if m.card == ModelCard::Singleton && !m.total_dec {
            let view_full = format!("{lean_module}.{view_name}");
            gap_lean_prefix.push(format!(".waivedInhabitation {}", lean_string(&view_full)));
            gap_tags.push(format!("waivedInhabitation({view_full})"));
        }

        let (law_fn, law_head) = match m.card {
            ModelCard::Multi => {
                ("Trusted.Framework.ModelLawMulti", "Trusted.Framework.ModelLawMulti")
            }
            ModelCard::Singleton => {
                ("Trusted.Framework.ModelLawSingleton", "Trusted.Framework.ModelLawSingleton")
            }
            ModelCard::Empty => {
                ("Trusted.Framework.ModelLawEmpty", "Trusted.Framework.ModelLawEmpty")
            }
        };
        w.push("");
        let law_name = format!("law_model_{c}");
        let law_decl = format!(
            "{}\nnoncomputable def {law_name} : Prop :=\n  {law_fn} {view_name}",
            doc_comment(&format!("Cardinality and decoder law of `{}`.", doc_text(&m.path))),
        );
        w.decl(&law_name, &law_decl, m.file, m.span);
        law_decls.push(law_name);
        law_heads.push(ClosureLawHead {
            head: law_head,
            target_const: format!("{lean_module}.{view_name}"),
        });
    }

    for (h, lh) in helpers {
        let params: Vec<String> = h
            .params
            .iter()
            .map(|p| {
                format!(
                    "({} : {})",
                    lean_ident(&p.name),
                    helper_lean_ty(&p.ty, namespace, all_models)
                )
            })
            .collect();
        let sep = if params.is_empty() { "" } else { " " };
        if let Some(pre_body) = &lh.pre_lean {
            w.push("");
            let pre_name = format!("pure_pre_{}", lh.decl_suffix);
            let pre_decl = format!(
                "{}\nnoncomputable def {pre_name}{sep}{} : Prop :=\n  {pre_body}",
                doc_comment(&format!(
                    "Precondition and well-definedness guard of `#[anneal::pure]` helper `{}`.",
                    doc_text(&h.path)
                )),
                params.join(" "),
            );
            w.decl(&pre_name, &pre_decl, h.file, h.span);
        }
        w.push("");
        let decl = format!(
            "{}\nnoncomputable def pure_{}{sep}{} : {} :=\n  {}",
            doc_comment(&format!("`#[anneal::pure]` helper `{}`.", doc_text(&h.path))),
            lh.decl_suffix,
            params.join(" "),
            helper_lean_ty(&h.ret, namespace, all_models),
            lh.body_lean,
        );
        w.decl(&format!("pure_{}", lh.decl_suffix), &decl, h.file, h.span);
    }

    let mut closure_entries = Vec::new();
    let mut lean_entries = Vec::new();

    for (k, (f, l)) in fns.iter().enumerate() {
        let full_id = format!("rust-path-v1::{}", f.path);
        let sig_doc = signature(f);
        w.push("");
        let id = format!(
            "{}\ndef fn{k}_id : String :=\n  {}",
            doc_comment(&format!("`{}`", doc_text(&sig_doc))),
            lean_string(&full_id)
        );
        w.decl(&format!("fn{k}_id"), &id, f.file, f.sig_span);

        w.push("");
        let sig_decl = format!(
            "{}\ndef fn{k}_sig : MirSignature :=\n  {}",
            doc_comment(&format!("MIR signature of `{}`.", doc_text(&f.path))),
            mir_signature_record(f, namespace, all_models)
        );
        w.decl(&format!("fn{k}_sig"), &sig_decl, f.file, f.sig_span);

        let clause_span = |pick: &dyn Fn(&crate::ast::Clause) -> bool| {
            f.clauses
                .iter()
                .filter(|c| pick(&c.clause))
                .map(|c| c.span)
                .reduce(|a, b| a.join(b).unwrap_or(a))
                .unwrap_or(f.attr_span)
        };
        use crate::ast::Clause as C;
        if let Some(p) = &l.safety_pre {
            w.push("");
            let decl = format!(
                "{}\nnoncomputable def fn{k}_safety (_q__anneal : Query) : Prop :=\n  {p}",
                doc_comment(&format!("Caller safety obligation of `{}`.", doc_text(&f.path))),
            );
            let span = clause_span(&|c| matches!(c, C::Requires(_) | C::SafetyRequires(_)));
            w.decl(&format!("fn{k}_safety"), &decl, f.file, span);
        }
        if let Some(p) = &l.behavior_pre {
            w.push("");
            let decl = format!(
                "{}\nnoncomputable def fn{k}_pre (_q__anneal : Query) : Prop :=\n  {p}",
                doc_comment(&format!("Behavioral precondition of `{}`.", doc_text(&f.path))),
            );
            w.decl(
                &format!("fn{k}_pre"),
                &decl,
                f.file,
                clause_span(&|c| matches!(c, C::Requires(_))),
            );
        }
        if let Some(p) = &l.post {
            w.push("");
            let decl = format!(
                "{}\nnoncomputable def fn{k}_post (_q__anneal : Query) (_ret__anneal : Val)\n    \
                 (_mem__anneal : CallerMemory) : Prop :=\n  {p}",
                doc_comment(&format!("Normal-return postcondition of `{}`.", doc_text(&f.path))),
            );
            w.decl(
                &format!("fn{k}_post"),
                &decl,
                f.file,
                clause_span(&|c| matches!(c, C::Ensures { .. } | C::AfterExpiry { .. })),
            );
        }
        if let Some(ms) = &l.max_steps {
            w.push("");
            let decl = format!(
                "{}\nnoncomputable def fn{k}_max_steps (_q__anneal : Query) : Nat :=\n  {ms}",
                doc_comment(&format!(
                    "Deterministic MIR small-step bound of `{}` (abstract `Step` transitions, \
                     not physical wall-clock time).",
                    doc_text(&f.path)
                )),
            );
            w.decl(
                &format!("fn{k}_max_steps"),
                &decl,
                f.file,
                clause_span(&|c| matches!(c, C::MaxSteps(_))),
            );
        }
        let mut fields = Vec::new();
        if l.safety_pre.is_some() {
            fields.push(format!("  safetyPre := fn{k}_safety"));
        }
        if l.behavior_pre.is_some() {
            fields.push(format!("  behaviorPre := fn{k}_pre"));
        }
        if l.post.is_some() {
            fields.push(format!("  postReturn := fn{k}_post"));
        }
        fields.push(format!(
            "  effects := {{ terminates := {}, noUnwind := {}, noAbort := true }}",
            l.terminates, l.no_unwind
        ));
        w.push("");
        let decl = format!(
            "noncomputable def fn{k}_contract :\n    \
             Trusted.Framework.FnContract Query Val CallerMemory := {{\n{}\n}}",
            fields.join("\n")
        );
        w.decl(&format!("fn{k}_contract"), &decl, f.file, f.attr_span);

        let require_inhabited = f.vacuous_ok.is_none();
        if let Some(reason) = &f.vacuous_ok {
            let reason = reason.split_whitespace().collect::<Vec<_>>().join(" ");
            gap_lean_prefix.push(format!(".waivedInhabitation fn{k}_id"));
            gap_tags.push(format!("waivedInhabitation({full_id})"));
            lean_entries.push((
                Some(format!("    -- vacuous_ok: {reason}")),
                format!(
                    "    {{ identity := fn{k}_id, sig := fn{k}_sig, contract := fn{k}_contract, \
                     requireInhabited := false }}"
                ),
            ));
        } else {
            lean_entries.push((
                None,
                format!(
                    "    {{ identity := fn{k}_id, sig := fn{k}_sig, contract := fn{k}_contract }}"
                ),
            ));
        }

        closure_entries.push(ClosureEntry {
            identity: full_id,
            signature: sig_doc,
            is_unsafe: f.is_unsafe,
            safety_pre: l.safety_pre.clone(),
            behavior_pre: l.behavior_pre.clone(),
            post_return: l.post.clone(),
            max_steps: l.max_steps.clone(),
            terminates: l.terminates,
            no_unwind: l.no_unwind,
            no_abort: true,
            require_inhabited,
        });
    }

    for (m, callee) in unannotated_safe_callees.iter().enumerate() {
        let sig_str = captured_mir_signature_record(callee);
        let short_path = callee.identity.strip_prefix("rust-path-v1::").unwrap_or(&callee.identity);
        w.push("");
        w.runtime_def(
            &format!("callee{m}_id"),
            &format!(
                "{}\ndef callee{m}_id : String :=\n  {}",
                doc_comment(&format!(
                    "Unannotated safe callee `{}` (default UB-freedom entry).",
                    doc_text(short_path)
                )),
                lean_string(&callee.identity),
            ),
        );
        w.push("");
        w.runtime_def(
            &format!("callee{m}_sig"),
            &format!(
                "{}\ndef callee{m}_sig : MirSignature :=\n  {sig_str}",
                doc_comment(&format!("Captured MIR signature of `{}`.", doc_text(short_path))),
            ),
        );
        w.push("");
        w.runtime_def(
            &format!("callee{m}_contract"),
            &format!(
                "noncomputable def callee{m}_contract :\n    \
                 Trusted.Framework.FnContract Query Val CallerMemory := {{\n  \
                 effects := {{ terminates := false, noUnwind := false, noAbort := false }}\n}}"
            ),
        );
        lean_entries.push((
            None,
            format!(
                "    {{ identity := callee{m}_id, sig := callee{m}_sig, \
                 contract := callee{m}_contract }}"
            ),
        ));
        closure_entries.push(ClosureEntry {
            identity: callee.identity.clone(),
            signature: format!("fn {short_path}"),
            is_unsafe: false,
            safety_pre: None,
            behavior_pre: None,
            post_return: None,
            max_steps: None,
            terminates: false,
            no_unwind: false,
            no_abort: false,
            require_inhabited: true,
        });
    }

    let mut assumptions = Vec::new();
    if runtime.neg_ptr_is_aligned.get() {
        assumptions.push("provenance_alignment_assumption");
        gap_lean_prefix
            .push(".configuredReferenceScope \"provenance_alignment_assumption\"".into());
        gap_tags.push("configuredReferenceScope(provenance_alignment_assumption)".into());
    }
    if runtime.after_expiry_frame.get() {
        assumptions.push("mut_ref_uniqueness_frame_assumption");
        gap_lean_prefix
            .push(".configuredReferenceScope \"mut_ref_uniqueness_frame_assumption\"".into());
        gap_tags.push("configuredReferenceScope(mut_ref_uniqueness_frame_assumption)".into());
    }

    for tag in DOWNSTREAM_GAP_TAGS {
        gap_tags.push((*tag).to_string());
    }

    let any_terminates = closure_entries.iter().any(|e| e.terminates);
    let (claim_shapes_lean, claim_shapes_tags): (&str, &[&str]) = if any_terminates {
        ("[.forallSafety, .termination]", &["forallSafety", "termination"])
    } else {
        ("[.forallSafety]", &["forallSafety"])
    };

    let gaps_lean = if gap_lean_prefix.is_empty() {
        "defaultMirDownstreamGaps".to_string()
    } else {
        format!("{} :: defaultMirDownstreamGaps", gap_lean_prefix.join(" :: "))
    };

    let entries_field = if lean_entries.is_empty() {
        "  entries := []".to_string()
    } else {
        let mut formatted_entries = Vec::new();
        let total_entries = lean_entries.len();
        for (idx, (comment, item)) in lean_entries.into_iter().enumerate() {
            let sep = if idx + 1 == total_entries { "" } else { "," };
            if let Some(c) = comment {
                formatted_entries.push(c);
            }
            formatted_entries.push(format!("{item}{sep}"));
        }
        format!("  entries := [\n{}\n  ]", formatted_entries.join("\n"))
    };

    let laws_field = if law_decls.is_empty() {
        "  laws := []".to_string()
    } else {
        let items: Vec<String> = law_decls.iter().map(|d| format!("    {d}")).collect();
        format!("  laws := [\n{}\n  ]", items.join(",\n"))
    };

    let mut spec_fields = vec![
        entries_field,
        format!("  claimShapes := {claim_shapes_lean}"),
        format!("  gaps := {gaps_lean}"),
        laws_field,
    ];
    if any_max_steps {
        let mut step_items = Vec::new();
        for (k, (_, l)) in fns.iter().enumerate() {
            if l.max_steps.is_some() {
                step_items.push(format!(
                    "    entrySatisfiesStepBound _p__anneal fn{k}_id fn{k}_sig fn{k}_contract \
                     fn{k}_max_steps"
                ));
            }
        }
        spec_fields
            .push(format!("  stepBounds := fun _p__anneal => [\n{}\n  ]", step_items.join(",\n")));
    }

    w.push("");
    w.runtime_def(
        "specs",
        &format!("noncomputable def specs : MirEnvelopeSpec := {{\n{}\n}}", spec_fields.join("\n")),
    );
    w.push("");
    w.push(&format!("end {namespace}"));
    if module {
        w.push("");
        w.push("end");
    }

    let spec_closure = render_spec_closure_golden(
        lean_module,
        &w.text,
        &w.decls,
        &closure_entries,
        claim_shapes_tags,
        &gap_tags,
        &law_heads,
        any_max_steps,
        &assumptions,
    );

    if module {
        return Lowered { spec_lean: w.text, span_map: String::new(), spec_closure, module_path };
    }
    let map = json!({
        "schema_version": 1,
        "columns": "1-based Unicode scalar values",
        "entries": w.entries,
    });
    let mut span_map = serde_json::to_string_pretty(&map).expect("span map serializes");
    span_map.push('\n');
    Lowered { spec_lean: w.text, span_map, spec_closure, module_path }
}
