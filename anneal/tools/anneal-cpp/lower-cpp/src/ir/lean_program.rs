// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Block/body chunk hoisting, SCC emission ordering, and `Program::lean`.

use super::*;

impl Block {
    /// Renders the block; statement lists longer than
    /// `chunk::INLINE_LIMIT` are hoisted into `{prefix}_stmts_*` definitions
    /// appended to `defs`.
    fn lean_compact(&self, prefix: &str, defs: &mut Vec<String>) -> String {
        let stmts: Vec<String> = self.stmts.iter().map(Stmt::lean).collect();
        let stmts = if stmts.len() > chunk::INLINE_LIMIT {
            let h = chunk::hoist_list(&format!("{prefix}_stmts"), "CppStmt", &stmts);
            defs.extend(h.defs);
            h.expr
        } else {
            lean_list(stmts)
        };
        format!("{{ stmts := {stmts}, term := {} }}", self.term.lean())
    }
}

impl Body {
    fn is_large(&self) -> bool {
        self.locals.len() > chunk::INLINE_LIMIT
            || self.blocks.len() > chunk::INLINE_LIMIT
            || self.blocks.iter().any(|b| b.stmts.len() > chunk::INLINE_LIMIT)
    }

    /// Renders `def {name} : CppBody`, preceded by hoisted chunk definitions
    /// when any list exceeds `chunk::INLINE_LIMIT`.
    fn lean_def(&self, name: &str) -> String {
        let mut out = String::new();
        let mut defs = Vec::new();
        let (locals, blocks) = if self.is_large() {
            let locals: Vec<String> = self.locals.iter().map(LocalDecl::lean).collect();
            let locals = if locals.len() > chunk::INLINE_LIMIT {
                let h = chunk::hoist_list(&format!("{name}_locals"), "CppLocalDecl", &locals);
                defs.extend(h.defs);
                h.expr
            } else {
                lean_list(locals)
            };
            let blocks: Vec<String> = self
                .blocks
                .iter()
                .enumerate()
                .map(|(j, b)| b.lean_compact(&format!("{name}_bb{j}"), &mut defs))
                .collect();
            let blocks = if blocks.len() > chunk::INLINE_LIMIT {
                let h = chunk::hoist_list(&format!("{name}_blocks"), "CppBlock", &blocks);
                defs.extend(h.defs);
                h.expr
            } else {
                lean_list(blocks)
            };
            (format!("  locals := {locals}\n"), format!("  blocks := {blocks}\n"))
        } else {
            (self.lean_inline_locals(), self.lean_inline_blocks())
        };
        for d in defs {
            out.push_str(&d);
            out.push('\n');
        }
        let _ = writeln!(out, "/-- `{}` -/", comment_text(&self.identity));
        let _ = writeln!(out, "def {name} : CppBody := {{");
        let _ = writeln!(out, "  identity := {}", lean_str(&self.identity));
        let _ = writeln!(out, "  isExternal := {}", lean_bool(self.is_external));
        let _ = writeln!(out, "  sig := {}", self.sig.lean());
        out.push_str(&locals);
        out.push_str(&blocks);
        let _ = writeln!(out, "  entryBlock := {}", self.entry_block);
        out.push_str("}\n\n");
        out
    }

    fn lean_inline_locals(&self) -> String {
        let mut out = String::from("  locals := [");
        for (j, l) in self.locals.iter().enumerate() {
            out.push_str(if j == 0 { "\n" } else { ",\n" });
            let _ = write!(out, "    -- _{j}: {}\n    {}", comment_text(&l.debug_name), l.lean());
        }
        out.push_str(if self.locals.is_empty() { "]\n" } else { "\n  ]\n" });
        out
    }

    fn lean_inline_blocks(&self) -> String {
        let mut out = String::from("  blocks := [");
        for (j, blk) in self.blocks.iter().enumerate() {
            out.push_str(if j == 0 { "\n" } else { ",\n" });
            let _ = writeln!(out, "    -- bb{j}");
            out.push_str("    { stmts := [");
            for (k, s) in blk.stmts.iter().enumerate() {
                out.push_str(if k == 0 { "\n" } else { ",\n" });
                let _ = write!(out, "        {}", s.lean());
            }
            out.push_str("]\n");
            let _ = write!(out, "      term := {} }}", blk.term.lean());
        }
        out.push_str(if self.blocks.is_empty() { "]\n" } else { "\n  ]\n" });
        out
    }
}

impl Program {
    /// Body indices in callee-first SCC order over direct calls. Falls back
    /// to capture order if identities are not unique.
    fn body_emission_order(&self) -> Vec<usize> {
        let identities: Vec<String> = self.bodies.iter().map(|b| b.identity.clone()).collect();
        let mut edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for b in &self.bodies {
            for blk in &b.blocks {
                if let Terminator::Call(callee, ..) = &blk.term {
                    edges.entry(b.identity.clone()).or_default().insert(callee.clone());
                }
            }
        }
        let Ok(sccs) = scc::callee_first_sccs(&identities, &edges) else {
            return (0..self.bodies.len()).collect();
        };
        let position: BTreeMap<&str, usize> =
            identities.iter().enumerate().map(|(i, s)| (s.as_str(), i)).collect();
        sccs.iter().flat_map(|c| c.members.iter().map(|m| position[m.as_str()])).collect()
    }
}

impl Program {
    pub fn lean(&self, meta: &EmitMeta<'_>) -> String {
        let mut out = String::new();
        let _ = writeln!(out, "-- Generated by anneal-lower-cpp from a RawCppBundle (schema v1).");
        let _ =
            writeln!(out, "-- DO NOT EDIT: regenerate with anneal-clang-dump | anneal-lower-cpp.");
        let _ = writeln!(out, "-- tu_main_file: {}", comment_text(meta.tu_main_file));
        let _ = writeln!(out, "-- target_triple: {}", comment_text(meta.target_triple));
        let _ = writeln!(out, "-- lang_standard: {}", comment_text(meta.lang_standard));
        // `prelude` plus explicit `Init` imports avoids an implicit `Init`
        // import; `Trusted.CppAst` is defined by the companion C/C++
        // semantics stack.
        out.push_str(
            "module\nprelude\npublic import Init.NotationExtra\npublic import Trusted.CppAst\n\n\
             @[expose] public section\n\n",
        );
        let _ = writeln!(out, "namespace {}", meta.namespace);
        out.push_str("open Trusted.CppAst\n\n");

        let p = &self.policy;
        out.push_str("def policy : CppLangPolicy := {\n");
        let _ = writeln!(out, "  pointerWidthBits := {}", p.pointer_width_bits);
        let _ = writeln!(out, "  charIsSigned := {}", lean_bool(p.char_is_signed));
        let _ = writeln!(out, "  strictAliasing := {}", lean_bool(p.strict_aliasing));
        let _ = writeln!(
            out,
            "  signedOverflow := {}",
            match p.signed_overflow {
                SignedOverflowMode::IsoUB => "SignedOverflowMode.isoUB",
                SignedOverflowMode::Wrapv => "SignedOverflowMode.wrapv",
            }
        );
        let _ = writeln!(out, "  exceptionsOff := {}", lean_bool(p.exceptions_off));
        out.push_str("}\n\n");

        out.push_str("def records : List CppRecordDef := [");
        for (i, r) in self.records.iter().enumerate() {
            out.push_str(if i == 0 { "\n" } else { ",\n" });
            let _ = writeln!(out, "  {{ recordId := {}", lean_str(&r.record_id));
            let _ = writeln!(out, "    isUnion := {}", lean_bool(r.is_union));
            let _ = writeln!(out, "    sizeBytes := {}", r.size_bytes);
            let _ = writeln!(out, "    alignBytes := {}", r.align_bytes);
            out.push_str("    fields := [");
            for (j, f) in r.fields.iter().enumerate() {
                out.push_str(if j == 0 { "\n" } else { ",\n" });
                let _ = write!(
                    out,
                    "      {{ name := {}, offsetBits := {}, bitWidth := {}, ty := {} }}",
                    lean_str(&f.name),
                    f.offset_bits,
                    match f.bit_width {
                        None => "none".to_owned(),
                        Some(w) => format!("(some {w})"),
                    },
                    f.ty.lean()
                );
            }
            out.push_str("] }");
        }
        out.push_str(if self.records.is_empty() { "]\n\n" } else { "\n]\n\n" });

        // Body definitions are emitted callee-first by SCC (deterministic and
        // independent of capture order); `program.bodies` keeps the captured
        // order, which fixes every `defId`.
        let body_names: Vec<String> = self
            .bodies
            .iter()
            .enumerate()
            .map(|(i, b)| format!("body_{}_{}", i, lean_ident_suffix(&b.identity)))
            .collect();
        for i in self.body_emission_order() {
            out.push_str(&self.bodies[i].lean_def(&body_names[i]));
        }

        out.push_str("def program : CppProgram := {\n");
        out.push_str("  policy := policy\n");
        let _ = writeln!(out, "  isPartial := {}", lean_bool(self.is_partial));
        out.push_str("  records := records\n");
        let _ = writeln!(out, "  bodies := {}", lean_list(body_names));
        let _ = writeln!(out, "  entryDefId := {}", self.entry_def_id);
        out.push_str("}\n\n");
        let _ = writeln!(out, "end {}", meta.namespace);
        out.push_str("\nend\n");
        out
    }
}
