// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Seam 6: macro expansion, `#[path]`/`include!` provenance, and
//! primitive/type-name shadowing.

use super::*;

/// Seam 6: Macro expansion, `#[path]` / `include!` provenance, and
/// primitive/type-name shadowing.
#[test]
fn seam_6_macro_expansion_path_and_shadowing() {
    // 6a. Private `macro_rules!` expansion + nested `#[cfg_attr(all(), ...)]`
    // produces the same captured MIR body as the hand-written equivalent.
    let macro_fixture = Capture::new(
        b"macro_rules! mk_fn {\n\
              ($name:ident, $k:expr) => {\n\
                  #[cfg_attr(all(), inline)]\n\
                  pub fn $name(x: u64) -> u64 { x.wrapping_add($k) }\n\
              };\n\
          }\n\
          mk_fn!(selected, 5);\n",
    );
    let plain_fixture = Capture::new(
        b"#[inline]\n\
          pub fn selected(x: u64) -> u64 { x.wrapping_add(5) }\n",
    );
    let macro_out = macro_fixture.selected_command().output().expect("capture macro-generated fn");
    let plain_out = plain_fixture.selected_command().output().expect("capture plain fn");
    assert!(macro_out.status.success(), "{macro_out:?}");
    assert!(plain_out.status.success(), "{plain_out:?}");
    assert_eq!(
        macro_fixture.manifest()["program"],
        plain_fixture.manifest()["program"],
        "macro-expanded MIR drifted from hand-written MIR"
    );

    // 6b. Macro-smuggled unmodeled codegen attrs (`#[unsafe(no_mangle)]`) and
    // `unsafe trait` items still fail closed after expansion.
    let smuggled_no_mangle = Capture::new(
        b"macro_rules! smuggle {\n\
              ($name:ident) => {\n\
                  #[unsafe(no_mangle)]\n\
                  pub fn $name(x: u64) -> u64 { x }\n\
              };\n\
          }\n\
          smuggle!(selected);\n",
    );
    let smuggled_out =
        smuggled_no_mangle.selected_command().output().expect("capture smuggled no_mangle");
    assert_refused(
        "macro-smuggled no_mangle",
        &smuggled_no_mangle,
        &smuggled_out,
        "unsupported",
        "NO_MANGLE",
    );

    let smuggled_unsafe_trait = Capture::new(
        b"macro_rules! smuggle_trait {\n\
              ($name:ident) => {\n\
                  pub unsafe trait $name {}\n\
              };\n\
          }\n\
          smuggle_trait!(HiddenUnsafe);\n\
          pub fn selected(x: u64) -> u64 { x }\n",
    );
    let smuggled_trait_out = smuggled_unsafe_trait
        .command()
        .arg("--scope=crate")
        .output()
        .expect("capture smuggled unsafe trait");
    assert_refused(
        "macro-smuggled unsafe trait",
        &smuggled_unsafe_trait,
        &smuggled_trait_out,
        "unsupported",
        "whole-crate obligation is unsupported: Trait",
    );

    // 6c. Declared vs. undeclared `#[path = "..."]` module and `include!`.
    let path_fixture = Capture::new(
        b"#[path = \"sub.rs\"]\n\
          mod sub;\n\
          pub fn selected(x: u64) -> u64 { sub::helper(x) }\n",
    );
    let sub_path = path_fixture.directory.path().join("sub.rs");
    std::fs::write(&sub_path, b"pub fn helper(x: u64) -> u64 { x }\n").expect("write sub.rs");
    let undeclared_out =
        path_fixture.selected_command().output().expect("capture undeclared #[path]");
    assert_refused(
        "undeclared #[path]",
        &path_fixture,
        &undeclared_out,
        "unsupported",
        "undeclared compiler read",
    );
    let declared_out = path_fixture
        .selected_command()
        .arg("--source-file")
        .arg(&sub_path)
        .output()
        .expect("capture declared #[path]");
    assert!(declared_out.status.success(), "{declared_out:?}");
    let reads = path_fixture.manifest()["source_files"].as_array().unwrap().clone();
    let canon_sub = sub_path.canonicalize().expect("canonicalize sub.rs");
    assert!(
        reads.iter().any(|r| r["path"] == canon_sub.to_str().unwrap()),
        "declared #[path] file missing from manifest source_files: {reads:?}"
    );

    let include_fixture = Capture::new(b"include!(\"body.inc\");\n");
    let inc_path = include_fixture.directory.path().join("body.inc");
    std::fs::write(&inc_path, b"pub fn selected(x: u64) -> u64 { x }\n").expect("write body.inc");
    let undeclared_inc =
        include_fixture.selected_command().output().expect("capture undeclared include!");
    assert_refused(
        "undeclared include!",
        &include_fixture,
        &undeclared_inc,
        "unsupported",
        "undeclared compiler read",
    );
    let declared_inc = include_fixture
        .selected_command()
        .arg("--source-file")
        .arg(&inc_path)
        .output()
        .expect("capture declared include!");
    assert!(declared_inc.status.success(), "{declared_inc:?}");

    // 6d. Primitive / type-name shadowing (distinct from `mod core`): capture
    // reads resolved `ty::Ty`, never raw source identifiers.
    let alias_shadow = Capture::new(
        b"#[allow(non_camel_case_types)]\n\
          type usize = u16;\n\
          pub fn selected(x: usize) -> usize { x }\n",
    );
    let alias_out = alias_shadow.selected_command().output().expect("capture type usize = u16");
    assert!(alias_out.status.success(), "{alias_out:?}");
    let alias_lean = alias_shadow.lean_source();
    assert!(
        alias_lean.contains("Trusted.MirAst.IntWidth.i16")
            && !alias_lean.contains("Trusted.MirAst.IntWidth.isize"),
        "expected shadowed `type usize = u16` to capture as i16, not isize:\n{alias_lean}"
    );

    let struct_shadow = Capture::new(
        b"#[allow(non_camel_case_types)]\n\
          pub struct u8(pub u16);\n\
          pub fn selected(x: u8) -> u16 { x.0 }\n",
    );
    let struct_out = struct_shadow.selected_command().output().expect("capture struct u8");
    assert!(struct_out.status.success(), "{struct_out:?}");
    let struct_lean = struct_shadow.lean_source();
    assert!(
        struct_lean.contains("Trusted.MirAst.MirTy.struct_")
            && struct_lean.contains("Trusted.MirAst.IntWidth.i16")
            && !struct_lean.contains("Trusted.MirAst.IntWidth.i8"),
        "expected shadowing `struct u8(u16)` to capture as a struct of u16, not as u8:\n{struct_lean}"
    );

    let enum_shadow = Capture::new(
        b"#[allow(non_camel_case_types)]\n\
          #[repr(u8)]\n\
          pub enum usize { A = 0, B = 1 }\n\
          pub fn selected(x: usize) -> usize { x }\n",
    );
    let enum_out = enum_shadow.selected_command().output().expect("capture enum usize");
    assert!(enum_out.status.success(), "{enum_out:?}");
    let enum_lean = enum_shadow.lean_source();
    assert!(
        enum_lean.contains("Trusted.MirAst.MirTy.enum")
            && !enum_lean.contains("Trusted.MirAst.IntWidth.isize"),
        "expected shadowed `enum usize` to capture as MirTy.enum, not isize:\n{enum_lean}"
    );
}
