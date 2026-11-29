// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use super::*;

// `-1` would need a `Neg` language item in this `#![no_core]` fixture; the
// cast spells the same `i8` discriminant without one.
const ORDERING_PINNED: &str = r#"
#[lang = "Ordering"]
#[repr(i8)]
pub enum Ordering { Less = 0xff_u8 as i8, Equal = 0, Greater = 1 }
"#;

const ORDERING_FORGED: &str = r#"
#[lang = "Ordering"]
#[repr(i8)]
pub enum Ordering { Less = 0, Equal = 1, Greater = 2 }
"#;

#[test]
fn stdlib_capability_is_opt_in_and_scoped_to_a_self_contained_named_crate() {
    let mut fixture = Fixture::new(NO_CORE);

    // Without the capability, `#![feature(no_core, lang_items)]` is refused
    // before macro expansion by the closed positive feature allowlist, even
    // for a crate named `core`.
    for name in ["core", "session"] {
        let (output, dir) = fixture.capture(name, &["--select=selected"]);
        assert_refused(&output, &dir, "unsupported", "lang_items, no_core");
    }

    // Even without any `#![feature(...)]` attributes, a normal library crate
    // defining a stable crate-local language item (`#[panic_handler]`) still
    // hits the post-analysis crate-local language item guard.
    let mut panic_lib = Fixture::new(
        "#![no_std]\n\
         #[panic_handler]\n\
         fn panic(_: &core::panic::PanicInfo) -> ! { loop {} }\n\
         pub fn selected(x: u8) -> u8 { x }\n",
    );
    let (output, dir) = panic_lib.capture("session", &["--select=selected"]);
    assert_refused(&output, &dir, "unsupported", "crate-local language item");

    // The capability admits them for the exact crate it names and records
    // itself in the manifest.
    let (output, dir) = fixture.capture("core", &["--select=selected", "--stdlib-crate=core"]);
    assert!(output.status.success(), "{output:?}");
    let captured = manifest(&dir);
    assert_eq!(captured["configuration"]["stdlib_crate"], "core");
    assert_eq!(captured["selected"][0]["path"], "selected");

    // Even under `--stdlib-crate=core`, features outside the version-pinned
    // `core` allowlist (such as `ergonomic_clones` and `custom_mir`) stay
    // refused fail-closed.
    for disallowed in ["ergonomic_clones", "custom_mir"] {
        let mut bad_core = Fixture::new(&format!("#![feature({disallowed})]\n{NO_CORE}"));
        let (output, dir) = bad_core.capture("core", &["--select=selected", "--stdlib-crate=core"]);
        assert_refused(&output, &dir, "unsupported", disallowed);
        assert!(
            String::from_utf8_lossy(&output.stdout).contains("--stdlib-crate core"),
            "{output:?}"
        );
    }

    // Default captures keep their manifest shape: no `stdlib_crate` key.
    let mut plain = Fixture::new("pub fn selected(x: u8) -> u8 { x }\n");
    let (output, dir) = plain.capture("session", &["--select=selected"]);
    assert!(output.status.success(), "{output:?}");
    assert!(manifest(&dir)["configuration"].get("stdlib_crate").is_none());

    // The capability does not transfer to another crate name, whole-crate
    // scope, binaries, or a compilation that sets `cfg(miri)`.
    let (output, dir) = fixture.capture("session", &["--select=selected", "--stdlib-crate=core"]);
    assert_refused(&output, &dir, "unsupported", "does not match crate name");
    let (output, dir) = fixture.capture("core", &["--scope=crate", "--stdlib-crate=core"]);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert_refused(&output, &dir, "unsupported", "requires a library crate and selected roots");
    // `#![no_main]` lets the `#![no_core]` fixture compile as a binary, so
    // the refusal comes from the capability's crate-type check.
    let mut binary = Fixture::new(&format!("#![no_main]\n{NO_CORE}"));
    let (output, dir) = binary.capture(
        "core",
        &["--select=selected", "--stdlib-crate=core", "--crate-type=bin", "--panic=abort"],
    );
    assert_refused(&output, &dir, "unsupported", "requires a library crate");
    let (output, dir) =
        fixture.capture("core", &["--select=selected", "--stdlib-crate=core", "--cfg=miri"]);
    assert_refused(&output, &dir, "unsupported", "cfg(miri)");

    // Profile v2 bodies (here, a reference parameter) stay refused under the
    // capability, whose checks cover only Profile v1.
    let mut by_ref = Fixture::new(&format!("{NO_CORE}pub fn by_ref(x: &u8) -> u8 {{ *x }}\n"));
    let (output, dir) = by_ref.capture("core", &["--select=by_ref", "--stdlib-crate=core"]);
    assert_refused(&output, &dir, "unsupported", "admits only Profile v1 bodies");

    // Runtime overflow checks and primitive Profile v1 `Assert` terminators
    // are refused under the capability: their `Assert` terminators panic
    // through language items (`panic_const_*`) that the captured crate itself
    // defines.
    let (output, dir) =
        fixture.capture("core", &["--select=selected", "--stdlib-crate=core", "--overflow-checks"]);
    assert_refused(&output, &dir, "unsupported", "without overflow checks or Assert terminators");
    let mut div_assert = Fixture::new(&format!(
        "{NO_CORE}\
#[lang = \"div\"]\n\
pub trait Div<Rhs = Self> {{ type Output; fn div(self, rhs: Rhs) -> Self::Output; }}\n\
impl Div for u8 {{ type Output = u8; fn div(self, rhs: u8) -> u8 {{ self / rhs }} }}\n\
#[lang = \"panic_const_div_by_zero\"]\n\
pub const fn panic_const_div_by_zero() -> ! {{ loop {{}} }}\n\
pub fn div_u8(x: u8) -> u8 {{ x / 16u8 }}\n"
    ));
    let (output, dir) =
        div_assert.capture("core", &["--select=div_u8", "--stdlib-crate=core"]);
    assert_refused(&output, &dir, "unsupported", "without overflow checks or Assert terminators");

    // A crate named `core` that loads the sysroot's `core` is not
    // self-contained, so the capability does not apply to it.
    let mut linked = Fixture::new("#![no_std]\npub fn selected(x: u8) -> u8 { x }\n");
    let (output, dir) = linked.capture("core", &["--select=selected", "--stdlib-crate=core"]);
    assert_refused(&output, &dir, "unsupported", "loads no other crate");

    // `--stdlib-crate=core` still strictly refuses ambient `static` reads in
    // constants (including pre-folded match patterns) and `const_eval_select`
    // compile-time arms calling ambient intrinsics (while non-selected lookup
    // statics in verbatim `core` remain permitted).
    let mut selected_static = Fixture::new(&format!(
        "{NO_CORE}\
#[lang = \"sync\"] pub unsafe trait Sync {{}}\n\
unsafe impl Sync for u8 {{}}\n\
static S: u8 = 7;\n\
const C: u8 = S;\n\
pub fn selected_static(_x: u8) -> u8 {{ C }}\n"
    ));
    let (output, dir) =
        selected_static.capture("core", &["--select=selected_static", "--stdlib-crate=core"]);
    assert_refused(&output, &dir, "unsupported", "static");

    // Pre-folded match pattern reading a `static` must also fail closed even
    // though `SwitchInt` folds `C` to scalar `7` before body extraction.
    let mut folded_match_static = Fixture::new(&format!(
        "{NO_CORE}\
#[lang = \"sync\"] pub unsafe trait Sync {{}}\n\
unsafe impl Sync for u8 {{}}\n\
#[lang = \"eq\"] pub trait PartialEq<Rhs: ?Sized = Self> {{}}\n\
impl PartialEq for u8 {{}}\n\
#[lang = \"structural_peq\"] pub trait StructuralPartialEq {{}}\n\
impl StructuralPartialEq for u8 {{}}\n\
static S: u8 = 7;\n\
const C: u8 = S;\n\
pub fn selected_match(x: u8) -> u8 {{ match x {{ C => 1, _ => 0 }} }}\n"
    ));
    let (output, dir) =
        folded_match_static.capture("core", &["--select=selected_match", "--stdlib-crate=core"]);
    assert_refused(&output, &dir, "unsupported", "static");

    let mut core_const_eval_select = Fixture::new(
        "#![feature(no_core, lang_items, intrinsics, unboxed_closures, auto_traits)]\n\
         #![no_core]\n\
         #[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
         #[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
         #[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
         #[lang = \"copy\"] pub trait Copy {}\n\
         impl Copy for u8 {}\n\
         #[lang = \"freeze\"] pub unsafe auto trait Freeze {}\n\
         #[lang = \"destruct\"] pub trait Destruct {}\n\
         #[lang = \"tuple_trait\"] pub trait Tuple {}\n\
         #[lang = \"fn_once\"] pub trait FnOnce<Args: Tuple> { #[lang = \"fn_once_output\"] type Output; extern \"rust-call\" fn call_once(self, args: Args) -> Self::Output; }\n\
         #[rustc_intrinsic] pub const fn const_eval_select<ARG: Tuple, F, G, RET>(arg: ARG, called_in_const: F, called_at_rt: G) -> RET where G: FnOnce<ARG, Output = RET>, F: FnOnce<ARG, Output = RET>;\n\
         #[rustc_intrinsic] pub const fn type_name<T: ?Sized>() -> &'static str;\n\
         const fn ct() -> u8 { let _ = type_name::<u8>(); 1 }\n\
         fn rt() -> u8 { 2 }\n\
         const N: u8 = const_eval_select((), ct, rt);\n\
         pub fn selected(_x: u8) -> u8 { N }\n",
    );
    let (output, dir) =
        core_const_eval_select.capture("core", &["--select=selected", "--stdlib-crate=core"]);
    assert_refused(&output, &dir, "unsupported", "type_name");

    // Pre-folded `ptr_guaranteed_cmp` constants (match patterns, const-generic
    // valtrees, array lengths, and indirect helper calls) must also fail closed
    // under `--stdlib-crate=core`, even when `rustc` folds them to raw scalars
    // before MIR extraction.
    let pgc_prelude = "\
#![feature(no_core, lang_items, intrinsics, auto_traits)]\n\
#![allow(internal_features)]\n\
#![no_core]\n\
#[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
#[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
#[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
#[lang = \"copy\"] pub trait Copy {}\n\
impl Copy for u8 {}\n\
impl Copy for usize {}\n\
#[lang = \"freeze\"] pub unsafe auto trait Freeze {}\n\
#[lang = \"eq\"] pub trait PartialEq<Rhs: ?Sized = Self> {}\n\
impl PartialEq for u8 {}\n\
#[lang = \"structural_peq\"] pub trait StructuralPartialEq {}\n\
impl StructuralPartialEq for u8 {}\n\
#[rustc_intrinsic] pub const fn ptr_guaranteed_cmp<T>(ptr: *const T, other: *const T) -> u8;\n";
    let pgc_cases: &[(&str, &str)] = &[
        (
            "sel_match",
            "const C: u8 = ptr_guaranteed_cmp(0 as *const u8, 0 as *const u8);\n\
             pub fn sel_match(x: u8) -> u8 { match x { C => 1, _ => 0 } }\n",
        ),
        (
            "sel_indirect_match",
            "const fn helper() -> u8 { ptr_guaranteed_cmp(0 as *const u8, 0 as *const u8) }\n\
             const C: u8 = helper();\n\
             pub fn sel_indirect_match(x: u8) -> u8 { match x { C => 1, _ => 0 } }\n",
        ),
        (
            "sel_array_len",
            "const C: u8 = ptr_guaranteed_cmp(0 as *const u8, 0 as *const u8);\n\
             const LEN: u8 = { let _a = [0u8; C as usize]; 1 };\n\
             pub fn sel_array_len(x: u8) -> u8 { match x { LEN => 1, _ => 0 } }\n",
        ),
        (
            "sel_generic_valtree",
            "const C: u8 = ptr_guaranteed_cmp(0 as *const u8, 0 as *const u8);\n\
             const fn pick<const N: u8>() -> u8 { N }\n\
             const VAL: u8 = pick::<C>();\n\
             pub fn sel_generic_valtree(x: u8) -> u8 { match x { VAL => 1, _ => 0 } }\n",
        ),
        (
            "sel_direct",
            "const C: u8 = ptr_guaranteed_cmp(0 as *const u8, 0 as *const u8);\n\
             pub fn sel_direct(_x: u8) -> u8 { C }\n",
        ),
    ];
    for &(select_fn, body) in pgc_cases {
        let mut pgc = Fixture::new(&format!("{pgc_prelude}{body}"));
        let (output, dir) =
            pgc.capture("core", &[&format!("--select={select_fn}"), "--stdlib-crate=core"]);
        assert_refused(&output, &dir, "unsupported", "ptr_guaranteed_cmp");
    }

    // Static-initialized memoization regressions: under `--stdlib-crate=core`,
    // `StaticRef` is exempted strictly on `DefKind::Static` initializer bodies
    // (and their own promoted fragments)—never on callable `const fn`,
    // `const_trait_impl`, or `const_destruct` (`impl const Drop`) bodies. When
    // `static INIT` evaluates such a body before `const C`, `rustc` memoizes
    // `mir_for_ctfe`, `mir_shims`, and `eval_static_initializer`, so `C` hits
    // all query caches without re-invoking hooks; both direct and pre-folded
    // match uses of `C` must still fail closed.
    let const_trait_static_memo = "\
#![feature(no_core, lang_items, auto_traits, const_trait_impl)]\n\
#![allow(internal_features)]\n\
#![no_core]\n\
#[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
#[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
#[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
#[lang = \"copy\"] pub trait Copy {}\n\
impl Copy for u8 {}\n\
#[lang = \"freeze\"] pub unsafe auto trait Freeze {}\n\
#[lang = \"sync\"] pub unsafe trait Sync {}\n\
unsafe impl Sync for u8 {}\n\
#[lang = \"eq\"] pub trait PartialEq<Rhs: ?Sized = Self> {}\n\
impl PartialEq for u8 {}\n\
#[lang = \"structural_peq\"] pub trait StructuralPartialEq {}\n\
impl StructuralPartialEq for u8 {}\n\
static S: u8 = 7;\n\
pub const trait Read { fn read() -> u8; }\n\
pub struct Reader;\n\
impl const Read for Reader { fn read() -> u8 { S } }\n\
const fn via_trait<T: [const] Read>() -> u8 { T::read() }\n\
#[allow(dead_code)]\n\
static INIT: u8 = via_trait::<Reader>();\n\
const C: u8 = via_trait::<Reader>();\n\
pub fn selected_direct(_x: u8) -> u8 { C }\n\
pub fn selected_match(x: u8) -> u8 { match x { C => 1, _ => 0 } }\n";
    for select_fn in ["selected_direct", "selected_match"] {
        let mut fixture = Fixture::new(const_trait_static_memo);
        let (output, dir) =
            fixture.capture("core", &[&format!("--select={select_fn}"), "--stdlib-crate=core"]);
        assert_refused(&output, &dir, "unsupported", "static");
    }

    let const_destruct_static_memo = "\
#![feature(no_core, lang_items, auto_traits, const_trait_impl, const_destruct)]\n\
#![allow(internal_features)]\n\
#![no_core]\n\
#[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
#[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
#[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
#[lang = \"copy\"] pub trait Copy {}\n\
impl Copy for u8 {}\n\
#[lang = \"freeze\"] pub unsafe auto trait Freeze {}\n\
#[lang = \"sync\"] pub unsafe trait Sync {}\n\
unsafe impl Sync for u8 {}\n\
#[lang = \"legacy_receiver\"] pub trait LegacyReceiver {}\n\
impl<T: PointeeSized> LegacyReceiver for &mut T {}\n\
#[lang = \"destruct\"] pub const trait Destruct {}\n\
#[lang = \"drop\"] pub const trait Drop { fn drop(&mut self); }\n\
#[lang = \"drop_glue\"] pub const unsafe fn drop_glue<T: PointeeSized>(_: &mut T) where T: [const] Destruct {}\n\
#[lang = \"eq\"] pub trait PartialEq<Rhs: ?Sized = Self> {}\n\
impl PartialEq for u8 {}\n\
#[lang = \"structural_peq\"] pub trait StructuralPartialEq {}\n\
impl StructuralPartialEq for u8 {}\n\
static S: u8 = 7;\n\
struct Bomb<'a>(&'a mut u8);\n\
impl const Drop for Bomb<'_> { fn drop(&mut self) { *self.0 = S; } }\n\
const fn via_drop() -> u8 { let mut out = 0u8; { let _b = Bomb(&mut out); } out }\n\
#[allow(dead_code)]\n\
static INIT: u8 = via_drop();\n\
const C: u8 = via_drop();\n\
pub fn selected_direct(_x: u8) -> u8 { C }\n\
pub fn selected_match(x: u8) -> u8 { match x { C => 1, _ => 0 } }\n";
    for select_fn in ["selected_direct", "selected_match"] {
        let mut fixture = Fixture::new(const_destruct_static_memo);
        let (output, dir) =
            fixture.capture("core", &[&format!("--select={select_fn}"), "--stdlib-crate=core"]);
        assert_refused(&output, &dir, "unsupported", "static");
    }

    let mut core_diverging_caller_loc = Fixture::new(
        "#![feature(no_core, lang_items, intrinsics, auto_traits)]\n\
         #![allow(internal_features)]\n\
         #![no_core]\n\
         #[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
         #[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
         #[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
         #[lang = \"copy\"] pub trait Copy {}\n\
         impl Copy for u8 {}\n\
         #[lang = \"freeze\"] pub unsafe auto trait Freeze {}\n\
         #[lang = \"panic_location\"]\n\
         pub struct Location<'a> { _file: &'a str }\n\
         #[rustc_intrinsic]\n\
         pub const fn caller_location() -> &'static Location<'static>;\n\
         fn diverge_any<F>(_f: F) -> ! { loop {} }\n\
         pub fn selected(x: u8) -> u8 { match x { 255 => diverge_any(caller_location), _ => x } }\n",
    );
    let (output, dir) =
        core_diverging_caller_loc.capture("core", &["--select=selected", "--stdlib-crate=core"]);
    assert_refused(&output, &dir, "unsupported", "caller_location");

    // Valid unselected static-to-static references inside promoted fragments
    // (`B::promoted[0]`, `C::promoted[0]`, `D::promoted[0]`) remain admitted
    // under `--stdlib-crate=core`.
    let mut static_promoted = Fixture::new(&format!(
        "{NO_CORE}\
#[lang = \"sync\"] pub unsafe trait Sync {{}}\n\
unsafe impl Sync for u8 {{}}\n\
unsafe impl<T: Sync> Sync for &T {{}}\n\
unsafe impl<T: Sync, const N: usize> Sync for [T; N] {{}}\n\
static A: u8 = 7;\n\
pub static B: &[&u8; 1] = &[&A];\n\
pub static C: &&u8 = &&A;\n\
pub static D: &[u8; 1] = &[A];\n"
    ));
    let (output, _) =
        static_promoted.capture("core", &["--select=selected", "--stdlib-crate=core"]);
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn stdlib_capability_validates_a_local_ordering_lang_item_shape() {
    let mut pinned = Fixture::new(&format!("{NO_CORE}{ORDERING_PINNED}"));
    let (output, _) = pinned.capture("core", &["--select=selected", "--stdlib-crate=core"]);
    assert!(output.status.success(), "{output:?}");

    let mut forged = Fixture::new(&format!("{NO_CORE}{ORDERING_FORGED}"));
    let (output, dir) = forged.capture("core", &["--select=selected", "--stdlib-crate=core"]);
    assert_refused(&output, &dir, "unsupported", "does not have the modeled shape");
}

#[test]
fn stdlib_capability_keeps_the_declared_source_namespace_closed() {
    // An undeclared `..` module outside the declared tree stays a hard
    // refusal under both normal captures and `--stdlib-crate=core`.
    let mut plain = Fixture::new(
        "#[path = \"../outside/m.rs\"]\npub mod outside;\npub fn selected(x: u8) -> u8 { x }\n",
    );
    let plain_outside = plain.directory.path().canonicalize().unwrap().join("outside/m.rs");
    std::fs::create_dir_all(plain_outside.parent().unwrap()).unwrap();
    std::fs::write(&plain_outside, "pub fn other() {}\n").unwrap();
    let (output, dir) = plain.capture("core", &["--select=selected"]);
    assert_refused(&output, &dir, "unsupported", "undeclared compiler read");

    let mut fixture =
        Fixture::new(&format!("{NO_CORE}#[path = \"../outside/m.rs\"]\npub mod outside;\n"));
    let outside = fixture.directory.path().canonicalize().unwrap().join("outside/m.rs");
    std::fs::create_dir_all(outside.parent().unwrap()).unwrap();
    std::fs::write(&outside, "pub fn other() {}\n").unwrap();
    let (output, dir) = fixture.capture("core", &["--select=selected", "--stdlib-crate=core"]);
    assert_refused(&output, &dir, "unsupported", "undeclared compiler read");
    // Declaring the file admits the same `..` path (the loader resolves it
    // through declared ancestors), and the read is bound in the manifest.
    fixture.sources.push(outside.clone());
    let (output, dir) = fixture.capture("core", &["--select=selected", "--stdlib-crate=core"]);
    assert!(output.status.success(), "{output:?}");
    let reads = manifest(&dir)["source_files"].as_array().unwrap().clone();
    assert!(reads.iter().any(|read| read["path"] == outside.to_str().unwrap()), "{reads:?}");
}

#[test]
fn imported_sysroot_snippet_probes_do_not_mask_compiler_diagnostics() {
    // Rendering this error's "function defined here" note re-reads `core`'s
    // source from the sysroot. That probe must not become an undeclared-read
    // refusal that hides the compiler's own failure.
    let mut fixture =
        Fixture::new("pub fn selected() -> u64 { 0 }\npub fn bad() { core::mem::drop(); }\n");
    let (output, dir) = fixture.capture("session", &["--select=selected"]);
    assert_refused(&output, &dir, "compiler_failed", "rustc rejected the compilation");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(!stdout.contains("undeclared compiler read"), "{output:?}");
    assert!(String::from_utf8_lossy(&output.stderr).contains("E0061"), "{output:?}");
}
