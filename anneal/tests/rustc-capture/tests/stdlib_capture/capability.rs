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
