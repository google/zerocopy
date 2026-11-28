// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::fs;

use super::*;

#[test]
fn rejects_duplicate_ids_and_path_escapes() {
    let dir = tempfile::tempdir().unwrap();
    let src_dir = dir.path().join("src");
    fs::create_dir_all(&src_dir).unwrap();
    fs::write(src_dir.join("a.rs"), "pub fn f() -> u32 { 1 }\n").unwrap();
    let manifest_path = dir.path().join("manifest.toml");

    let dup = r#"
schema_version = 1
mir_dialect = "profile_v1"
[[case]]
id = "dup"
source = "src/a.rs"
function = "f"
category = "arith"
expected = "pass"
args = []
expected_return = { kind = "u32", value = "1" }
[[case]]
id = "dup"
source = "src/a.rs"
function = "f"
category = "arith"
expected = "pass"
args = []
expected_return = { kind = "u32", value = "1" }
"#;
    let err = parse_manifest_str(dup, &manifest_path, dir.path()).unwrap_err();
    assert!(err.contains("duplicate corpus case id"), "{err}");

    let escape = r#"
schema_version = 1
mir_dialect = "profile_v1"
[[case]]
id = "esc"
source = "../outside.rs"
function = "f"
category = "arith"
expected = "pass"
args = []
expected_return = { kind = "u32", value = "1" }
"#;
    let err = parse_manifest_str(escape, &manifest_path, dir.path()).unwrap_err();
    assert!(err.contains("disallowed path component"), "{err}");
}

#[test]
fn rejects_invalid_ids_unknown_fields_missing_ub_cause_and_enum_return() {
    let dir = tempfile::tempdir().unwrap();
    let src_dir = dir.path().join("src");
    fs::create_dir_all(&src_dir).unwrap();
    fs::write(src_dir.join("a.rs"), "pub fn f() -> u32 { 1 }\n").unwrap();
    let manifest_path = dir.path().join("manifest.toml");

    for bad_id in ["bad:id", "bad id", "bad\tid"] {
        let toml_txt = format!(
            "schema_version = 1\nmir_dialect = \"profile_v1\"\n[[case]]\nid = {:?}\nsource = \"src/a.rs\"\nfunction = \"f\"\ncategory = \"arith\"\nexpected = \"pass\"\nargs = []\nexpected_return = {{ kind = \"u32\", value = \"1\" }}\n",
            bad_id
        );
        let err = parse_manifest_str(&toml_txt, &manifest_path, dir.path()).unwrap_err();
        assert!(err.contains("[a-z0-9_]+"), "{err}");
    }

    let unknown_field = r#"
schema_version = 1
mir_dialect = "profile_v1"
[[case]]
id = "p"
source = "src/a.rs"
function = "f"
category = "arith"
expected = "pass"
allow_conservative_unsupported = true
args = []
expected_return = { kind = "u32", value = "1" }
"#;
    let err = parse_manifest_str(unknown_field, &manifest_path, dir.path()).unwrap_err();
    assert!(err.contains("unknown field"), "{err}");

    let bad_rustc_flags = r#"
schema_version = 1
mir_dialect = "profile_v1"
[[case]]
id = "p2"
source = "src/a.rs"
function = "f"
category = "arith"
expected = "pass"
rustc_flags = ["-Zmiri-disable-validation"]
args = []
expected_return = { kind = "u32", value = "1" }
"#;
    assert!(parse_manifest_str(bad_rustc_flags, &manifest_path, dir.path()).is_err());

    let missing_ub_cause = r#"
schema_version = 1
mir_dialect = "profile_v1"
[[case]]
id = "u"
source = "src/a.rs"
function = "f"
category = "ub"
expected = "ub"
args = []
"#;
    let err = parse_manifest_str(missing_ub_cause, &manifest_path, dir.path()).unwrap_err();
    assert!(err.contains("miri_ub_contains"), "{err}");

    let enum_ret = r#"
schema_version = 1
mir_dialect = "profile_v1"
[[case]]
id = "e"
source = "src/a.rs"
function = "f"
category = "enums"
expected = "pass"
args = []
expected_return = { kind = "enum", enum_type = "E", variant = "A", variant_index = 0 }
"#;
    let err = parse_manifest_str(enum_ret, &manifest_path, dir.path()).unwrap_err();
    assert!(err.contains("enum `expected_return` is not supported"), "{err}");

    let empty_enum_type = r#"
schema_version = 1
mir_dialect = "profile_v1"
[[case]]
id = "e_empty"
source = "src/a.rs"
function = "f"
category = "enums"
expected = "pass"
args = [{ kind = "enum", enum_type = "", variant = "A", variant_index = 0 }]
expected_return = { kind = "u32", value = "1" }
"#;
    assert!(parse_manifest_str(empty_enum_type, &manifest_path, dir.path()).is_err());

    let conflicting_index = r#"
schema_version = 1
mir_dialect = "profile_v1"
[[case]]
id = "e1"
source = "src/a.rs"
function = "f"
category = "enums"
expected = "pass"
args = [{ kind = "enum", enum_type = "MyEnum", variant = "A", variant_index = 0 }]
expected_return = { kind = "u32", value = "1" }
[[case]]
id = "e2"
source = "src/a.rs"
function = "f"
category = "enums"
expected = "pass"
args = [{ kind = "enum", enum_type = "MyEnum", variant = "A", variant_index = 1 }]
expected_return = { kind = "u32", value = "1" }
"#;
    let err = parse_manifest_str(conflicting_index, &manifest_path, dir.path()).unwrap_err();
    assert!(err.contains("inconsistent enum discriminant"), "{err}");

    let duplicate_index = r#"
schema_version = 1
mir_dialect = "profile_v1"
[[case]]
id = "e1"
source = "src/a.rs"
function = "f"
category = "enums"
expected = "pass"
args = [{ kind = "enum", enum_type = "MyEnum", variant = "A", variant_index = 0 }]
expected_return = { kind = "u32", value = "1" }
[[case]]
id = "e2"
source = "src/a.rs"
function = "f"
category = "enums"
expected = "pass"
args = [{ kind = "enum", enum_type = "MyEnum", variant = "B", variant_index = 0 }]
expected_return = { kind = "u32", value = "1" }
"#;
    let err = parse_manifest_str(duplicate_index, &manifest_path, dir.path()).unwrap_err();
    assert!(err.contains("duplicate enum variant_index"), "{err}");

    for bad_id in ["", "BadId", "bad-id", "bad_\u{00e9}", "bad/id", "bad\\id", "bad\"id", "bad'id"]
    {
        let toml_txt = format!(
            "schema_version = 1\nmir_dialect = \"profile_v1\"\n[[case]]\nid = {:?}\nsource = \"src/a.rs\"\nfunction = \"f\"\ncategory = \"arith\"\nexpected = \"pass\"\nargs = []\nexpected_return = {{ kind = \"u32\", value = \"1\" }}\n",
            bad_id
        );
        let err = parse_manifest_str(&toml_txt, &manifest_path, dir.path()).unwrap_err();
        assert!(err.contains("[a-z0-9_]+"), "{bad_id}: {err}");
    }

    let unpinned_unsup = r#"
schema_version = 1
mir_dialect = "profile_v1"
[[case]]
id = "unsup_no_pin"
source = "src/a.rs"
function = "f"
category = "unsupported_control"
expected = "unsupported_control"
args = []
"#;
    let err = parse_manifest_str(unpinned_unsup, &manifest_path, dir.path()).unwrap_err();
    assert!(err.contains("unsupported_control requires expected_miri"), "{err}");

    for bad_cat in ["", "Arith", "bad-cat", "bad cat"] {
        let toml_txt = format!(
            "schema_version = 1\nmir_dialect = \"profile_v1\"\n[[case]]\nid = \"c\"\nsource = \"src/a.rs\"\nfunction = \"f\"\ncategory = {:?}\nexpected = \"pass\"\nargs = []\nexpected_return = {{ kind = \"u32\", value = \"1\" }}\n",
            bad_cat
        );
        let err = parse_manifest_str(&toml_txt, &manifest_path, dir.path()).unwrap_err();
        assert!(err.contains("[a-z0-9_]+"), "{err}");
    }

    let extra_val_field = r#"
schema_version = 1
mir_dialect = "profile_v1"
[[case]]
id = "bad_val"
source = "src/a.rs"
function = "f"
category = "arith"
expected = "pass"
args = [{ kind = "u32", value = "1", overflow = true }]
expected_return = { kind = "u32", value = "1" }
"#;
    let err = parse_manifest_str(extra_val_field, &manifest_path, dir.path()).unwrap_err();
    assert!(err.contains("is not valid for value kind"), "{err}");

    let unit_extra_val = r#"
schema_version = 1
mir_dialect = "profile_v1"
[[case]]
id = "bad_unit"
source = "src/a.rs"
function = "f"
category = "arith"
expected = "pass"
args = []
expected_return = { kind = "unit", value = "()" }
"#;
    let err = parse_manifest_str(unit_extra_val, &manifest_path, dir.path()).unwrap_err();
    assert!(err.contains("is not valid for value kind"), "{err}");
}
