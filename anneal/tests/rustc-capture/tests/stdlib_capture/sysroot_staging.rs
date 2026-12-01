// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use super::*;

/// Recursively copy every file of `from` into `to`, recording each copy.
///
/// Symlinks are followed: Anneal's Nix `symlinkJoin` test sysroot
/// (`anneal/flake.nix`) is a tree of real directories whose files are
/// symlinks into the store. A symlink may therefore resolve outside `from`;
/// copying its target's contents keeps every staged path a regular file
/// under `to`. A directory that resolves to one of its own ancestors would
/// recurse forever, so it is refused, as are dangling links and special
/// files, rather than silently staging an incomplete tree.
fn stage_tree(from: &Path, to: &Path, staged: &mut Vec<PathBuf>) {
    stage_dir(from, to, staged, &mut Vec::new());
}

fn stage_dir(from: &Path, to: &Path, staged: &mut Vec<PathBuf>, ancestors: &mut Vec<PathBuf>) {
    let resolved = from.canonicalize().unwrap();
    assert!(!ancestors.contains(&resolved), "symlink cycle at {}", from.display());
    ancestors.push(resolved);
    std::fs::create_dir_all(to).unwrap();
    let mut entries: Vec<_> = std::fs::read_dir(from).unwrap().map(|e| e.unwrap()).collect();
    entries.sort_by_key(|e| e.file_name());
    for entry in entries {
        let path = entry.path();
        // Unlike `DirEntry::file_type`, `fs::metadata` follows symlinks.
        let kind = std::fs::metadata(&path)
            .unwrap_or_else(|e| panic!("cannot stage {}: {e}", path.display()))
            .file_type();
        let target = to.join(entry.file_name());
        if kind.is_dir() {
            stage_dir(&path, &target, staged, ancestors);
        } else if kind.is_file() {
            std::fs::copy(&path, &target).unwrap();
            staged.push(target);
        } else {
            panic!("cannot stage special file {}", path.display());
        }
    }
    ancestors.pop();
}

#[test]
fn stage_tree_copies_through_symlinked_files_and_directories() {
    use std::os::unix::fs::symlink;

    // A `symlinkJoin`-style tree: real directories, a file symlink, and a
    // directory symlink, both resolving outside the staged root.
    let store = tempfile::tempdir().unwrap();
    std::fs::write(store.path().join("lib.rs"), "lib").unwrap();
    std::fs::create_dir(store.path().join("dir")).unwrap();
    std::fs::write(store.path().join("dir/nested.rs"), "nested").unwrap();
    let tree = tempfile::tempdir().unwrap();
    let src = tree.path().join("src");
    std::fs::create_dir(&src).unwrap();
    symlink(store.path().join("lib.rs"), src.join("lib.rs")).unwrap();
    symlink(store.path().join("dir"), src.join("linked")).unwrap();
    std::fs::write(src.join("plain.rs"), "plain").unwrap();

    let out = tempfile::tempdir().unwrap();
    let to = out.path().join("staged");
    let mut staged = Vec::new();
    stage_tree(tree.path(), &to, &mut staged);

    let expected: Vec<(PathBuf, &str)> = vec![
        (to.join("src/lib.rs"), "lib"),
        (to.join("src/linked/nested.rs"), "nested"),
        (to.join("src/plain.rs"), "plain"),
    ];
    let paths: Vec<&PathBuf> = expected.iter().map(|(path, _)| path).collect();
    assert_eq!(staged.iter().collect::<Vec<_>>(), paths);
    for (path, contents) in &expected {
        assert!(std::fs::symlink_metadata(path).unwrap().is_file(), "{path:?}");
        assert_eq!(std::fs::read_to_string(path).unwrap(), *contents);
    }
    assert!(std::fs::symlink_metadata(to.join("src/linked")).unwrap().is_dir());
}

#[test]
#[should_panic(expected = "symlink cycle")]
fn stage_tree_refuses_symlink_cycles() {
    let tree = tempfile::tempdir().unwrap();
    std::fs::create_dir(tree.path().join("a")).unwrap();
    std::os::unix::fs::symlink(tree.path(), tree.path().join("a/loop")).unwrap();
    let out = tempfile::tempdir().unwrap();
    stage_tree(tree.path(), &out.path().join("staged"), &mut Vec::new());
}

#[test]
fn verbatim_sysroot_core_captures_selected_scalar_functions() {
    let library = sysroot().join("lib/rustlib/src/rust/library");
    if !library.join("core/src/lib.rs").is_file() {
        // `rust-src` is optional: the packaged omnibus archive omits
        // `lib/rustlib/src`, and a rustup sysroot may lack the component.
        // Set `ANNEAL_TEST_REQUIRE_RUST_SRC=1` or `ANNEAL_CI_STRICT=1` to
        // fail closed instead of silently skipping.
        let env_truthy =
            |name: &str| std::env::var_os(name).is_some_and(|v| !v.is_empty() && v != "0");
        let required = env_truthy("ANNEAL_TEST_REQUIRE_RUST_SRC") || env_truthy("ANNEAL_CI_STRICT");
        assert!(
            !required,
            "the selected sysroot {} lacks the `rust-src` tree \
             (fail-closed under ANNEAL_TEST_REQUIRE_RUST_SRC / ANNEAL_CI_STRICT)",
            sysroot().display()
        );
        eprintln!("skipping: sysroot {} lacks the `rust-src` tree", sysroot().display());
        return;
    }
    // Stage `core` and the sibling trees it mounts through `#[path]` and
    // `include_str!` (`../../stdarch/...`, `../../portable-simd/...`) under
    // one declared `library/` root, unmodified.
    let directory = tempfile::tempdir().unwrap();
    let staged_library = directory.path().canonicalize().unwrap().join("library");
    let mut sources = Vec::new();
    for tree in ["core", "stdarch/crates/core_arch", "portable-simd/crates/core_simd"] {
        stage_tree(&library.join(tree), &staged_library.join(tree), &mut sources);
    }
    let output_dir = directory.path().join("output");
    let mut command = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"));
    command
        .current_dir(directory.path())
        .arg("capture")
        .arg("--crate-root")
        .arg(staged_library.join("core/src/lib.rs"))
        .args([
            "--crate-name=core",
            "--edition=2024",
            "--target=x86_64-unknown-linux-gnu",
            "--stdlib-crate=core",
            "--select=str::validations::utf8_is_cont_byte",
            "--select=str::validations::utf8_first_byte",
        ])
        .arg("--out-dir")
        .arg(&output_dir)
        .arg("--sysroot")
        .arg(sysroot());
    for source in &sources {
        command.arg("--source-file").arg(source);
    }
    let output = command.output().unwrap();
    assert!(output.status.success(), "{output:?}");

    let captured = manifest(&output_dir);
    assert_eq!(captured["configuration"]["stdlib_crate"], "core");
    let selected: Vec<&str> = captured["selected"]
        .as_array()
        .unwrap()
        .iter()
        .map(|body| body["path"].as_str().unwrap())
        .collect();
    assert_eq!(
        selected,
        ["str::validations::utf8_first_byte", "str::validations::utf8_is_cont_byte"]
    );
    // Every read is a staged file under `library/`, and reads cross into the
    // sibling `stdarch` tree through `core`'s own relative `#[path]`s.
    let reads = captured["source_files"].as_array().unwrap();
    for read in reads {
        let path = Path::new(read["path"].as_str().unwrap());
        assert!(path.starts_with(&staged_library), "{path:?}");
    }
    assert!(
        reads.iter().any(|read| {
            Path::new(read["path"].as_str().unwrap())
                .starts_with(staged_library.join("stdarch/crates/core_arch"))
        }),
        "no stdarch read"
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(unix)]
    #[test]
    fn stage_tree_allows_diamond_sibling_symlinks() {
        use std::os::unix::fs::symlink;

        let shared = tempfile::tempdir().unwrap();
        std::fs::write(shared.path().join("leaf.rs"), "leaf").unwrap();
        let tree = tempfile::tempdir().unwrap();
        symlink(shared.path(), tree.path().join("a")).unwrap();
        symlink(shared.path(), tree.path().join("b")).unwrap();

        let out = tempfile::tempdir().unwrap();
        let to = out.path().join("staged");
        let mut staged = Vec::new();
        stage_tree(tree.path(), &to, &mut staged);
        assert_eq!(staged, [to.join("a/leaf.rs"), to.join("b/leaf.rs")]);
        for path in &staged {
            assert!(std::fs::symlink_metadata(path).unwrap().is_file(), "{path:?}");
            assert_eq!(std::fs::read_to_string(path).unwrap(), "leaf");
        }
    }

    #[test]
    fn stage_tree_sorts_entries_and_creates_empty_subdirectories() {
        let tree = tempfile::tempdir().unwrap();
        for name in ["z.rs", "a.rs", "m.rs"] {
            std::fs::write(tree.path().join(name), name).unwrap();
        }
        std::fs::create_dir(tree.path().join("empty_dir")).unwrap();

        let out = tempfile::tempdir().unwrap();
        let to = out.path().join("staged");
        let mut staged = Vec::new();
        stage_tree(tree.path(), &to, &mut staged);
        assert_eq!(staged, [to.join("a.rs"), to.join("m.rs"), to.join("z.rs")]);
        assert!(std::fs::symlink_metadata(to.join("empty_dir")).unwrap().is_dir());
    }

    #[cfg(unix)]
    #[test]
    #[should_panic(expected = "cannot stage")]
    fn stage_tree_refuses_dangling_symlink() {
        let tree = tempfile::tempdir().unwrap();
        std::os::unix::fs::symlink(tree.path().join("missing"), tree.path().join("dangling"))
            .unwrap();
        let out = tempfile::tempdir().unwrap();
        stage_tree(tree.path(), &out.path().join("staged"), &mut Vec::new());
    }

    #[cfg(unix)]
    #[test]
    #[should_panic(expected = "cannot stage special file")]
    fn stage_tree_refuses_unix_socket() {
        let tree = tempfile::Builder::new().prefix("as").tempdir().unwrap();
        let _sock = std::os::unix::net::UnixListener::bind(tree.path().join("sock")).unwrap();
        let out = tempfile::tempdir().unwrap();
        stage_tree(tree.path(), &out.path().join("staged"), &mut Vec::new());
    }
}
