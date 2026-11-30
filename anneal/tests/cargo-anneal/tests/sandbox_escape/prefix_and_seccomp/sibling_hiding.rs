// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Section 3: custom-prefix Tier 1/Tier 2 compile check and prefix-sibling
//! file hiding.

use std::os::unix::fs::symlink;

use super::*;

/// Checks section 3: a valid symlinked custom prefix selects Tier 1
/// bwrap, compiles a clean module, and hides `sibling_secret.txt` in both
/// tiers.
pub(super) fn assert_prefix_siblings_hidden(
    lean: &Path,
    real_prefix: &Path,
    stage: &Path,
    sym_base: &Path,
) {
    // 3. Even inside a valid custom unpinned prefix, sibling files outside
    //    `lib/` and `exec_lean` (`<custom_prefix>/sibling_secret.txt`) are
    //    never mounted into either Tier 1 (`bwrap`) or Tier 2 (`Landlock`).
    let custom_prefix = sym_base.join("custom-prefix");
    fs::create_dir_all(custom_prefix.join("bin")).unwrap();
    symlink(lean, custom_prefix.join("bin/lean")).unwrap();
    symlink(real_prefix.join("lib"), custom_prefix.join("lib")).unwrap();
    let sibling_secret = custom_prefix.join("sibling_secret.txt");
    fs::write(&sibling_secret, b"prefix-sibling-secret-payload\n").unwrap();

    // Verify `SandboxRuntime::probe` selects Tier 1 `LinuxBwrap` on the
    // symlinked custom prefix (never silently degrading to Tier 2 due to
    // `DT_RUNPATH` or `findSysroot` failure) and compiles a clean
    // `import Init.Prelude` module via `-R` in both tiers.
    let probed_custom =
        SandboxRuntime::probe(SandboxMode::RequireBwrap, lean, &custom_prefix, stage).unwrap();
    assert_eq!(probed_custom.backend, ActiveSandbox::LinuxBwrap);

    for (label, runtime) in [
        ("tier1", probed_custom),
        ("tier2", force_tier2_runtime(lean, &custom_prefix).unwrap()),
    ] {
        let ok_dir = sym_base.join(format!("{label}-custom-ok"));
        let ok_in = ok_dir.join("in");
        let ok_out = ok_dir.join("out");
        let ok_tmp = ok_dir.join("tmp");
        create_dir_mode(&ok_in, 0o700).unwrap();
        create_dir_mode(&ok_out, 0o700).unwrap();
        create_dir_mode(&ok_tmp, 0o700).unwrap();
        let ok_src = ok_in.join("CustomOk.lean");
        fs::write(&ok_src, b"import Init.Prelude\ndef customOk : Nat := 7\n").unwrap();
        set_mode(&ok_src, 0o444).unwrap();
        set_mode(&ok_in, 0o500).unwrap();
        let ok_ro = vec![MountSpec {
            host: ok_in.clone(),
            child: PathBuf::from("/work/in"),
        }];
        let ok_rw_out = MountSpec {
            host: ok_out.clone(),
            child: PathBuf::from("/work/out"),
        };
        let ok_rw_tmp = MountSpec {
            host: ok_tmp.clone(),
            child: PathBuf::from("/work/tmp"),
        };
        let ok_mapper = PathMapper::new(&runtime, &ok_ro, &ok_rw_out, &ok_rw_tmp);
        let ok_policy = SandboxPolicy {
            exec_bin: lean.to_path_buf(),
            args: vec![
                "-j1".to_string(),
                "-M1024".to_string(),
                "-t0".to_string(),
                "-R".to_string(),
                ok_mapper.map_str(&ok_in).unwrap(),
                "-o".to_string(),
                ok_mapper.map_str(&ok_out.join("CustomOk.olean")).unwrap(),
                ok_mapper.map_str(&ok_src).unwrap(),
            ],
            ro_mounts: ok_ro,
            rw_out: ok_rw_out,
            rw_tmp: ok_rw_tmp,
            child_cwd: None,
            extra_env: BTreeMap::new(),
            timeout: Duration::from_secs(60),
        };
        let ok_res = runtime.execute(&ok_policy).unwrap();
        assert!(
            ok_res.status.success(),
            "{label} clean custom-prefix compile failed (exit {:?}):\n{}",
            ok_res.status.code(),
            String::from_utf8_lossy(&ok_res.stderr)
        );

        for probe_target in [
            sibling_secret.to_string_lossy().into_owned(),
            "/toolchain/sibling_secret.txt".to_string(),
        ] {
            let run_dir = sym_base.join(format!(
                "{label}-{}",
                probe_target.replace('/', "_")
            ));
            let in_dir = run_dir.join("in");
            let out_dir = run_dir.join("out");
            let tmp_dir = run_dir.join("tmp");
            create_dir_mode(&in_dir, 0o700).unwrap();
            create_dir_mode(&out_dir, 0o700).unwrap();
            create_dir_mode(&tmp_dir, 0o700).unwrap();

            let src = in_dir.join("LeakSibling.lean");
            let code = format!(
                "import Init.System.IO\n\
                 #eval show IO Unit from do\n\
                   let s ← IO.FS.readFile \"{probe_target}\"\n\
                   IO.println s\n"
            );
            fs::write(&src, code).unwrap();
            set_mode(&src, 0o444).unwrap();
            set_mode(&in_dir, 0o500).unwrap();

            let ro = vec![MountSpec {
                host: in_dir.clone(),
                child: PathBuf::from("/work/in"),
            }];
            let rw_out = MountSpec {
                host: out_dir.clone(),
                child: PathBuf::from("/work/out"),
            };
            let rw_tmp = MountSpec {
                host: tmp_dir.clone(),
                child: PathBuf::from("/work/tmp"),
            };
            let mapper = PathMapper::new(&runtime, &ro, &rw_out, &rw_tmp);
            let policy = SandboxPolicy {
                exec_bin: lean.to_path_buf(),
                args: vec![
                    "-j1".to_string(),
                    "-M1024".to_string(),
                    "-t0".to_string(),
                    "-R".to_string(),
                    mapper.map_str(&in_dir).unwrap(),
                    "-o".to_string(),
                    mapper.map_str(&out_dir.join("LeakSibling.olean")).unwrap(),
                    mapper.map_str(&src).unwrap(),
                ],
                ro_mounts: ro,
                rw_out,
                rw_tmp,
                child_cwd: None,
                extra_env: BTreeMap::new(),
                timeout: Duration::from_secs(60),
            };
            let out = runtime.execute(&policy).unwrap();
            assert!(
                !out.status.success(),
                "{label} reading {probe_target} must fail inside sandbox"
            );
            let combined = format!(
                "{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            assert!(
                !combined.contains("prefix-sibling-secret-payload"),
                "{label} leaked sibling secret via {probe_target}: {combined}"
            );
        }
    }
}

#[test]
fn rejects_bad_toolchain_lib_trees_and_hides_custom_prefix_siblings() {
    let (lean, dir) = (fs::canonicalize(installed_lean()).unwrap(), tempfile::tempdir().unwrap());
    let (real_prefix, root) = (lean_prefix(&lean).unwrap(), fs::canonicalize(dir.path()).unwrap());
    let (stage, outside) = (root.join("stage"), root.join("outside.txt"));
    fs::create_dir_all(stage.join("nested-prefix")).unwrap();
    fs::write(&outside, b"outside-symlink-payload\n").unwrap();
    let chk = |pfx: &Path, needle: &str| {
        let e = SandboxRuntime::probe(SandboxMode::RequireBwrap, &lean, pfx, &stage).unwrap_err();
        assert_eq!((e.code, e.phase.as_str()), (2, "sandbox"), "{e}");
        assert!(e.message.contains(needle), "{e} (expected {needle:?})");
    };
    chk(&stage.join("nested-prefix"), "overlapping staging directory");
    let cases = [
        (0u8, "", "missing valid lean/"),
        (1, "lib/lean/Init/", "missing Init.olean"),
        (2, "lib/.hidden", "hidden entry .hidden"),
        (2, "lib/libnotes.txt", "unexpected file libnotes.txt"),
        (2, "lib/extra/", "unexpected subdirectory extra"),
        (2, "@lib/libevil.so", "refusing escaping symlink"),
        (2, "@lib/clang/sub/bad", "refusing escaping symlink"),
        (3, "lib/lean/.hidden", "hidden entry .hidden"),
        (3, "lib/lean/lowercase/", "unexpected directory lowercase"),
        (3, "lib/lean/Init/bad.txt", "unexpected file bad.txt"),
        (3, "@lib/lean/Init/leak.olean", "refusing escaping symlink"),
    ];
    for (i, (kind, spec, needle)) in cases.into_iter().enumerate() {
        let pfx = root.join(format!("c{i}"));
        fs::create_dir_all(pfx.join(if kind == 1 { "lib/lean" } else { "lib" })).unwrap();
        if kind == 2 {
            symlink(real_prefix.join("lib/lean"), pfx.join("lib/lean")).unwrap();
        } else if kind == 3 {
            fs::create_dir_all(pfx.join("lib/lean/Init")).unwrap();
            fs::write(pfx.join("lib/lean/Init.olean"), b"olean").unwrap();
        }
        if !spec.is_empty() {
            let target = pfx.join(spec.trim_start_matches('@'));
            fs::create_dir_all(target.parent().unwrap()).unwrap();
            if spec.starts_with('@') {
                symlink(&outside, &target).unwrap();
            } else if spec.ends_with('/') {
                fs::create_dir_all(&target).unwrap();
            } else {
                fs::write(&target, b"x").unwrap();
            }
        }
        chk(&pfx, needle);
    }
    let pfx = root.join("custom-pfx");
    [pfx.join("bin"), pfx.join("lib")].iter().for_each(|d| create_dir_mode(d, 0o700).unwrap());
    symlink(&lean, pfx.join("bin/lean")).unwrap();
    fs::write(pfx.join("bin/sibling_tool"), b"bin-tool-payload\n").unwrap();
    symlink(&outside, pfx.join("sibling_link")).unwrap();
    symlink(real_prefix.join("lib/lean"), pfx.join("lib/lean")).unwrap();
    let t1 = SandboxRuntime::probe(SandboxMode::RequireBwrap, &lean, &pfx, &stage).unwrap();
    let t2 = force_tier2_runtime(&lean, &pfx).unwrap();
    let code = format!(
        "import Init.System.IO\ndef chk (t : String) (a : IO α) : IO Unit := do\n  try let _ ← a; IO.println (t ++ \":leaked\") catch _ => IO.print (t ++ \",\")\n#eval show IO Unit from do\n  chk \"BH\" (IO.FS.readFile \"{p}/bin/sibling_tool\")\n  chk \"BC\" (IO.FS.readFile \"/toolchain/bin/sibling_tool\")\n  chk \"SH\" (IO.FS.readFile \"{p}/sibling_link\")\n  chk \"SC\" (IO.FS.readFile \"/toolchain/sibling_link\")\n  chk \"RC\" (IO.FS.writeFile \"/toolchain/lib/pwned.txt\" \"x\")\n  chk \"RH\" (IO.FS.writeFile \"{p}/lib/pwned.txt\" \"x\")\n  IO.println \"DONE\"\n",
        p = pfx.display()
    );
    for (lbl, rt) in [("t1", t1), ("t2", t2)] {
        let run = root.join(lbl);
        let (in_d, out_d, tmp_d) = (run.join("in"), run.join("out"), run.join("tmp"));
        [&in_d, &out_d, &tmp_d].iter().for_each(|d| create_dir_mode(d, 0o700).unwrap());
        let src = in_d.join("Probe.lean");
        fs::write(&src, &code).unwrap();
        let ro = vec![MountSpec { host: in_d.clone(), child: PathBuf::from("/work/in") }];
        let rw_out = MountSpec { host: out_d.clone(), child: PathBuf::from("/work/out") };
        let rw_tmp = MountSpec { host: tmp_d.clone(), child: PathBuf::from("/work/tmp") };
        let map = PathMapper::new(&rt, &ro, &rw_out, &rw_tmp);
        let ms = |p: &Path| map.map_str(p).unwrap();
        let mut args: Vec<String> = ["-j1", "-M1024", "-t0", "-R"].map(Into::into).into();
        args.extend([ms(&in_d), "-o".into(), ms(&out_d.join("Probe.olean")), ms(&src)]);
        let out = rt
            .execute(&SandboxPolicy {
                exec_bin: lean.clone(),
                args,
                ro_mounts: ro,
                rw_out,
                rw_tmp,
                child_cwd: None,
                extra_env: BTreeMap::new(),
                timeout: Duration::from_secs(60),
            })
            .unwrap();
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(out.status.success(), "{lbl}: {}", String::from_utf8_lossy(&out.stderr));
        assert!(text.contains("BH,BC,SH,SC,RC,RH,DONE"), "{lbl}:\n{text}");
        assert!(!pfx.join("lib/pwned.txt").exists(), "{lbl}: wrote lib/pwned.txt");
    }
}
