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
