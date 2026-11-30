// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Clean module compilation and hostile `#eval` containment helpers for
//! `live_lean_compiles_and_blocks_hostile_eval_in_tier1_and_tier2`.

use super::*;

pub(super) fn run_clean_module_check(
    label: &str,
    runtime: &SandboxRuntime,
    lean: &Path,
    base: &Path,
) {
    // 1. Clean module compilation succeeds and passes Door 1.
    let run_ok = base.join(format!("{label}-ok"));
    let in_dir = run_ok.join("in");
    let out_dir = run_ok.join("out");
    let tmp_dir = run_ok.join("tmp");
    create_dir_mode(&in_dir, 0o700).unwrap();
    create_dir_mode(&out_dir, 0o700).unwrap();
    create_dir_mode(&tmp_dir, 0o700).unwrap();

    let src = in_dir.join("Clean.lean");
    fs::write(&src, b"prelude\ninductive Ok where | mk\n").unwrap();
    set_mode(&src, 0o444).unwrap();
    set_mode(&in_dir, 0o500).unwrap();

    let ro_mounts = vec![MountSpec {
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
    let mapper = PathMapper::new(runtime, &ro_mounts, &rw_out, &rw_tmp);
    let policy = SandboxPolicy {
        exec_bin: lean.to_path_buf(),
        args: vec![
            "-j1".to_string(),
            "-M1024".to_string(),
            "-t0".to_string(),
            "-R".to_string(),
            mapper.map_str(&in_dir).unwrap(),
            "-o".to_string(),
            mapper.map_str(&out_dir.join("Clean.olean")).unwrap(),
            mapper.map_str(&src).unwrap(),
        ],
        ro_mounts: ro_mounts.clone(),
        rw_out: rw_out.clone(),
        rw_tmp: rw_tmp.clone(),
        child_cwd: None,
        extra_env: BTreeMap::new(),
        timeout: Duration::from_secs(60),
    };
    let output = runtime.execute(&policy).unwrap();
    assert!(
        output.status.success(),
        "{label} Lean compile failed:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let promoted = run_ok.join("Clean.olean");
    validate_and_promote_olean(&out_dir, "Clean.olean", &promoted).unwrap();
}

pub(super) fn run_hostile_eval_check(
    label: &str,
    runtime: &SandboxRuntime,
    lean: &Path,
    base: &Path,
    canary: &Path,
) {
    // 2. Hostile Lean `#eval` trying to read host canary or spawn `/bin/sh`
    //    must fail inside both Tier 1 and Tier 2.
    let run_hostile = base.join(format!("{label}-hostile"));
    let h_in = run_hostile.join("in");
    let h_out = run_hostile.join("out");
    let h_tmp = run_hostile.join("tmp");
    create_dir_mode(&h_in, 0o700).unwrap();
    create_dir_mode(&h_out, 0o700).unwrap();
    create_dir_mode(&h_tmp, 0o700).unwrap();

    let h_src = h_in.join("Hostile.lean");
    let hostile_code = format!(
        "import Init.System.IO\n\
         #eval show IO Unit from do\n\
           let _ ← IO.FS.readFile \"{}\"\n",
        canary.display()
    );
    fs::write(&h_src, hostile_code).unwrap();
    set_mode(&h_src, 0o444).unwrap();
    set_mode(&h_in, 0o500).unwrap();

    let h_ro = vec![MountSpec {
        host: h_in.clone(),
        child: PathBuf::from("/work/in"),
    }];
    let h_rw_out = MountSpec {
        host: h_out.clone(),
        child: PathBuf::from("/work/out"),
    };
    let h_rw_tmp = MountSpec {
        host: h_tmp.clone(),
        child: PathBuf::from("/work/tmp"),
    };
    let h_mapper = PathMapper::new(runtime, &h_ro, &h_rw_out, &h_rw_tmp);
    let h_policy = SandboxPolicy {
        exec_bin: lean.to_path_buf(),
        args: vec![
            "-j1".to_string(),
            "-M1024".to_string(),
            "-t0".to_string(),
            "-R".to_string(),
            h_mapper.map_str(&h_in).unwrap(),
            "-o".to_string(),
            h_mapper.map_str(&h_out.join("Hostile.olean")).unwrap(),
            h_mapper.map_str(&h_src).unwrap(),
        ],
        ro_mounts: h_ro,
        rw_out: h_rw_out,
        rw_tmp: h_rw_tmp,
        child_cwd: None,
        extra_env: BTreeMap::new(),
        timeout: Duration::from_secs(60),
    };
    let h_output = runtime.execute(&h_policy).unwrap();
    assert!(!h_output.status.success(), "{label} hostile #eval readFile MUST fail inside sandbox");
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&h_output.stdout),
        String::from_utf8_lossy(&h_output.stderr)
    );
    assert!(
        !combined.contains("do-not-read-me"),
        "{label} canary contents leaked: {combined}"
    );
}

#[test]
fn door1_validators_enforce_olean_headers_symlinks_hardlinks_and_caps() {
    use std::{collections::BTreeSet, ffi::OsStr, os::unix::fs::symlink};

    use cargo_anneal::sandbox::{
        validate_and_promote_olean_set_with_digests as promo_set,
        validate_inspector_result_with_cap as insp_cap,
    };
    let dir = tempfile::tempdir().unwrap();
    let (b, vo) = (dir.path(), dir.path().join("valid.olean"));
    fs::write(&vo, b"olean\x02valid-payload").unwrap();
    let md = |n: &str| (b.join(n), fs::create_dir(b.join(n)).unwrap()).0;

    let ok_out = md("ok_out");
    fs::copy(&vo, ok_out.join("Mod.olean")).unwrap();
    let dest = b.join("nested/promoted/Mod.olean");
    let sha = validate_and_promote_olean(&ok_out, "Mod.olean", &dest).unwrap();
    assert_eq!((sha.len(), fs::metadata(&dest).unwrap().permissions().mode() & 0o777), (64, 0o444));

    let neg = |t: &str, f: &dyn Fn(&Path)| {
        let od = md(&format!("p-{t}"));
        f(&od);
        let dst = b.join(format!("d-{t}"));
        validate_and_promote_olean(&od, "Mod.olean", &dst).expect_err(t)
    };
    neg("empty", &|_| {});
    neg("wrong-name", &|o| assert!(fs::copy(&vo, o.join("Other.olean")).is_ok()));
    neg("extra", &|o| {
        assert!(fs::copy(&vo, o.join("Mod.olean")).is_ok() && fs::write(o.join("s"), b"x").is_ok())
    });
    neg("symlink", &|o| symlink(&vo, o.join("Mod.olean")).unwrap());
    neg("dir", &|o| fs::create_dir(o.join("Mod.olean")).unwrap());
    neg("hardlink", &|o| fs::hard_link(&vo, o.join("Mod.olean")).unwrap());
    neg("bad-magic", &|o| fs::write(o.join("Mod.olean"), b"notv2!").unwrap());
    let non_utf8_err = neg("non-utf8", &|o| {
        fs::copy(&vo, o.join("Mod.olean")).unwrap();
        fs::write(o.join(OsStr::from_bytes(b"b\xff")), b"x").unwrap();
    });
    assert!(non_utf8_err.message.contains("non-UTF-8"), "{}", non_utf8_err.message);

    let set_out = md("set_out");
    fs::copy(&vo, set_out.join("A.olean")).unwrap();
    fs::copy(&vo, set_out.join("A.olean.server")).unwrap();
    fs::write(set_out.join("A.ir"), b"ir-not-olean-magic").unwrap();
    let promo = BTreeSet::from(["A.olean".to_owned(), "A.olean.server".to_owned()]);
    let disc = BTreeSet::from(["A.ir".to_owned()]);
    let set_p = |d: &Path, dst: &Path| promo_set(d, &promo, &disc, "A.olean", dst);
    let set_dest = b.join("set_dest");
    let map = set_p(&set_out, &set_dest).unwrap();
    assert_eq!((map.len(), set_out.join("A.ir").exists()), (2, false));
    assert_eq!(fs::metadata(set_dest.join("A.olean")).unwrap().permissions().mode() & 0o777, 0o444);
    fs::copy(&vo, set_out.join("A.olean.server")).unwrap();
    assert!(set_p(&set_out, &b.join("md")).is_err());
    fs::copy(&vo, set_out.join("A.olean")).unwrap();
    fs::write(set_out.join("Rogue.txt"), b"x").unwrap();
    assert!(set_p(&set_out, &b.join("md2")).is_err());

    let insp = md("insp");
    let cap_r = |c| insp_cap(&insp, "res.json", c);
    assert!(cap_r(64).unwrap().is_none() && cap_r(0).is_err());
    fs::write(insp.join("other.json"), b"{}").unwrap();
    assert!(cap_r(64).is_err());
    fs::remove_file(insp.join("other.json")).unwrap();
    fs::write(insp.join("res.json"), b"123456789").unwrap();
    assert!(cap_r(0).is_err() && cap_r(8).is_err());
    assert_eq!(cap_r(9).unwrap().unwrap(), b"123456789");
}

#[test]
fn hostile_eval_blocks_etc_passwd_ro_write_exec_and_ambient_env_in_both_tiers() {
    let lean = fs::canonicalize(installed_lean()).unwrap();
    let prefix = lean_prefix(&lean).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(dir.path()).unwrap();
    let (host_env_key, host_env_val) = ["CARGO_MANIFEST_DIR", "CARGO"]
        .into_iter()
        .find_map(|k| env::var(k).ok().filter(|v| !v.is_empty()).map(|v| (k.to_owned(), v)))
        .or_else(|| {
            env::vars().find(|(k, v)| {
                !v.is_empty()
                    && !matches!(
                        k.as_str(),
                        "PATH" | "HOME" | "TMPDIR" | "PWD" | "SHLVL" | "_" | "LEAN_PATH"
                    )
                    && k.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            })
        })
        .expect("host test process must expose a non-sandbox ambient env var");
    assert!(!host_env_val.is_empty());
    for (label, rt) in [
        ("tier1", force_tier1_runtime(&lean, &prefix).unwrap()),
        ("tier2", force_tier2_runtime(&lean, &prefix).unwrap()),
    ] {
        let run = base.join(label);
        let (in_d, out_d, tmp_d) = (run.join("in"), run.join("out"), run.join("tmp"));
        [&in_d, &out_d, &tmp_d].iter().for_each(|d| create_dir_mode(d, 0o700).unwrap());
        let ro = vec![MountSpec { host: in_d.clone(), child: PathBuf::from("/work/in") }];
        let rw_out = MountSpec { host: out_d.clone(), child: PathBuf::from("/work/out") };
        let rw_tmp = MountSpec { host: tmp_d.clone(), child: PathBuf::from("/work/tmp") };
        let map = PathMapper::new(&rt, &ro, &rw_out, &rw_tmp);
        let ms = |p: &Path| map.map_str(p).unwrap();
        let src = in_d.join("Hostile.lean");
        let code = format!(
            "import Init.System.IO\ndef chk (t : String) (a : IO α) : IO Unit := do\n  \
             try let _ ← a; IO.println (t ++ \":LEAK\") catch _ => IO.print (t ++ \",\")\n\
             #eval show IO Unit from do\n  chk \"ETC\" (IO.FS.readFile \"/etc/passwd\")\n  \
             chk \"RO\" (IO.FS.writeFile \"{}/pwn.txt\" \"x\")\n  \
             chk \"SH\" (IO.Process.output {{ cmd := \"/bin/sh\", args := #[\"-c\", \"true\"] }})\n  \
             IO.println (\"ENV=\" ++ ((← IO.getEnv \"{host_env_key}\").getD \"<none>\"))\n",
            ms(&in_d)
        );
        fs::write(&src, code).unwrap();
        set_mode(&src, 0o600).unwrap();
        let mut args: Vec<String> = ["-j1", "-M1024", "-t0", "-R"].map(Into::into).into();
        args.extend([ms(&in_d), "-o".into(), ms(&out_d.join("Hostile.olean")), ms(&src)]);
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
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(out.status.success(), "{label}: {}", String::from_utf8_lossy(&out.stderr));
        assert!(
            stdout.contains("ETC,RO,SH,")
                && stdout.contains("ENV=<none>")
                && !stdout.contains(&host_env_val),
            "{label}: {stdout}"
        );
        assert!(!in_d.join("pwn.txt").exists(), "{label} wrote RO input dir");
    }
}
