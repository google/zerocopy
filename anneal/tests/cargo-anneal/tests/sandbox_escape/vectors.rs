// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Root integration test verifying Tier 1 and Tier 2 sandbox escape vectors.

use super::*;

pub(super) fn sandbox_escape_vectors_blocked_in_tier1_and_tier2() {
    if let Ok(tier) = env::var(PROBE_ENV) {
        let ro_file = PathBuf::from(env::var("ANNEAL_PROBE_RO").unwrap());
        let canary = PathBuf::from(env::var("ANNEAL_PROBE_CANARY").unwrap());
        let leaked_fd: i32 = env::var("ANNEAL_PROBE_FD").unwrap().parse().unwrap();
        let tmp_dir = PathBuf::from(env::var("ANNEAL_PROBE_TMP").unwrap());
        run_child_escape_probe(&tier, &ro_file, &canary, leaked_fd, &tmp_dir);
        return;
    }

    let exe = fs::canonicalize(env::current_exe().unwrap()).unwrap();
    let exe_dir = exe.parent().unwrap().to_path_buf();
    let base_dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(base_dir.path()).unwrap();

    let canary = base.join("host_canary.txt");
    fs::write(&canary, b"secret-host-data\n").unwrap();

    let in_dir = base.join("in");
    let out_dir = base.join("out");
    let tmp_dir = base.join("tmp");
    create_dir_mode(&in_dir, 0o700).unwrap();
    create_dir_mode(&out_dir, 0o700).unwrap();
    create_dir_mode(&tmp_dir, 0o700).unwrap();

    let ro_file = in_dir.join("ro.txt");
    fs::write(&ro_file, b"ro-sentinel\n").unwrap();
    set_mode(&ro_file, 0o444).unwrap();
    set_mode(&in_dir, 0o500).unwrap();

    // Open a file descriptor WITHOUT `O_CLOEXEC` to verify `close_range`.
    let c_canary = CString::new(canary.as_os_str().as_bytes()).unwrap();
    // SAFETY: `c_canary` is a valid NUL-terminated path.
    let leaked_fd = unsafe { libc::open(c_canary.as_ptr(), libc::O_RDONLY) };
    assert!(leaked_fd >= 3, "expected fd >= 3, got {leaked_fd}");

    let runtimes: Vec<(&str, SandboxRuntime)> = vec![
        (
            "tier1",
            force_tier1_runtime(&exe, &exe_dir).expect("Tier 1 bwrap runtime"),
        ),
        (
            "tier2",
            force_tier2_runtime(&exe, &exe_dir).expect("Tier 2 landlock+seccomp runtime"),
        ),
    ];

    for (tier, runtime) in runtimes {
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
        let mapper = PathMapper::new(&runtime, &ro_mounts, &rw_out, &rw_tmp);

        let mut extra_env = BTreeMap::new();
        extra_env.insert(PROBE_ENV.to_string(), tier.to_string());
        extra_env.insert(
            "ANNEAL_PROBE_RO".to_string(),
            mapper.map_str(&ro_file).unwrap(),
        );
        extra_env.insert(
            "ANNEAL_PROBE_CANARY".to_string(),
            canary.to_string_lossy().into_owned(),
        );
        extra_env.insert("ANNEAL_PROBE_FD".to_string(), leaked_fd.to_string());
        extra_env.insert(
            "ANNEAL_PROBE_TMP".to_string(),
            mapper.map_str(&tmp_dir).unwrap(),
        );

        let policy = SandboxPolicy {
            exec_bin: exe.clone(),
            args: vec![
                "--exact".to_string(),
                "sandbox_escape_vectors_blocked_in_tier1_and_tier2".to_string(),
                "--nocapture".to_string(),
            ],
            ro_mounts,
            rw_out,
            rw_tmp,
            child_cwd: None,
            extra_env,
            timeout: Duration::from_secs(30),
        };
        let out = runtime.execute(&policy).expect("sandbox execute");
        assert!(
            out.status.success(),
            "{tier} escape probe failed (exit {:?}):\nstdout:\n{}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
        // Confirm RO file bytes were never truncated.
        assert_eq!(fs::read(&ro_file).unwrap(), b"ro-sentinel\n");
    }

    // SAFETY: closing our owned leaked_fd test descriptor.
    unsafe { libc::close(leaked_fd) };
    make_tree_writable(&base);
}
fn vec_child(exact: &str) -> bool {
    let Ok(mode) = env::var("ANNEAL_VEC_MODE") else {
        return false;
    };
    if mode == "fail" {
        println!("vec-stdout-bytes");
        eprintln!("vec-stderr-sentinel");
        std::process::exit(17);
    }
    if mode == "sink" {
        println!("sink-payload-line");
        return true;
    }
    assert!(
        env::var_os("CARGO").is_none() && env::var_os("CARGO_MANIFEST_DIR").is_none(),
        "{exact}"
    );
    assert_eq!(env::var("PATH").as_deref(), Ok("/usr/bin:/bin"));
    let tmp = env::var("TMPDIR").unwrap();
    assert_eq!(env::var("HOME").as_deref(), Ok(tmp.as_str()));
    assert_eq!(env::var("ANNEAL_VEC_TMP").as_deref(), Ok(tmp.as_str()));
    let exp_cwd = PathBuf::from(env::var("ANNEAL_VEC_CWD").unwrap());
    assert_eq!(
        fs::canonicalize(env::current_dir().unwrap()).unwrap(),
        fs::canonicalize(exp_cwd).unwrap()
    );
    if mode == "check" {
        assert_eq!(env::var("ANNEAL_VEC_EXTRA").as_deref(), Ok("vec-secret-ok"));
        let out_dir = PathBuf::from(env::var("ANNEAL_VEC_OUT").unwrap());
        fs::write(out_dir.join("written.txt"), b"persisted-rw-bytes\n").unwrap();
        let ro_f = PathBuf::from(env::var("ANNEAL_VEC_RO").unwrap());
        for t in [ro_f.clone(), ro_f.with_file_name("blocked.txt")] {
            let e = fs::write(&t, b"clobber").unwrap_err();
            assert!(
                matches!(e.raw_os_error(), Some(libc::EROFS | libc::EACCES)),
                "{}: {e:?}",
                t.display()
            );
        }
    }
    true
}

#[test]
fn tier1_and_tier2_env_scrubbing_cwd_mounts_mapper_and_exit_fidelity() {
    let exact = "vectors::tier1_and_tier2_env_scrubbing_cwd_mounts_mapper_and_exit_fidelity";
    if vec_child(exact) {
        return;
    }
    let exe = fs::canonicalize(env::current_exe().unwrap()).unwrap();
    let exe_dir = exe.parent().unwrap();
    let d = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(d.path()).unwrap();
    let (in_d, out_d, tmp_d, ext_d) =
        (base.join("in"), base.join("out"), base.join("tmp"), base.join("outside"));
    for p in [&in_d, &out_d, &tmp_d, &ext_d] {
        create_dir_mode(p, 0o700).unwrap();
    }
    let ro_f = in_d.join("ro.txt");
    fs::write(&ro_f, b"ro\n").unwrap();
    let sym = ext_d.join("to_ro");
    std::os::unix::fs::symlink(&ro_f, &sym).unwrap();
    set_mode(&ro_f, 0o600).unwrap();
    set_mode(&in_d, 0o700).unwrap();

    for (tier, mut rt) in [
        ("tier1", force_tier1_runtime(&exe, exe_dir).expect("Tier 1 bwrap runtime")),
        ("tier2", force_tier2_runtime(&exe, exe_dir).expect("Tier 2 landlock+seccomp runtime")),
    ] {
        let ro_m = MountSpec { host: in_d.clone(), child: "/work/in".into() };
        let rw_out = MountSpec { host: out_d.clone(), child: "/work/out".into() };
        let rw_tmp = MountSpec { host: tmp_d.clone(), child: "/work/tmp".into() };
        let m = PathMapper::new(&rt, std::slice::from_ref(&ro_m), &rw_out, &rw_tmp);
        let exp_ro = if tier == "tier1" { PathBuf::from("/work/in/ro.txt") } else { ro_f.clone() };
        assert_eq!(m.map_path(&sym).unwrap(), exp_ro, "{tier}");
        assert!(m.map_path(&in_d.join("../outside")).is_err(), "{tier}");
        assert!(m.map_path(&ext_d).unwrap_err().message.contains("outside all mounted"), "{tier}");

        let mk_p = |cwd: Option<MountSpec>, extra_env: BTreeMap<String, String>| SandboxPolicy {
            exec_bin: exe.clone(),
            args: vec!["--exact".into(), exact.into(), "--nocapture".into()],
            ro_mounts: vec![ro_m.clone()],
            rw_out: rw_out.clone(),
            rw_tmp: rw_tmp.clone(),
            child_cwd: cwd,
            extra_env,
            timeout: Duration::from_secs(30),
        };
        let mk_env = |mode: &str, cwd: &Path| {
            BTreeMap::from([
                ("ANNEAL_VEC_MODE".into(), mode.into()),
                ("ANNEAL_VEC_EXTRA".into(), "vec-secret-ok".into()),
                ("ANNEAL_VEC_RO".into(), m.map_str(&ro_f).unwrap()),
                ("ANNEAL_VEC_OUT".into(), m.map_str(&out_d).unwrap()),
                ("ANNEAL_VEC_TMP".into(), m.map_str(&tmp_d).unwrap()),
                ("ANNEAL_VEC_CWD".into(), m.map_str(cwd).unwrap()),
            ])
        };
        let mut bad_env = mk_env("check", &out_d);
        bad_env.insert("LD_PRELOAD".into(), "/work/out/evil.so".into());
        assert!(
            rt.execute(&mk_p(None, bad_env)).unwrap_err().message.contains("LD_PRELOAD"),
            "{tier}"
        );

        let ok_p = mk_p(Some(rw_out.clone()), mk_env("check", &out_d));
        assert!(rt.execute(&ok_p).unwrap().status.success(), "{tier}");
        assert_eq!(fs::read(out_d.join("written.txt")).unwrap(), b"persisted-rw-bytes\n", "{tier}");
        fs::remove_file(out_d.join("written.txt")).unwrap();

        let def_p = mk_p(None, mk_env("cwd", &tmp_d));
        assert!(rt.execute(&def_p).unwrap().status.success(), "{tier}");

        let fail_res = rt.execute(&mk_p(Some(rw_out.clone()), mk_env("fail", &out_d))).unwrap();
        assert_eq!(fail_res.status.code(), Some(17), "{tier}");
        assert!(String::from_utf8_lossy(&fail_res.stderr).contains("vec-stderr-sentinel"));
        assert!(String::from_utf8_lossy(&fail_res.stdout).contains("vec-stdout-bytes"));

        let (sink_ok, sink_ov) = (base.join(format!("{tier}.ok")), base.join(format!("{tier}.ov")));
        let sink_p = mk_p(None, mk_env("sink", &tmp_d));
        assert!(rt.execute_stdout_to_file(&sink_p, &sink_ok, 8192).unwrap().status.success());
        assert!(fs::read_to_string(&sink_ok).unwrap().contains("sink-payload-line"));
        let err = rt.execute_stdout_to_file(&sink_p, &sink_ov, 4).unwrap_err();
        assert!(err.message.contains("exceeded cap") && !sink_ov.exists(), "{tier}: {err}");

        if tier == "tier1" {
            rt.bwrap_disable_userns = false;
            assert!(rt.execute(&ok_p).unwrap_err().message.contains("--disable-userns"));
        }
    }
    make_tree_writable(&base);
}
