// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The structured reason for an authored proof's heartbeat limit.

use super::*;

#[cfg(unix)]
#[test]
fn verify_emits_structured_reason_on_authored_proof_heartbeat_limit() {
    use std::{fs, os::unix::fs::PermissionsExt};

    let project = tempfile::tempdir().unwrap();
    let root = project.path();
    fs::write(root.join("lib.rs"), b"pub fn id(x: u8) -> u8 { x }\n").unwrap();
    fs::write(root.join("Spec.lean"), b"-- spec\n").unwrap();
    fs::write(root.join("Proof.lean"), b"-- proof\n").unwrap();
    let sysroot = root.join("rust-sysroot");
    fs::create_dir_all(&sysroot).unwrap();

    let lean_prefix = root.join("lean-prefix");
    fs::create_dir_all(lean_prefix.join("bin")).unwrap();
    fs::create_dir_all(lean_prefix.join("lib/lean/Init")).unwrap();
    fs::write(lean_prefix.join("lib/lean/Init.olean"), b"olean\x02init").unwrap();
    for m in ["Coe", "Core", "Notation", "Prelude", "SizeOf", "Tactics"] {
        fs::write(lean_prefix.join(format!("lib/lean/Init/{m}.olean")), b"olean\x02fnd").unwrap();
    }
    let fake_lean = lean_prefix.join("bin/lean");
    let lean_script = format!(
        "#!/bin/sh\n\
         set -eu\n\
         if [ \"${{1:-}}\" = '--version' ]; then\n\
           printf 'Lean (version 4.35.0)\\n'\n\
           exit 0\n\
         fi\n\
         if [ \"${{1:-}}\" = '--print-prefix' ]; then\n\
           printf '%s\\n' {prefix:?}\n\
           exit 0\n\
         fi\n\
         out_olean=''\n\
         run_mode=0\n\
         prev=''\n\
         last=''\n\
         while [ \"$#\" -gt 0 ]; do\n\
           case \"$1\" in\n\
             -o)\n\
               shift\n\
               out_olean=\"$1\"\n\
               ;;\n\
             --run)\n\
               run_mode=1\n\
               ;;\n\
           esac\n\
           prev=\"$last\"\n\
           last=\"$1\"\n\
           shift\n\
         done\n\
         if [ \"$run_mode\" -eq 1 ]; then\n\
           /usr/bin/python3 -c 'import json, sys; req = json.load(open(sys.argv[1])); m = req[\"mode\"]; fnd = [\"Init.Coe\", \"Init.Core\", \"Init.Notation\", \"Init.Prelude\", \"Init.SizeOf\", \"Init.Tactics\"]; res = {{\"headers\": [{{\"module\": n, \"imports\": [], \"isModule\": False}} for n, _ in req[\"sources\"]]}} if m == \"headers\" else ({{\"checked\": [n for n, _ in req[\"sources\"]], \"userDeclarations\": []}} if m == \"spec-preflight\" else ({{\"graph\": {{k: ([{{\"module\": d, \"importAll\": False, \"isExported\": True, \"isMeta\": False}} for d in fnd if d != k] if k == \"Init.Core\" else []) for k in fnd}}}} if m == \"resolve-imports\" else {{}})); json.dump({{\"ok\": True, \"result\": res}}, open(sys.argv[2], \"w\"))' \"$prev\" \"$last\"\n\
           exit 0\n\
         fi\n\
         case \"$out_olean\" in\n\
           */Proof.olean|Proof.olean)\n\
             printf '{{\"severity\":\"error\",\"kind\":\"runtime.maxHeartbeats\",\"data\":\"(deterministic) timeout\"}}\\n'\n\
             exit 1\n\
             ;;\n\
         esac\n\
         if [ -n \"$out_olean\" ]; then\n\
           printf 'olean\\002stub' > \"$out_olean\"\n\
           exit 0\n\
         fi\n\
         exit 0\n",
        prefix = lean_prefix.display(),
    );
    fs::write(&fake_lean, lean_script).unwrap();
    fs::set_permissions(&fake_lean, fs::Permissions::from_mode(0o755)).unwrap();

    let fake_capture = root.join("fake-capture");
    let cap_script = "#!/bin/sh\n\
        set -eu\n\
        out_dir=''\n\
        while [ \"$#\" -gt 0 ]; do\n\
          if [ \"$1\" = '--out-dir' ]; then\n\
            shift\n\
            out_dir=\"$1\"\n\
          fi\n\
          shift\n\
        done\n\
        mkdir -p \"$out_dir\"\n\
        cat > \"$out_dir/capture.json\" <<'JSON'\n\
        {\n\
          \"schema_version\": 5,\n\
          \"compiler\": {\"commit\": \"f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1\"},\n\
          \"configuration\": {\n\
            \"crate_root\": \"lib.rs\",\n\
            \"crate_name\": \"demo\",\n\
            \"crate_type\": \"lib\",\n\
            \"panic\": \"unwind\",\n\
            \"overflow_checks\": false,\n\
            \"target\": \"x86_64-unknown-linux-gnu\",\n\
            \"edition\": \"2024\",\n\
            \"cfg\": [],\n\
            \"env\": {}\n\
          },\n\
          \"source_files\": [],\n\
          \"census\": [],\n\
          \"selected\": [],\n\
          \"program\": {\"scope\": {\"kind\": \"selected_unit\", \"roots\": [\"id\"]}, \"bodies\": []}\n\
        }\n\
        JSON\n\
        printf -- '-- captured\\n' > \"$out_dir/Captured.lean\"\n\
        printf '{\"status\":\"captured\"}\\n'\n";
    fs::write(&fake_capture, cap_script).unwrap();
    fs::set_permissions(&fake_capture, fs::Permissions::from_mode(0o755)).unwrap();

    let receipt_out = root.join("emitted-receipt.json");
    let output = command(Route::Direct, root)
        .args([
            "verify",
            "--format",
            "json",
            "--no-cache",
            "--allow-unpinned-lean",
            "--allow-unsandboxed-elaboration",
            "--receipt-out",
            receipt_out.to_str().unwrap(),
            "--capture",
            fake_capture.to_str().unwrap(),
            "--sysroot",
            sysroot.to_str().unwrap(),
            "--lean",
            fake_lean.to_str().unwrap(),
            "rustc",
            "lib.rs",
            "--crate-name",
            "demo",
            "--select",
            "id",
            "--spec-file",
            "Spec=Spec.lean",
            "--proof-file",
            "Proof=Proof.lean",
        ])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");

    let stdout_receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let file_receipt: serde_json::Value =
        serde_json::from_slice(&fs::read(&receipt_out).unwrap()).unwrap();
    for (label, receipt) in [("stdout", &stdout_receipt), ("receipt-out", &file_receipt)] {
        assert_eq!(receipt["status"], "proof_failed", "{label}: {receipt}");
        assert_eq!(receipt["phase"], "audit", "{label}: {receipt}");
        assert_eq!(receipt["reason"], "heartbeat_limit_exceeded", "{label}: {receipt}");
    }
}

#[cfg(unix)]
use serde_json::Value;
#[cfg(unix)]
fn sh_quote(s: &str) -> String {
    format!("'{}'", s.replace('\'', "'\\''"))
}
#[cfg(unix)]
struct Env(tempfile::TempDir);
#[cfg(unix)]
impl Env {
    fn new() -> Self {
        use std::{fs, os::unix::fs::PermissionsExt};
        let d = tempfile::tempdir().unwrap();
        let p = d.path();
        "bin|lib/lean/Init|s".split('|').for_each(|s| fs::create_dir_all(p.join(s)).unwrap());
        ["Spec.lean", "Proof.lean"].into_iter().for_each(|f| fs::write(p.join(f), "--\n").unwrap());
        fs::write(p.join("lib.rs"), "pub fn id(x: u8) -> u8 { x }\n").unwrap();
        for m in "|/Coe|/Core|/Notation|/Prelude|/SizeOf|/Tactics".split('|') {
            fs::write(p.join(format!("lib/lean/Init{m}.olean")), b"olean\x02x").unwrap();
        }
        let py = "import json,sys;r=json.load(open(sys.argv[1]));m=r['mode'];f=['Init.Coe','Init.Core','Init.Notation','Init.Prelude','Init.SizeOf','Init.Tactics'];d={'headers':[{'module':n,'imports':[],'isModule':False} for n,_ in r['sources']]} if m=='headers' else ({'checked':[n for n,_ in r['sources']],'userDeclarations':[]} if m=='spec-preflight' else {'graph':{k:([{'module':x,'importAll':False,'isExported':True,'isMeta':False} for x in f if x!=k] if k=='Init.Core' else []) for k in f}});json.dump({'ok':True,'result':d},open(sys.argv[2],'w'))";
        let dir_q = sh_quote(p.to_str().unwrap());
        let py_q = sh_quote(py);
        let lean = format!(
            "#!/bin/sh\nset -eu\nd={dir_q}\n[ \"${{1:-}}\" = --version ] && printf 'Lean (version 4.35.0)\\n' && exit 0\n[ \"${{1:-}}\" = --print-prefix ] && printf '%s\\n' \"$d\" && exit 0\no='';rm=0;pv='';lt='';mem=''\nwhile [ $# -gt 0 ]; do case \"$1\" in -o) shift;o=\"$1\";; --run) rm=1;; -M*) mem=\"$1\";; esac; pv=\"$lt\";lt=\"$1\";shift; done\n[ -n \"$mem\" ] && printf '%s\\n' \"$mem\" >> \"$d/a\"\n[ -n \"$o\" ] && printf '%s %s\\n' \"$mem\" \"$o\" >> \"$d/m\"\n[ \"$rm\" -eq 1 ] && /usr/bin/python3 -c {py_q} \"$pv\" \"$lt\" && exit 0\nt=\"$(cat \"$d/t\")\"\ncase \"$o\" in */\"$t\"|\"$t\") cat \"$d/o\"; cat \"$d/e\" >&2; exit \"$(cat \"$d/r\")\";; esac\n[ -n \"$o\" ] && printf 'olean\\002s' > \"$o\"; exit 0\n",
        );
        let cap = "#!/bin/sh\nset -eu\no=''\nwhile [ $# -gt 0 ]; do [ \"$1\" = --out-dir ] && shift && o=\"$1\"; shift; done\nmkdir -p \"$o\"\nprintf '{\"schema_version\":5,\"compiler\":{\"commit\":\"f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1\"},\"configuration\":{\"crate_root\":\"lib.rs\",\"crate_name\":\"demo\",\"crate_type\":\"lib\",\"panic\":\"unwind\",\"overflow_checks\":false,\"target\":\"x86_64-unknown-linux-gnu\",\"edition\":\"2024\",\"cfg\":[],\"env\":{}},\"source_files\":[],\"census\":[],\"selected\":[],\"program\":{\"scope\":{\"kind\":\"selected_unit\",\"roots\":[\"id\"]},\"bodies\":[]}}' > \"$o/capture.json\"\nprintf -- '-- c\\n' > \"$o/Captured.lean\"\nprintf '{\"status\":\"captured\"}\\n'\n";
        for (rel, s) in [("bin/lean", &lean), ("c", &cap.to_string())] {
            fs::write(p.join(rel), s).unwrap();
            fs::set_permissions(p.join(rel), fs::Permissions::from_mode(0o755)).unwrap();
        }
        Self(d)
    }
    fn r(&self, g: bool, j: bool, c: (&str, &str, &str, u8), x: &[&str]) -> (i32, Vec<u8>, Value) {
        let (p, f) = (self.0.path(), if j { "json" } else { "human" });
        for (k, v) in
            [("a", ""), ("m", ""), ("t", c.0), ("o", c.1), ("e", c.2), ("r", &c.3.to_string())]
        {
            std::fs::write(p.join(k), v).unwrap();
        }
        let mut cmd = command(if g { Route::Cargo } else { Route::Direct }, p);
        cmd.args([
            "verify",
            "--format",
            f,
            "--no-cache",
            "--allow-unpinned-lean",
            "--allow-unsandboxed-elaboration",
        ])
        .arg("--receipt-out")
        .arg(p.join("rj"))
        .arg("--capture")
        .arg(p.join("c"))
        .arg("--sysroot")
        .arg(p.join("s"))
        .arg("--lean")
        .arg(p.join("bin/lean"))
        .args(x)
        .args([
            "rustc",
            "lib.rs",
            "--crate-name",
            "demo",
            "--select",
            "id",
            "--spec-file",
            "Spec=Spec.lean",
            "--proof-file",
            "Proof=Proof.lean",
        ]);
        let o = cmd.output().unwrap();
        let ro = serde_json::from_slice(&std::fs::read(p.join("rj")).unwrap()).unwrap();
        (o.status.code().unwrap_or(-1), o.stdout, ro)
    }
}

#[cfg(unix)]
#[test]
fn lean_failure_classification_matrix_and_receipt_out_parity() {
    let e = Env::new();
    let (pf, tf, rde) = ("proof_failed", "tool_failed", Some("recursion_depth_exceeded"));
    for (cg, tgt, sev, kind, err, lrc, rc, st, rsn) in [
        (true, "Proof.olean", "error", "nested.runtime.maxRecDepth", "", 1, 1, pf, rde),
        (false, "Proof.olean", "error", "lean.unknown", "", 1, 1, pf, None),
        (false, "Spec.olean", "error", "runtime.maxHeartbeats", "", 1, 2, tf, None),
        (false, "Proof.olean", "error", "runtime.other", "", 1, 2, tf, None),
        (false, "Proof.olean", "error", "lean", "", 1, 2, tf, None),
        (false, "Proof.olean", "error", "runtime.maxHeartbeats", "boom", 1, 2, tf, None),
        (false, "Proof.olean", "warning", "runtime.maxHeartbeats", "", 1, 2, tf, None),
        (false, "Proof.olean", "error", "runtime.maxHeartbeats", "", 3, 2, tf, None),
    ] {
        let data = if kind == "lean" { "(kernel) mismatch" } else { "x" };
        let out = format!(r#"{{"severity":"{sev}","kind":"{kind}","data":"{data}"}}"#);
        let (got_rc, raw, fr) = e.r(cg, true, (tgt, &out, err, lrc), &[]);
        assert_eq!(got_rc, rc, "{tgt} {out}: {}", String::from_utf8_lossy(&raw));
        let sr: Value = serde_json::from_slice(&raw).unwrap();
        assert_eq!(sr["status"], st, "{sr}");
        assert_eq!(sr["phase"], "audit", "{sr}");
        assert_eq!(sr.get("reason").and_then(Value::as_str), rsn, "{sr}");
        let detail = sr["detail"].as_str().unwrap_or("");
        assert!(
            detail.contains(&format!("Lean exited Some({lrc})"))
                && detail.contains(kind)
                && detail.contains(data)
                && (err.is_empty() || detail.contains(err)),
            "{tgt} {out} err={err:?}: {sr}"
        );
        let mod_log = std::fs::read_to_string(e.0.path().join("m")).unwrap();
        assert!(
            mod_log
                .lines()
                .any(|l| l.ends_with(&format!("/{tgt}")) || l.ends_with(&format!(" {tgt}"))),
            "expected compiled target {tgt}, got:\n{mod_log}"
        );
        assert_eq!(sr, fr, "stdout vs receipt-out parity");
    }
}

#[cfg(unix)]
#[test]
fn human_verdict_card_and_hint_for_heartbeat_limit() {
    let e = Env::new();
    let msg = r#"{"severity":"error","kind":"runtime.maxHeartbeats","fileName":"Proof.lean","pos":{"line":7,"column":2},"data":"(deterministic) timeout"}"#;
    let (rc, raw, fr) = e.r(false, false, ("Proof.olean", msg, "", 1), &[]);
    let txt = String::from_utf8_lossy(&raw);
    assert_eq!(rc, 1, "{txt}");
    "VERIFICATION FAILED (proof_failed in phase `audit`, exit 1)|[TAINTED RUN:|Diagnostic : Proof.lean:7:2|Hint       : Proof.lean:7:2: (deterministic) timeout|Receipt    :".split('|').for_each(|s| assert!(txt.contains(s), "{s}:\n{txt}"));
    assert_eq!(fr["reason"], "heartbeat_limit_exceeded");
    assert!(fr["hint"].as_str().unwrap_or("").contains("Proof.lean:7:2"));
}

#[cfg(unix)]
#[test]
fn lean_limit_cli_validation_and_memory_flag_forwarding() {
    let e = Env::new();
    let tail = "--capture c --sysroot s --lean l rustc lib.rs --crate-name c --spec-file S=Spec.lean --proof-file P=Proof.lean";
    for (args, expected_flag) in [
        ("--lean-memory-mb 0", "--lean-memory-mb"),
        ("--child-timeout-secs 0", "--child-timeout-secs"),
        ("--child-timeout-secs 86401", "--child-timeout-secs"),
        ("--max-inspector-output-bytes 0", "--max-inspector-output-bytes"),
        ("--no-cache --no-rebuild-bundled", "--no-rebuild-bundled"),
    ] {
        let o = command(Route::Direct, e.0.path())
            .arg("verify")
            .args(args.split_whitespace())
            .args(tail.split_whitespace())
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&o.stderr);
        assert!(
            o.status.code() == Some(2) && o.stdout.is_empty() && stderr.contains(expected_flag),
            "{args}: expected {expected_flag:?} in stderr: {o:?}"
        );
    }
    let probe = r#"{"severity":"error","kind":"lean.unknown","data":"mem-probe"}"#;
    for (mb, allowed, need_floor) in
        [("1024", &["-M1024", "-M4096"][..], true), ("12288", &["-M12288"][..], false)]
    {
        let (rc, raw, fr) =
            e.r(false, true, ("Proof.olean", probe, "", 1), &["--lean-memory-mb", mb]);
        let sr: Value = serde_json::from_slice(&raw).unwrap();
        assert_eq!(rc, 1, "mb={mb}: {sr}");
        assert_eq!(sr["status"], "proof_failed", "mb={mb}: {sr}");
        assert_eq!(sr["phase"], "audit", "mb={mb}: {sr}");
        assert_eq!(sr, fr, "mb={mb}: stdout vs receipt-out parity");
        assert!(
            sr["detail"].as_str().unwrap_or("").contains("mem-probe"),
            "mb={mb} did not reach Proof.olean: {sr}"
        );
        let want_m = format!("-M{mb}");
        let m_args: Vec<String> = std::fs::read_to_string(e.0.path().join("a"))
            .unwrap()
            .lines()
            .filter(|l| l.starts_with("-M"))
            .map(str::to_owned)
            .collect();
        assert!(m_args.iter().any(|m| m == &want_m), "mb={mb}: {m_args:?}");
        assert_eq!(m_args.iter().any(|m| m == "-M4096"), need_floor, "mb={mb}: {m_args:?}");
        assert!(
            m_args.iter().all(|m| allowed.contains(&m.as_str())),
            "mb={mb} unexpected -M flag: {m_args:?}"
        );
        let mod_m = std::fs::read_to_string(e.0.path().join("m")).unwrap();
        assert!(
            mod_m
                .lines()
                .any(|l| l.starts_with(&format!("{want_m} ")) && l.ends_with("Proof.olean")),
            "mb={mb} Proof.olean did not receive {want_m}: {mod_m}"
        );
    }
}
