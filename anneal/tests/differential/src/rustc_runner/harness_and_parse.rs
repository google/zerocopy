// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Host `rustc` harness code generation and batch/single output parsers.

use std::{collections::BTreeMap, fmt::Write as _, process::ExitStatus};

use anneal_testkit::Termination;

use super::FuzzExecCase;
use crate::{miri_runner as mr, verdict::ObservedOutcome};

const RUSTC_CASE_PREFIX: &str = "ANNEAL_RUSTC_CASE:";
const RUSTC_RUN_PREFIX: &str = "ANNEAL_RUSTC_RUN:";

/// Generate a standalone std harness that compiles `source_text` inside
/// `mod corpus` and dispatches either a single `<case_id>` or `__BATCH__ ...`.
pub fn generate_rustc_harness(source_text: &str, cases: &[FuzzExecCase]) -> Result<String, String> {
    let (crate_attrs, mod_lines) = mr::split_crate_attrs(source_text);

    let mut out = String::new();
    for attr in &crate_attrs {
        out.push_str(attr);
        out.push('\n');
    }
    out.push_str("\n#[allow(dead_code)]\nmod corpus {\n");
    for line in &mod_lines {
        out.push_str("    ");
        out.push_str(line);
        out.push('\n');
    }
    out.push_str("}\n\nfn run_one(selector: &str) {\n");
    out.push_str("    use std::io::Write;\n");
    out.push_str("    match selector {\n");

    for case in cases {
        let arg_exprs =
            case.args.iter().map(mr::rust_arg_expr_pub).collect::<Result<Vec<_>, _>>()?.join(", ");
        let ret_ty = mr::rust_ret_type_pub(&case.ret_shape)?;
        let payload_expr = mr::rust_print_ret_payload_expr(&case.ret_shape, "ret")?;
        let _ = writeln!(out, "        {:?} => {{", case.case_id);
        let _ = writeln!(
            out,
            "            println!(\"{RUSTC_RUN_PREFIX}{}:{}\");",
            case.case_id, case.fn_name
        );
        out.push_str("            let _ = std::io::stdout().flush();\n");
        let _ = writeln!(
            out,
            "            let ret: {ret_ty} = std::hint::black_box(unsafe {{ corpus::{}({arg_exprs}) }});",
            case.fn_name
        );
        let _ = writeln!(
            out,
            "            println!(\"{RUSTC_CASE_PREFIX}{}:{{}}\", {payload_expr});",
            case.case_id
        );
        out.push_str("            let _ = std::io::stdout().flush();\n");
        out.push_str("        }\n");
    }

    out.push_str(
        "        other => panic!(\"unknown rustc differential case selector: {other}\"),\n",
    );
    out.push_str("    }\n}\n\nfn main() {\n");
    out.push_str("    let args: Vec<String> = std::env::args().skip(1).collect();\n");
    out.push_str("    if args.first().map(String::as_str) == Some(\"__BATCH__\") {\n");
    out.push_str("        for sel in &args[1..] {\n");
    out.push_str("            run_one(sel);\n");
    out.push_str("        }\n");
    out.push_str("    } else if let Some(sel) = args.first() {\n");
    out.push_str("        run_one(sel);\n");
    out.push_str("    } else {\n");
    out.push_str("        panic!(\"missing differential case selector\");\n");
    out.push_str("    }\n}\n");
    Ok(out)
}

pub(super) fn parse_rustc_batch_stdout(
    stdout: &str,
    cases: &[&FuzzExecCase],
) -> Option<BTreeMap<String, (ObservedOutcome, Option<String>)>> {
    let mut run_seen = BTreeMap::new();
    let mut raw = BTreeMap::new();
    for line in stdout.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix(RUSTC_RUN_PREFIX)
            && let Some((id, fn_name)) = rest.split_once(':')
        {
            run_seen.insert(id.to_owned(), fn_name.to_owned());
        } else if let Some(rest) = trimmed.strip_prefix(RUSTC_CASE_PREFIX)
            && let Some((id, payload)) = rest.split_once(':')
        {
            let value = mr::parse_miri_ret_line(payload).ok()?;
            raw.insert(id.to_owned(), (ObservedOutcome::Returned { value }, payload.to_owned()));
        }
    }
    if raw.len() != cases.len() {
        return None;
    }
    let mut out = BTreeMap::new();
    for c in cases {
        if run_seen.get(&c.case_id).map(String::as_str) != Some(c.fn_name.as_str()) {
            return None;
        }
        let (outcome, payload) = raw.remove(&c.case_id)?;
        let evidence = format!(
            "{RUSTC_RUN_PREFIX}{}:{}|{RUSTC_CASE_PREFIX}{}:{payload}",
            c.case_id, c.fn_name, c.case_id
        );
        out.insert(c.case_id.clone(), (outcome, Some(evidence)));
    }
    Some(out)
}

pub(super) fn parse_rustc_fuzz_single_output(
    termination: &Termination,
    case_id: &str,
    fn_name: &str,
    stdout: &str,
    stderr: &str,
) -> (ObservedOutcome, Option<String>) {
    let run_marker = format!("{RUSTC_RUN_PREFIX}{case_id}:{fn_name}");
    let has_run = stdout.lines().any(|l| l.trim() == run_marker);
    let outcome = parse_rustc_single_output(termination, case_id, stdout, stderr);
    match outcome {
        ObservedOutcome::Returned { value } => {
            if !has_run {
                return (
                    ObservedOutcome::ToolError {
                        detail: format!("compiled rustc binary did not emit `{run_marker}`"),
                    },
                    None,
                );
            }
            let prefix = format!("{RUSTC_CASE_PREFIX}{case_id}:");
            let Some(payload) = stdout.lines().find_map(|l| l.trim().strip_prefix(&prefix)) else {
                return (
                    ObservedOutcome::ToolError {
                        detail: format!("compiled rustc binary missing `{prefix}` payload"),
                    },
                    None,
                );
            };
            (ObservedOutcome::Returned { value }, Some(format!("{run_marker}|{prefix}{payload}")))
        }
        ObservedOutcome::AbnormalAbort { ref detail } => {
            if has_run {
                let ev = format!("{run_marker}|ABORT|{detail}");
                (outcome, Some(ev))
            } else {
                (
                    ObservedOutcome::ToolError {
                        detail: format!(
                            "compiled rustc binary aborted without `{run_marker}`: {detail}"
                        ),
                    },
                    None,
                )
            }
        }
        ObservedOutcome::Panic { ref detail } => {
            if has_run {
                let ev = format!("{run_marker}|PANIC|{detail}");
                (outcome, Some(ev))
            } else {
                (
                    ObservedOutcome::ToolError {
                        detail: format!(
                            "compiled rustc binary panicked without `{run_marker}`: {detail}"
                        ),
                    },
                    None,
                )
            }
        }
        other => (other, None),
    }
}

fn status_signal_detail(status: ExitStatus) -> Option<String> {
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        status.signal().map(|sig| format!("terminated by signal {sig}"))
    }
    #[cfg(not(unix))]
    {
        let _ = status;
        None
    }
}

/// Classify a single compiled-binary execution into an [`ObservedOutcome`].
pub fn parse_rustc_single_output(
    termination: &Termination,
    case_id: &str,
    stdout: &str,
    stderr: &str,
) -> ObservedOutcome {
    match termination {
        Termination::TimedOut(status) => ObservedOutcome::ToolError {
            detail: format!("compiled rustc binary timed out for {case_id} ({status})"),
        },
        Termination::LaunchFailed(err) => ObservedOutcome::ToolError {
            detail: format!("launch compiled rustc binary for {case_id}: {err}"),
        },
        Termination::Exited(status) => {
            if status.success() {
                let prefix = format!("{RUSTC_CASE_PREFIX}{case_id}:");
                let Some(payload) = stdout.lines().find_map(|l| l.strip_prefix(&prefix)) else {
                    return ObservedOutcome::ToolError {
                        detail: format!(
                            "compiled rustc binary exited 0 without `{prefix}` line; stdout={stdout:?}"
                        ),
                    };
                };
                return match mr::parse_miri_ret_line(payload) {
                    Ok(value) => ObservedOutcome::Returned { value },
                    Err(e) => ObservedOutcome::ToolError {
                        detail: format!("parse rustc return payload {payload:?}: {e}"),
                    },
                };
            }
            if let Some(sig_detail) = status_signal_detail(*status) {
                return ObservedOutcome::AbnormalAbort { detail: sig_detail };
            }
            if stderr.contains("panicked at ") || status.code() == Some(101) {
                let headline = stderr
                    .lines()
                    .find(|l| l.contains("panicked at "))
                    .unwrap_or("panicked")
                    .trim()
                    .to_owned();
                return ObservedOutcome::Panic { detail: headline };
            }
            ObservedOutcome::AbnormalAbort {
                detail: format!("compiled rustc binary exited with {status}"),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(unix)]
    #[test]
    fn single_and_fuzz_output_parsers_classify_all_terminations() {
        use std::os::unix::process::ExitStatusExt;
        type O = ObservedOutcome;
        let ex = |r| Termination::Exited(ExitStatus::from_raw(r));
        let (ps, pf) = (parse_rustc_single_output, parse_rustc_fuzz_single_output);
        let err = |o, s: &str| assert!(matches!(o, O::ToolError { detail } if detail.contains(s)));
        let pan = |d: &str| O::Panic { detail: d.into() };
        let run = "ANNEAL_RUSTC_RUN:c:f\n";
        err(ps(&Termination::TimedOut(ExitStatus::from_raw(0)), "c", "", ""), "timed out");
        err(ps(&Termination::LaunchFailed("e".into()), "c", "", ""), "launch compiled");
        err(ps(&ex(0), "c", "", ""), "exited 0");
        err(ps(&ex(0), "c", "ANNEAL_RUSTC_CASE:c:BAD", ""), "parse rustc");
        assert!(format!("{:?}", ps(&ex(9), "c", "", "")).contains("terminated by signal 9"));
        assert_eq!(ps(&ex(2 << 8), "c", "", "panicked at x"), pan("panicked at x"));
        assert_eq!(ps(&ex(101 << 8), "c", "", ""), pan("panicked"));
        assert!(matches!(ps(&ex(2 << 8), "c", "", ""), O::AbnormalAbort { .. }));
        err(pf(&ex(0), "c", "f", "ANNEAL_RUSTC_CASE:c:BOOL:true", "").0, "did not emit");
        let (r, ev) =
            pf(&ex(0), "c", "f", "ANNEAL_RUSTC_RUN:c:f\nANNEAL_RUSTC_CASE:c:BOOL:true\n", "");
        assert!(matches!(r, O::Returned { .. }) && ev.unwrap().ends_with("BOOL:true"));
        err(pf(&ex(101 << 8), "c", "f", "", "").0, "panicked without");
        assert!(pf(&ex(101 << 8), "c", "f", run, "").1.unwrap().contains("|PANIC|"));
        err(pf(&ex(9), "c", "f", "", "").0, "aborted without");
        assert!(pf(&ex(9), "c", "f", run, "").1.unwrap().contains("|ABORT|"));
    }
}
