// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Generation of the Rust bridge and harness that call each fixture under
//! Miri and print its return value behind a fresh marker token.

use super::*;

pub(super) fn fresh_miri_marker_token(disallowed_haystack: &str) -> String {
    loop {
        let nanos = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let seq = MIRI_MARKER_SEQ.fetch_add(1, Ordering::Relaxed);
        let mut h = Sha256::new();
        h.update(b"anneal-miri-marker-v2\0");
        h.update(nanos.to_le_bytes());
        h.update(std::process::id().to_le_bytes());
        h.update(seq.to_le_bytes());
        h.update((disallowed_haystack.len() as u64).to_le_bytes());
        let mut rs = RandomState::new().build_hasher();
        rs.write_u64(seq);
        h.update(rs.finish().to_le_bytes());
        if let Ok(mut urand) = File::open("/dev/urandom") {
            let mut buf = [0u8; 16];
            if urand.read_exact(&mut buf).is_ok() {
                h.update(buf);
            }
        }
        let digest = h.finalize();
        let mut tok = String::with_capacity(32);
        for b in &digest[..16] {
            let _ = write!(tok, "{b:02x}");
        }
        if !disallowed_haystack.contains(&tok) {
            return tok;
        }
    }
}

fn validate_rust_ident(ident: &str, label: &str) -> Result<(), String> {
    let mut bytes = ident.bytes();
    let Some(first) = bytes.next() else {
        return Err(format!("empty {label}"));
    };
    if !(first.is_ascii_alphabetic() || first == b'_')
        || !bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(format!("invalid {label} `{ident}`"));
    }
    Ok(())
}

fn validate_rust_fn_path(path: &str) -> Result<(), String> {
    if path.is_empty()
        || path.split("::").any(|seg| validate_rust_ident(seg, "fixture function segment").is_err())
    {
        return Err(format!("invalid fixture function path `{path}`"));
    }
    Ok(())
}

pub(super) fn miri_ret_prefix_for_token(token: Option<&str>) -> String {
    match token {
        Some(tok) => format!("{MIRI_RET_STEM}:{tok}="),
        None => MIRI_RET_PREFIX.to_owned(),
    }
}

pub(super) fn generate_miri_bridge(cases: &[&LitmusCase]) -> Result<String, String> {
    let mut out = String::from("#![allow(unused_unsafe)]\nextern crate corpus;\n\n");
    for (idx, case) in cases.iter().enumerate() {
        validate_rust_fn_path(&case.function)?;
        let arg_exprs =
            case.args.iter().map(rust_arg_expr).collect::<Result<Vec<_>, _>>()?.join(", ");
        let call = format!("unsafe {{ corpus::{}({arg_exprs}) }}", case.function);
        match (&case.expected, &case.expected_return) {
            (Expectation::Pass, Some(exp)) => {
                let ret_ty = rust_ret_type(exp)?;
                let _ = writeln!(
                    out,
                    "#[inline(never)]\npub fn call_case_{idx}() -> {ret_ty} {{\n    {call}\n}}\n"
                );
            }
            _ => {
                let _ = writeln!(
                    out,
                    "#[inline(never)]\npub fn call_case_{idx}() {{\n    let _ret = {call};\n}}\n"
                );
            }
        }
    }
    Ok(out)
}

#[cfg_attr(not(test), allow(dead_code))]
pub(super) fn generate_miri_harness(cases: &[&LitmusCase]) -> Result<String, String> {
    generate_miri_harness_with_token(cases, None)
}

pub(super) fn generate_miri_harness_with_token(
    cases: &[&LitmusCase],
    token: Option<&str>,
) -> Result<String, String> {
    let ret_prefix = miri_ret_prefix_for_token(token);
    let mut out = String::from("extern crate bridge;\n\nfn main() {\n");
    out.push_str("    let selector = std::env::args().nth(1).expect(\"missing case selector\");\n");
    out.push_str("    match selector.as_str() {\n");

    for (idx, case) in cases.iter().enumerate() {
        out.push_str(&format!("        {:?} => {{\n", case.id));
        match (&case.expected, &case.expected_return) {
            (Expectation::Pass, Some(exp)) => {
                let ret_ty = rust_ret_type(exp)?;
                out.push_str(&format!(
                    "            match std::panic::catch_unwind(std::panic::AssertUnwindSafe(bridge::call_case_{idx})) {{\n\
                     \x20               Ok(ret) => {{ let ret: {ret_ty} = ret; {}; }}\n\
                     \x20               Err(_) => println!(\"{ret_prefix}PANICKED\"),\n\
                     \x20           }}\n",
                    rust_print_ret_stmt(exp, "ret", &ret_prefix)?
                ));
            }
            _ => {
                out.push_str(&format!(
                    "            match std::panic::catch_unwind(std::panic::AssertUnwindSafe(bridge::call_case_{idx})) {{\n\
                     \x20               Ok(()) => println!(\"{ret_prefix}UNEXPECTED_RETURN\"),\n\
                     \x20               Err(_) => println!(\"{ret_prefix}PANICKED\"),\n\
                     \x20           }}\n"
                ));
            }
        }
        out.push_str("        }\n");
    }

    out.push_str("        other => panic!(\"unknown differential case selector: {other}\"),\n");
    out.push_str("    }\n}\n");
    Ok(out)
}

fn rust_arg_expr(val: &MirValue) -> Result<String, String> {
    match val {
        MirValue::Int { int_kind, bits } => Ok(int_kind.format_rust_literal(*bits)),
        MirValue::Bool { value } => Ok(value.to_string()),
        MirValue::Char { scalar } => {
            char::from_u32(*scalar).ok_or_else(|| format!("invalid Unicode scalar {scalar}"))?;
            Ok(format!("char::from_u32({scalar}u32).unwrap()"))
        }
        MirValue::Ordering { value } => Ok(value.to_rust_expr().to_owned()),
        MirValue::Unit => Ok("()".to_owned()),
        MirValue::Enum { enum_type, variant, .. } => {
            validate_rust_ident(enum_type, "enum name")?;
            validate_rust_ident(variant, "enum variant")?;
            Ok(format!("corpus::{enum_type}::{variant}"))
        }
        MirValue::OverflowPair { .. } => {
            Err("OverflowPair is not a supported Miri harness input type in Stage 1".to_owned())
        }
    }
}

fn rust_ret_type(shape: &MirValue) -> Result<String, String> {
    match shape {
        MirValue::Int { int_kind, .. } => Ok(int_kind.rust_name().to_owned()),
        MirValue::Bool { .. } => Ok("bool".to_owned()),
        MirValue::Char { .. } => Ok("char".to_owned()),
        MirValue::Ordering { .. } => Ok("core::cmp::Ordering".to_owned()),
        MirValue::Unit => Ok("()".to_owned()),
        MirValue::OverflowPair { int_kind, .. } => Ok(format!("({}, bool)", int_kind.rust_name())),
        MirValue::Enum { .. } => Err("Enum expected_return is not supported in Stage 1".to_owned()),
    }
}

fn rust_print_ret_stmt(shape: &MirValue, var: &str, ret_prefix: &str) -> Result<String, String> {
    match shape {
        MirValue::Int { int_kind, .. } => {
            Ok(format!("println!(\"{ret_prefix}INT:{}:{{}}\", {var})", int_kind.rust_name()))
        }
        MirValue::Bool { .. } => Ok(format!("println!(\"{ret_prefix}BOOL:{{}}\", {var})")),
        MirValue::Char { .. } => Ok(format!("println!(\"{ret_prefix}CHAR:{{}}\", {var} as u32)")),
        MirValue::Ordering { .. } => Ok(format!(
            "println!(\"{ret_prefix}ORDERING:{{}}\", match {var} {{ \
             core::cmp::Ordering::Less => \"less\", \
             core::cmp::Ordering::Equal => \"equal\", \
             core::cmp::Ordering::Greater => \"greater\" }})"
        )),
        MirValue::Unit => Ok(format!("let () = {var}; println!(\"{ret_prefix}UNIT\")")),
        MirValue::OverflowPair { int_kind, .. } => Ok(format!(
            "println!(\"{ret_prefix}OVF:{}:{{}}:{{}}\", {var}.0, {var}.1)",
            int_kind.rust_name()
        )),
        MirValue::Enum { .. } => Err("Enum expected_return is not supported in Stage 1".to_owned()),
    }
}
