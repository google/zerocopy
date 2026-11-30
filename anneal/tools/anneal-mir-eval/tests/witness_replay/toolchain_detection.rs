// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure in-memory Miri toolchain detection tests.

use super::*;

pub(super) fn miri_toolchain_detection_skips_uninstalled_toolchains_without_probing() {
    let host = Some("x86_64-unknown-linux-gnu");

    // 1. Stable-only environment (`rustup toolchain list` has no nightlies):
    //    auto-detection returns `Ok(None)` without ever probing `cargo +<tc>`.
    let stable_only = parse_installed_toolchains(
        "1.100.0-x86_64-unknown-linux-gnu (active, default)\n\
         1.56.0-x86_64-unknown-linux-gnu\n",
    );
    assert_eq!(
        detect_miri_toolchain_in(None, Some(&stable_only), host, |tc| {
            panic!("must not probe uninstalled toolchain '{tc}'")
        }),
        Ok(None)
    );

    // 2. Empty / `no installed toolchains` and missing `rustup`: auto returns
    //    `Ok(None)` without probing; explicit override fails closed.
    assert!(parse_installed_toolchains("no installed toolchains\n").is_empty());
    assert_eq!(
        detect_miri_toolchain_in(None, None, host, |tc| {
            panic!("must not probe when rustup is absent: '{tc}'")
        }),
        Ok(None)
    );
    assert!(
        detect_miri_toolchain_in(Some("nightly-2026-05-31"), None, host, |tc| {
            panic!("must not probe when rustup is absent: '{tc}'")
        })
        .is_err()
    );

    // 3. Dated nightly only (`nightly-2026-05-31-x86_64-unknown-linux-gnu`)
    //    must NOT falsely match unpinned `nightly` or another host triple.
    let dated_only = parse_installed_toolchains(
        "nightly-2026-05-31-x86_64-unknown-linux-gnu\n\
         nightly-2026-09-30-aarch64-apple-darwin\n",
    );
    assert!(is_toolchain_installed(&dated_only, "nightly-2026-05-31", host));
    assert!(is_toolchain_installed(
        &dated_only,
        "nightly-2026-05-31-x86_64-unknown-linux-gnu",
        host
    ));
    assert!(!is_toolchain_installed(&dated_only, "nightly", host));
    assert!(!is_toolchain_installed(&dated_only, "nightly-2026-09-30", host));
    // Fallback without host triple still rejects dated nightly for `nightly`.
    assert!(!is_toolchain_installed(&dated_only, "nightly", None));

    // 4. Only installed candidates are probed; explicit uninstalled override
    //    fails closed without invoking `probe_miri` or falling back.
    let default_nightly = parse_installed_toolchains(
        "stable-x86_64-unknown-linux-gnu\n\
         nightly-x86_64-unknown-linux-gnu (active, default)\n",
    );
    let mut probed = Vec::new();
    let found = detect_miri_toolchain_in(None, Some(&default_nightly), host, |tc| {
        probed.push(tc.to_owned());
        true
    });
    assert_eq!(found, Ok(Some("nightly".to_owned())));
    assert_eq!(probed, vec!["nightly".to_owned()]);

    assert!(
        detect_miri_toolchain_in(
            Some("nonexistent-miri-toolchain-0000"),
            Some(&default_nightly),
            host,
            |tc| panic!("must not probe uninstalled explicit override '{tc}'"),
        )
        .is_err()
    );
}
