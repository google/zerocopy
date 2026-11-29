// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Sandboxing of Pass 2 `"correspondence-preflight"` and module
//! compilation.

#[cfg(target_os = "linux")]
#[path = "pass2_compilation/compile_sandbox.rs"]
mod compile_sandbox;
#[cfg(target_os = "linux")]
#[path = "pass2_compilation/preflight_sandbox.rs"]
mod preflight_sandbox;

/// Verifies that Pass 2 `"correspondence-preflight"` and Pass 2 module
/// compilation run inside the isolated Linux `bwrap` sandbox: a vendored
/// `Miri.*` `[init]` initializer cannot write to the host checkout or stage
/// during `"correspondence-preflight"` or during Pass 2 elaboration, and any
/// extra file dropped into `/work/out` is rejected with policy exit code `1`.
#[cfg(target_os = "linux")]
#[test]
fn sandboxes_pass2_preflight_and_compilation_against_host_and_stage_writes() {
    let (fix, vendor_dir, mut prebuild, probe_lib) = preflight_sandbox::run();
    compile_sandbox::run(&fix, &vendor_dir, &mut prebuild, &probe_lib);
}
