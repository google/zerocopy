// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Command-line driver and verification runtime for **Anneal**, an
//! experimental formal verifier for Rust.
//!
//! > **Alpha software:** `cargo-anneal` is under active development and has
//! > not yet undergone an independent security audit. Today's default profile
//! > verifies a pointer-free scalar subset of Rust on x86-64 Linux; an
//! > experimental second profile adds borrowed slices and raw pointers without
//! > a pointer aliasing model.
//!
//! # Using `cargo-anneal`
//!
//! Most users interact with this crate as the `cargo anneal` CLI rather than
//! as a Rust library. See the repository documentation for overview, trust
//! model, and CLI instructions:
//!
//! - [Anneal README][readme]
//! - [How Anneal Earns Your Trust][trust]
//! - [Alpha Guide][alpha]
//! - [Threat Model][threat-model]
//!
//! [readme]: https://github.com/google/zerocopy/blob/main/anneal/README.md
//! [trust]: https://github.com/google/zerocopy/blob/main/anneal/docs/how-anneal-earns-trust.md
//! [alpha]: https://github.com/google/zerocopy/blob/main/anneal/docs/alpha.md
//! [threat-model]:
//!   https://github.com/google/zerocopy/blob/main/anneal/THREAT_MODEL.md
//!
//! # Internal verification API
//!
//! The public Rust items below are unstable verification plumbing shared
//! between the `cargo-anneal` binary and the repository's `anneal-audit`
//! checker. Callers construct a [`Checker`] over a staged bundle root and pass
//! a [`TargetAuditRequest`] to [`Checker::run_target`], which stages declared
//! [`TargetModule`] sources into an isolated `0o700` directory, enforces
//! [`TargetRole::allows`] over parsed imports and compiled kernel declaration
//! edges, replays reached declarations onto the pinned Lean foundation, and
//! checks exact definitional equality against the canonical obligation.
//!
//! Toolchain admission hashes the pinned `lean` executable, foundation
//! modules, sysroot `{Init,Std,Lean}*` `.olean`/`.ir` manifest, the 4-tree
//! `Init`/`Std` sysroot digests in `library-lock.json`, and (on `x86_64`
//! Linux) Lean runtime shared libraries; on uncatalogued triples, shared
//! libraries are identified by `lean --version` under the uncompromised
//! execution environment assumed by `THREAT_MODEL.md`.

#[doc(hidden)]
pub mod bundle;
mod cargo_config;
#[doc(hidden)]
pub mod cli;
#[doc(hidden)]
pub mod core;
mod diagnostics;
mod init;
#[forbid(unsafe_code)]
pub mod ndjson_comparator;
mod olean_cache;
#[doc(hidden)]
pub mod output;
#[doc(hidden)]
pub mod inspect;
#[doc(hidden)]
pub mod sandbox;
#[cfg(feature = "setup")]
#[doc(hidden)]
pub mod setup;
mod shard;
mod stage;
#[doc(hidden)]
pub mod sys_util;
mod target;
mod theory_bundle;
mod toolchain;
mod trusted_bundle;
mod verify;

#[doc(hidden)]
pub use verify::check_bundled_model_audit;
#[doc(hidden)]
pub const EMBEDDED_BUNDLE_SOURCES: &[(&str, &str)] = verify::EMBEDDED_BUNDLE_SOURCES;
#[doc(hidden)]
pub const EMBEDDED_THEORY_BUNDLE_JSON: &str = bundle::EMBEDDED_THEORY_BUNDLE_JSON;

pub use core::Failure;
#[doc(hidden)]
pub use core::{
    IR_PARTS, ImportEdge, ModuleArtifacts, OLEAN_PARTS, PARTS, is_clean_relative_path,
    is_lean_ident, is_sha256_hex, sha256_bytes, topo_sort_modules,
};

pub use ndjson_comparator::{
    ClosureEntry, NdjsonAuditVerdict, PINNED_INIT_PRIMITIVES, PINNED_SYSTEM_PLATFORM_DECLS,
    STANDARD_PERMITTED_AXIOMS, SkippedKernel, StructuralCompareRequest, StructuralCompareSummary,
};
pub use sandbox::{ActiveSandbox, SandboxMode};
pub use stage::{Checker, source_starts_with_module_keyword};
#[doc(hidden)]
pub use sys_util::{SafeFs, SysSanitizer, TempFileGuard};
#[doc(hidden)]
pub use target::TargetProgress;
pub use target::{TargetAuditRequest, TargetBindings, TargetModule, TargetRole};
#[doc(hidden)]
pub use toolchain::{
    AdmittedToolchain, CandidateFeature, FOUNDATION_AXIOMS, LOCKED_LEAN_SHA256,
    LOCKED_LEAN_X86_64_LINUX_RUNTIME_LIBS, LOCKED_LEAN_X86_64_LINUX_SHA256,
    LOCKED_SYSROOT_FOUNDATION_MANIFEST_SHA256, NdjsonComparatorTools, ParallelDagPlan,
    PreflightHeader, PreflightResult,
    TOOLCHAIN, TrustTier, UNPINNED_FOUNDATION_MODULES, default_compile_workers,
    default_lean_search_bases_from_env, parse_trusted_tier_directive, read_regular_file_deref,
    read_regular_file_strict, regular, run_parallel_dag, sha256_file, sha256_file_deref,
    stage_regular_file, verify_sysroot_foundation_dir, verify_sysroot_runtime_libs_for_sha,
};
pub use toolchain::{Json, default_lean_path};
