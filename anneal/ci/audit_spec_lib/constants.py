# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Constants shared by the dual-polar specification adequacy audit."""

from __future__ import annotations

from pathlib import Path
import re
from typing import Any


SCHEMA_VERSION = 1
RECEIPT_SCHEMA_VERSION = 3
ALLOWED_FOUNDATION_AXIOMS = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)
# Untainted passing status per `scope.kind` (`Scope::verified_status` in
# `trusted/cargo-anneal/src/verify.rs`).
CLEAN_VERIFIED_STATUS = {
    "crate": "crate_verified",
    "selected_unit": "selected_unit_verified",
}
PASSING_STATUSES = frozenset(
    {
        "crate_verified",
        "selected_unit_verified",
        "tainted_crate_verified",
        "tainted_selected_unit_verified",
    }
)
CRASH_MASQUERADE_MARKERS = (
    "runtime.maxrecdepth",
    "maxrecdepth",
    "deterministic timeout",
    "maxheartbeats",
    "heartbeat_limit_exceeded",
    "recursion_depth_exceeded",
    "(kernel)",
    "stack overflow",
    "thread 'main' panicked",
    "panicked at",
)
LEAN_COMPILE_INFRA_MARKERS = (
    "runtime.maxrecdepth",
    "maxrecdepth",
    "deterministic timeout",
    "maxheartbeats",
    "heartbeat_limit_exceeded",
    "recursion_depth_exceeded",
    "stack overflow",
    "thread 'main' panicked",
    "panicked at",
    "bwrap:",
    "out of memory",
    "excessive memory",
)
# Non-semantic Lean exit-`1` diagnostics (missing imports, unresolved names or
# tactics, parse errors, visibility errors, and `-DwarningAsError=true` linter
# rejections). Marked `is_infrastructure=True` so broken witnesses never count
# as `pre_vacuous` or `vacuous_spec_false_kill` on negative suite cases.
LEAN_COMPILE_NONSEMANTIC_MARKERS = (
    "unknown module prefix",
    "bad import",
    "object file '",
    "cannot find .olean",
    "cannot import",
    "lean.unknownidentifier",
    "unknown identifier",
    "unknown constant",
    "unknown namespace",
    "lean.invalidfield",
    "invalid field",
    "unknown tactic",
    "ambiguous, possible interpretations",
    "unexpected token",
    "expected token",
    "expected term",
    "expected command",
    "unexpected end of input",
    "unknown command",
    "this linter can be disabled with",
    "set_option linter.",
    "[linter.",
    "declaration uses `sorry`",
    "uses 'sorry'",
    "private declaration",
    "has not been exposed",
)
LEAN_IDENT_RE = re.compile(
    r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
)
CASE_NAME_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.-]*")
INSPECTOR_LINE_PREFIX = "AUDIT_SPEC_AXIOMS:"
# Lean's tokenizer only treats these characters as whitespace.
LEAN_WHITESPACE = " \t\r\n"
# User modules may only import the exported target modules and the bundled
# `Trusted` / `Anneal` libraries.
USER_IMPORT_PREFIXES = ("Trusted", "Anneal")
USER_IMPORT_EXACT = frozenset({"Expected", "Captured"})
# Matched against the code after the header, so `import` and `prelude` here
# only catch misplaced header keywords. Prefix operators such as `!` and `.`
# are deliberately excluded from the lookbehind so `!by_elab`, `!sorry`, and
# `_root_.sorry` are caught.
BANNED_USER_KEYWORDS_RE = re.compile(
    r"(?<![A-Za-z0-9_'])"
    r"(macro|macro_rules|syntax|declare_syntax_cat|elab|elab_rules|"
    r"initialize|builtin_initialize|meta|run_cmd|run_elab|run_meta|run_tac|"
    r"by_elab|notation|infix|infixl|infixr|prefix|postfix|axiom|opaque|"
    r"unsafe|partial|attribute|set_option|import|prelude|native_decide|"
    r"decide!|bv_decide|rfl'|grind|sleep|include_str|dbg_trace|sorry|admit|"
    r"extern|implemented_by|export)"
    r"(?![A-Za-z0-9_'!?])"
)
# Banned even when namespace-qualified (for example `Lean.reduceBool`).
BANNED_USER_IDENTS_RE = re.compile(
    r"(?<![A-Za-z0-9_'])"
    r"(ofReduceBool|ofReduceNat|reduceBool|reduceNat|trustCompiler|"
    r"skipKernelTC|addDecl|sorryAx|unsafeIO|unsafeBaseIO|unsafeEIO|unsafeCast|"
    r"dbgTrace|dbgTraceVal|dbgTraceIfShared|dbgStackTrace|dbgStackTraceIf|"
    r"dbgSleep|lean_dbg_trace|lean_dbg_trace_if_shared|lean_dbg_stack_trace|"
    r"lean_dbg_sleep|loadDynlib|loadPlugin|lean_load_dynlib|lean_load_plugin|"
    r"lean_dynlib_load|lean_dynlib_get|lean_dynlib_symbol_run_as_init|"
    r"includeStr)"
    r"(?![A-Za-z0-9_'])"
)
# Banned tactic configuration flags (`decide +native`, `decide +kernel`,
# `decide (config := { native := true })`).
BANNED_USER_TACTIC_FLAGS_RE = re.compile(
    r"\+\s*(native|kernel)(?![A-Za-z0-9_'])"
    r"|(?<![A-Za-z0-9_'])(config|native|kernel)\s*:=(?!=)"
)
BANNED_USER_HASH_COMMAND_RE = re.compile(r"#[A-Za-z_]")
BANNED_USER_ATTRIBUTE_RE = re.compile(
    r"(?<![A-Za-z0-9_'.])"
    r"(extern|implemented_by|init|builtin_init|builtin_[A-Za-z0-9_]*|export|"
    r"csimp|macro|command_elab|term_elab|tactic|env_linter)"
    r"(?![A-Za-z0-9_'])"
)

CONCRETE_REFUTE_MODULE = "Anneal.Diag.ConcreteRefute"
TOOLCHAIN_MODULE_ROOTS = frozenset({"Init", "Std", "Lean"})
# Compiled outputs copied from a sandbox output directory into the stage.
LEAN_OUTPUT_SUFFIXES = (
    ".olean",
    ".olean.server",
    ".olean.private",
    ".ir",
    ".ir.sig",
    ".ilean",
)
COMPILED_PROOF_SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean")
# Verdicts that show the specification is inadequate. Only these satisfy a
# suite case with `expect_adequate: false`; setup and infrastructure failures
# (`baseline_failed`, `spec_unlocked`, `crash_masquerade`, `*_error`, ...)
# never do.
SEMANTIC_INADEQUATE = frozenset(
    {"vacuous_spec_false_kill", "pre_vacuous", "mutant_verified"}
)
ARTIFACT_MARKER = ".audit-spec-case"

# `compilation` keys locating the (possibly mutated) program. Every other key
# changes semantics and must match the baseline. Defaults mirror
# `Compilation` in `trusted/cargo-anneal/src/verify.rs`.
COMPILATION_PROGRAM_KEYS = frozenset({"source_root", "crate_root", "source_files"})
COMPILATION_DEFAULTS: dict[str, Any] = {
    "crate_type": "lib",
    "panic": "unwind",
    "overflow_checks": False,
    "edition": "2024",
    "target": "x86_64-unknown-linux-gnu",
    "cfg": [],
    "env": {},
    "stdlib_crate": None,
}
DEFAULT_SPECIFICATION = "Spec.specs"
DEFAULT_THEOREM = "Proof.verify"
AUTHORED_ROLES = ("specification", "proof")
PROOF_SOURCE_KEYS = frozenset({"module", "path", "role"})

BWRAP_CANDIDATES = (Path("/usr/bin/bwrap"), Path("/bin/bwrap"))
_BWRAP_BASE_MOUNTS = (
    "--tmpfs", "/",
    "--dev", "/dev",
    "--proc", "/proc",
    "--tmpfs", "/tmp",
    # Not all of `/usr`: home directories may live under `/usr/local`.
    "--ro-bind", "/usr/lib", "/usr/lib",
    "--ro-bind-try", "/usr/lib64", "/usr/lib64",
    "--ro-bind", "/usr/bin", "/usr/bin",
    "--ro-bind-try", "/bin", "/bin",
    "--ro-bind-try", "/lib", "/lib",
    "--ro-bind-try", "/lib64", "/lib64",
    "--ro-bind-try", "/etc/ld.so.cache", "/etc/ld.so.cache",
    "--ro-bind-try", "/nix/store", "/nix/store",
)

# Runs in its own sandboxed `lean --run` process. It imports only compiled
# `.olean` files (toolchain first on the search path, `loadExts := false`,
# `level := .private`), so no user source is elaborated and no `[init]`
# callbacks run while the checked theorem's type, origin, and axiom closure are
# computed. Every non-sysroot constant in the closure is checked against Lean's
# reserved/kernel-accelerated namespaces (`TrustedBoundary.lean`), non-sysroot
# axioms/quotients/opaques are rejected, and the whole closure is replayed
# through the kernel in a fresh environment (`unsafe` and `partial` constants
# are rejected and never omitted).
AXIOM_INSPECTOR_SRC = """\
import Lean
open Lean

def auditReservedKernelRoots : List Name :=
  [`Nat, `String, `Char, `Bool, `Int, `Int8, `Int16, `Int32, `Int64, `ISize,
   `UInt8, `UInt16, `UInt32, `UInt64, `USize, `BitVec, `Float, `Float32,
   `ByteArray, `Subarray, `Array, `List, `Option, `Sum, `Prod, `Fin, `Subtype,
   `Eq, `HEq, `Quot, `Classical, `Lean, `Init, `Std, `Lake, `LeanExport,
   `LeanIR, `System, `IO, `Task, `Thunk, `Unit, `PUnit, `Empty, `PEmpty, `True,
   `False, `And, `Or, `Not, `Iff, `Exists, `Sigma, `PSigma, `Decidable,
   `Nonempty, `Ordering, `Rat, `Except, `EStateM, `StateM]

def auditKernelAcceleratedNames : List Name :=
  [`Nat.zero, `Nat.succ, `Nat.add, `Nat.sub, `Nat.mul, `Nat.pow, `Nat.gcd,
   `Nat.mod, `Nat.div, `Nat.beq, `Nat.ble, `Nat.land, `Nat.lor, `Nat.xor,
   `Nat.shiftLeft, `Nat.shiftRight, `String.ofList]

def auditHasCompoundName : Name → Bool
  | .str .anonymous _ | .num .anonymous _ | .anonymous => false
  | _ => true

def auditCollectAllMatchers (env : Environment) : NameSet := Id.run do
  let mut matchers : NameSet := {}
  for modIdx in Array.range env.header.moduleData.size do
    for entry in
        Lean.Meta.Match.Extension.extension.getModuleEntries env modIdx do
      matchers := matchers.insert entry.name
  return matchers

partial def auditIsUpstreamHelperRoot (env : Environment)
    (allMatchers : NameSet) (isOrigin : Name → Bool) (n userN : Name) : Bool :=
  if auditHasCompoundName userN && isOrigin userN then
    true
  else
    match n, userN with
    | .str rawParent _, .str userParent "splitter" =>
      (allMatchers.contains rawParent || allMatchers.contains userParent) &&
        auditIsUpstreamHelperRoot env allMatchers isOrigin rawParent userParent
    | .str rawParent _, .str userParent _ =>
      let isKnownSparse :=
        (Lean.Meta.getSparseCasesOnInfoCore env n).isSome ||
          (Lean.Meta.getSparseCasesOnInfoCore env userN).isSome
      let isKnownMatcher :=
        allMatchers.contains n || allMatchers.contains userN
      (isKnownSparse || isKnownMatcher) &&
        auditIsUpstreamHelperRoot env allMatchers isOrigin rawParent userParent
    | _, _ => false

def auditIsCompilerHelper (env : Environment) (allMatchers : NameSet)
    (isOrigin : Name → Bool) (ci : ConstantInfo) : Bool :=
  let n := ci.name
  let userN := privateToUserName n
  let hasParent := auditIsUpstreamHelperRoot env allMatchers isOrigin
  match ci, n, userN with
  | .thmInfo _, .str rawParent _, .str userParent suffix =>
    ((Lean.isReservedName env n || Lean.isReservedName env userN) &&
      hasParent rawParent userParent) ||
    ((allMatchers.contains rawParent || allMatchers.contains userParent) &&
      (suffix == "splitter" || Lean.Meta.isEqnReservedNameSuffix suffix ||
        Lean.Meta.Match.isCongrEqnReservedNameSuffix suffix) &&
      hasParent rawParent userParent)
  | .defnInfo _, .str rawParent _, .str userParent suffix =>
    isPrivateName n &&
      if suffix == "splitter" then
        (allMatchers.contains rawParent || allMatchers.contains userParent) &&
          hasParent rawParent userParent
      else if (Lean.Meta.getSparseCasesOnInfoCore env n).isSome ||
          (Lean.Meta.getSparseCasesOnInfoCore env userN).isSome then
        hasParent rawParent userParent
      else
        false
  | _, _, _ => false

def auditDeps (ci : ConstantInfo) : NameSet := Id.run do
  let mut s := ci.getUsedConstantsAsSet
  for c in ci.all do s := s.insert c
  match ci with
  | .inductInfo v =>
    for c in v.ctors do s := s.insert c
    for c in v.all do s := s.insert c
  | .ctorInfo v => s := s.insert v.induct
  | .recInfo v =>
    for c in v.all do s := s.insert c
    for r in v.rules do
      s := s.insert r.ctor
      for c in r.rhs.getUsedConstants do s := s.insert c
  -- The kernel needs `Eq` before it accepts `Quot` declarations.
  | .quotInfo _ => s := s.insert ``Eq
  | _ => pure ()
  return s

def auditFail (msg : String) : IO α := throw (IO.userError msg)

def auditModuleOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx.toNat]?

def auditCheckOrigin (env : Environment) (spec : String) : IO Name := do
  match spec.splitOn "@" with
  | [c, m] =>
    let cn := c.toName
    match auditModuleOf env cn with
    | some mod =>
      unless mod == m.toName do
        auditFail s!"{c} comes from module {mod}, expected {m}"
      pure cn
    | none => auditFail s!"{c} is not an imported constant"
  | _ => auditFail s!"malformed origin spec {spec}"

def main (args : List String) : IO Unit := do
  let libDir :: modStr :: declStr :: nonce :: mode :: rest := args
    | auditFail "usage: <libDir> <module> <decl> <nonce> <mode> <origins>..."
  let sysroot ← findSysroot
  let sysrootLib := sysroot / "lib" / "lean"
  searchPathRef.set [sysrootLib, System.FilePath.mk libDir]
  let env ← importModules #[{ module := modStr.toName }] {}
    (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private)
  unless env.header.modules.size == env.header.moduleData.size do
    auditFail "module/data array alignment failure"
  let mut sysrootMods : NameSet := {}
  let mut trustedMods : NameSet := {}
  for i in [:env.header.modules.size] do
    let m := env.header.modules[i]!.module
    let d := env.header.moduleData[i]!
    unless d.constNames == d.constants.map ConstantInfo.name do
      auditFail s!"invalid constant inventory in {m}"
    let mRoot := m.getRoot
    let inSysroot ← (Lean.modToFilePath sysrootLib m "olean").pathExists
    if inSysroot then
      unless mRoot == `Init || mRoot == `Std do
        auditFail s!"disallowed sysroot module {m}"
      sysrootMods := sysrootMods.insert m
    else
      if mRoot == `Init || mRoot == `Std || mRoot == `Lean || mRoot == `Lake then
        auditFail s!"non-sysroot module {m} uses reserved sysroot prefix"
      if m == `Trusted || mRoot == `Trusted then
        trustedMods := trustedMods.insert m
  for (k, c) in env.checked.get.constants do
    if k.isAnonymous || c.name.isAnonymous || k != c.name then
      auditFail s!"mismatched checked environment key {k} for {c.name}"
  let decl := declStr.toName
  let some ci := env.find? decl | auditFail s!"missing {declStr}"
  unless (ci matches .thmInfo _) && ci.levelParams.isEmpty do
    auditFail s!"{declStr} is not a universe-monomorphic theorem"
  unless auditModuleOf env decl == some modStr.toName do
    auditFail s!"{declStr} is not declared in {modStr}"
  let expected ← match mode, rest with
    | "not_claim", [claim] => do
      let c ← auditCheckOrigin env claim
      pure (mkApp (mkConst ``Not) (mkConst c))
    | "app2", [f, a, b] => do
      let fc ← auditCheckOrigin env f
      let ac ← auditCheckOrigin env a
      let bc ← auditCheckOrigin env b
      pure (mkApp2 (mkConst fc) (mkConst ac) (mkConst bc))
    | "nv_claim", [claimConst, specOrigin, progOrigin] => do
      let cc ← auditCheckOrigin env claimConst
      let sc ← auditCheckOrigin env specOrigin
      let pc ← auditCheckOrigin env progOrigin
      let some claimCi := env.find? cc | auditFail s!"missing {claimConst}"
      unless claimCi matches .defnInfo _ do
        auditFail s!"{claimConst} is not a definition"
      let used := claimCi.getUsedConstantsAsSet
      unless used.contains sc do
        auditFail s!"{claimConst} does not reference {specOrigin}"
      unless used.contains pc do
        auditFail s!"{claimConst} does not reference {progOrigin}"
      let specMod := ((specOrigin.splitOn "@").drop 1).headD "" |>.toName
      for u in used do
        match auditModuleOf env u with
        | some mod =>
          let root := mod.getRoot
          let ok := (sysrootMods.contains mod && root == `Init) ||
            trustedMods.contains mod || mod == `Captured || mod == specMod
          unless ok do
            auditFail s!"{claimConst} references untrusted {u} from {mod}"
        | none => auditFail s!"{claimConst} references non-imported {u}"
      pure (mkConst cc)
    | _, _ => auditFail s!"unknown mode {mode}"
  unless ci.type == expected do
    auditFail s!"{declStr} has unexpected type {ci.type}"
  let allMatchers := auditCollectAllMatchers env
  let isSysConst (k : Name) : Bool :=
    match auditModuleOf env k with
    | some m => sysrootMods.contains m
    | none => false
  let isTrustedConst (k : Name) : Bool :=
    match auditModuleOf env k with
    | some m => trustedMods.contains m
    | none => false
  let mut visited : NameSet := {}
  let mut closure : Std.HashMap Name ConstantInfo := {}
  let mut axioms : Array Name := #[]
  let mut stack : List Name := [decl]
  repeat
    match stack with
    | [] => break
    | n :: tl =>
      stack := tl
      if visited.contains n then continue
      visited := visited.insert n
      if n.isAnonymous then auditFail "anonymous constant in closure"
      let some c := env.find? n | auditFail s!"dangling constant {n}"
      unless c.name == n do
        auditFail s!"constant key {n} differs from ConstantInfo.name {c.name}"
      let some mod := auditModuleOf env n
        | auditFail s!"constant {n} has no defining module"
      let isSys := sysrootMods.contains mod
      if c.isUnsafe || c.isPartial then
        auditFail s!"unsafe or partial constant {n} in {mod}"
      if c.hasValue true && (c.value? true).isNone then
        auditFail s!"missing stored body for {n} in {mod}"
      if c matches .axiomInfo _ then
        unless isSys && (mod == `Init.Prelude || mod == `Init.Core) do
          auditFail s!"non-foundation axiom {n} in {mod}"
        axioms := axioms.push n
      if c matches .quotInfo _ then
        unless isSys && (mod == `Init.Prelude || mod == `Init.Core) &&
            (n == ``Quot || n == ``Quot.mk ||
             n == ``Quot.lift || n == ``Quot.ind) do
          auditFail s!"unauthorized quotient primitive {n} in {mod}"
      if !isSys then
        if c matches .opaqueInfo _ then
          auditFail s!"non-sysroot opaque constant {n} in {mod}"
        let userName := privateToUserName n
        let userRoot := userName.getRoot
        if !trustedMods.contains mod && userRoot == `Trusted &&
            !auditIsCompilerHelper env allMatchers isTrustedConst c then
          auditFail s!"non-Trusted module {mod} cannot declare {n} in Trusted"
        if auditKernelAcceleratedNames.contains userName ||
            (auditReservedKernelRoots.contains userRoot &&
              !auditIsCompilerHelper env allMatchers isSysConst c) then
          auditFail (s!"non-sysroot module {mod} cannot declare {n} " ++
            s!"in reserved kernel namespace {userRoot}")
      closure := closure.insert n c
      for d in auditDeps c do
        unless visited.contains d do stack := d :: stack
  let kenv ← (← mkEmptyEnvironment).toKernelEnv.replay closure
  for (n, _) in closure.toList do
    unless (kenv.find? n).isSome do
      auditFail s!"kernel replay did not admit {n}"
  let names := axioms.qsort (·.toString < ·.toString) |>.map (·.toString)
  IO.println s!"AUDIT_SPEC_AXIOMS:{nonce}:{(toJson names).compress}"
"""
