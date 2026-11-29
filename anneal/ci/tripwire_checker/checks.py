# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Tree, Phase-0 diff, Phase-1 cleanup, and test-binding policy checks."""

from __future__ import annotations

import ast
from collections import Counter
import datetime
import json
from pathlib import Path
import posixpath
import re
import tomllib

from tripwire_checker.parsers import (
    MUTABLE_END_MARKER, MUTABLE_START_MARKER, cfg_disallows_ci,
    extract_mutable_fence_helpers, find_matching_delimiter, find_rust_attributes,
    find_rust_item_end, normalize_rust_attr, parse_comment_tripwires,
    parse_rust_tripwires, scan_rust_tokens,
)
from tripwire_checker.repo_view import (
    BUG_ID_RE, DATE_RE, PHASE0_TEST_FILE_RE,
    PUBLIC_ISSUE_URL_RE, REGRESSION_TEST_RE, TRIPWIRES_REL, TRUSTED_DIR_REL,
    VALID_BUG_STATUSES, FilesystemRepoView, GitRevRepoView, PolicyReport,
    RepoView, TripwireEntry, git_changed_files, is_lean_mir_semantics_rel,
)


_REFUSAL_SIGNALS = (
    "unsupported", "Unsupported", "CaptureRefused", "FaultKind",
    ".fault", "is_err()", "unwrap_err()", "expect_err(", "status.code()", "returncode",
)
_FN_QUALIFIERS_RE = re.compile(
    r'^(?:\s*(?:pub(?:\s*\([^()]*\))?|default|const|async|unsafe|extern(?:\s*"[^"]*")?))*\s*$'
)


def _iter_assigned_or_deleted_names(stmt: ast.stmt) -> set[str]:
    """Return simple variable/definition names bound or deleted by `stmt`."""
    names: set[str] = set()
    if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
        names.add(stmt.name)
    elif isinstance(stmt, ast.Assign):
        for tgt in stmt.targets:
            names.update(n.id for n in ast.walk(tgt) if isinstance(n, ast.Name))
    elif isinstance(stmt, (ast.AnnAssign, ast.AugAssign)):
        names.update(n.id for n in ast.walk(stmt.target) if isinstance(n, ast.Name))
    elif isinstance(stmt, ast.Delete):
        for tgt in stmt.targets:
            if isinstance(tgt, ast.Name):
                names.add(tgt.id)
    elif isinstance(stmt, (ast.Import, ast.ImportFrom)):
        for alias in stmt.names:
            names.add(alias.asname or alias.name.split(".", 1)[0])
    return names


def _iter_attr_mutations(stmt: ast.stmt) -> set[tuple[str, str]]:
    """Return `(obj, attr)` targets assigned or deleted directly by `stmt`."""
    muts: set[tuple[str, str]] = set()
    targets: list[ast.expr] = []
    if isinstance(stmt, ast.Assign):
        targets.extend(stmt.targets)
    elif isinstance(stmt, (ast.AnnAssign, ast.AugAssign)):
        targets.append(stmt.target)
    elif isinstance(stmt, ast.Delete):
        targets.extend(stmt.targets)
    for tgt in targets:
        if isinstance(tgt, ast.Attribute) and isinstance(tgt.value, ast.Name):
            muts.add((tgt.value.id, tgt.attr))
    return muts


def _iter_scope_stmts(stmts: list[ast.stmt]):
    """Yield statements at the current lexical scope without entering defs."""
    for stmt in stmts:
        yield stmt
        for branch_attr in ("body", "orelse", "finalbody"):
            sub = getattr(stmt, branch_attr, None)
            if isinstance(sub, list) and not isinstance(
                stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)
            ):
                yield from _iter_scope_stmts(sub)
        if isinstance(stmt, ast.Try):
            for handler in stmt.handlers:
                yield from _iter_scope_stmts(handler.body)
        if isinstance(stmt, ast.Match):
            for case in stmt.cases:
                yield from _iter_scope_stmts(case.body)


def _glob_covers_path(job: dict[str, object], target_dir: str) -> bool:
    """Return True if `job.inputs` has an `anneal/**` glob not excluding `target_dir`."""
    prefix = target_dir.rstrip("/")
    blocked_roots = [prefix, f"{prefix}/", "anneal/*", "anneal/**"]
    parent = posixpath.dirname(prefix)
    if parent != "anneal":
        blocked_roots.extend((f"{parent}/*", f"{parent}/**"))
    for inp in job.get("inputs", []):
        if not isinstance(inp, dict) or inp.get("kind") != "glob":
            continue
        inc = inp.get("include", [])
        exc = [str(x) for x in inp.get("exclude", [])]
        if "anneal/**" in inc and not any(
            ex == prefix
            or ex.startswith(f"{prefix}/")
            or (ex.endswith("/**") and f"{prefix}/".startswith(ex[:-2]))
            or ex in blocked_roots
            for ex in exc
        ):
            return True
    return False


def _check_ci_wiring(
    view: RepoView, *, kind: str, crate_member: str | None = None
) -> str | None:
    """When CI config exists in `view`, verify the target test suite runs."""
    ci_toml_rel, run_sh_rel = "ci/checks.toml", "anneal/ci/run_anneal_check.sh"
    ok_toml, err_toml = view.is_regular_file(ci_toml_rel)
    ok_sh, err_sh = view.is_regular_file(run_sh_rel)
    for ok_f, err_f in ((ok_toml, err_toml), (ok_sh, err_sh)):
        if not ok_f and err_f and "missing regular file" not in err_f:
            return err_f
    if not ok_toml and not ok_sh:
        return None
    if not ok_toml or not ok_sh:
        return err_toml if not ok_toml else err_sh
    ci_text = view.read_text(ci_toml_rel)
    sh_text = view.read_text(run_sh_rel)
    if ci_text is None or sh_text is None:
        return f"unable to read {ci_toml_rel} or {run_sh_rel}"
    try:
        checks = {
            c.get("id"): c
            for c in tomllib.loads(ci_text).get("checks", [])
            if isinstance(c, dict)
        }
    except tomllib.TOMLDecodeError as exc:
        return f"{ci_toml_rel}: invalid TOML: {exc}"

    if kind == "rust":
        job = checks.get("anneal-ws-test")
        if not isinstance(job, dict) or job.get("command") != ["./ci/run_anneal_check.sh", "ws-test"]:
            return f"{ci_toml_rel}: anneal-ws-test missing ws-test command"
        crate_dir = f"anneal/{crate_member}" if crate_member else "anneal/tests"
        if not _glob_covers_path(job, crate_dir):
            return f"{ci_toml_rel}: anneal-ws-test inputs omit or exclude {crate_dir}"
        m = re.search(r"^\s*ws-test\)\n(.*?)^\s*;;", sh_text, re.MULTILINE | re.DOTALL)
        if m is None or "cargo nextest run --workspace" not in m.group(1):
            return f"{run_sh_rel}: ws-test does not run `cargo nextest run --workspace`"
        return None

    job = checks.get("anneal-ci-tests")
    if not isinstance(job, dict) or job.get("command") != ["./ci/run_anneal_check.sh", "ci-tests"]:
        return f"{ci_toml_rel}: anneal-ci-tests missing ci-tests command"
    if not _glob_covers_path(job, "anneal/ci"):
        return f"{ci_toml_rel}: anneal-ci-tests inputs omit or exclude anneal/ci"
    m = re.search(r"^\s*ci-tests\)\n(.*?)^\s*;;", sh_text, re.MULTILINE | re.DOTALL)
    if m is None or "unittest discover -s ci -p 'test_*.py'" not in m.group(1):
        return f"{run_sh_rel}: ci-tests does not run `unittest discover -s ci -p 'test_*.py'`"
    return None


def collect_repo_tripwires(view: RepoView) -> tuple[list[TripwireEntry], list[str]]:
    """Collect and syntax-validate all tripwires across `anneal/trusted/`."""
    ok, err = view.is_regular_file(TRIPWIRES_REL)
    if not ok: return [], [err or f"missing {TRIPWIRES_REL}"]
    if (tw_text := view.read_text(TRIPWIRES_REL)) is None: return [], [f"unable to read {TRIPWIRES_REL}"]
    entries, errors = parse_rust_tripwires(tw_text, TRIPWIRES_REL)
    for rel in view.list_files(TRUSTED_DIR_REL, (".rs", ".lean")):
        ok_f, err_f = view.is_regular_file(rel)
        if not ok_f: errors.append(err_f or f"invalid trusted file {rel}")
        elif rel != TRIPWIRES_REL:
            if (txt := view.read_text(rel)) is None: errors.append(f"unable to read {rel}")
            else:
                cmt_entries, cmt_errs = parse_comment_tripwires(txt, rel)
                entries.extend(cmt_entries); errors.extend(cmt_errs)
    return entries, errors


def _validate_entry_fields(entry: TripwireEntry) -> list[str]:
    errors, src = [], f"{entry.source_path} ({entry.bug_id or 'unnamed'})"
    if not BUG_ID_RE.fullmatch(entry.bug_id): errors.append(f"{src}: invalid canonical bug_id {entry.bug_id!r}")
    if entry.is_synthetic_selftest:
        if entry.issue != "selftest": errors.append(f"{src}: selftest tripwire must set issue='selftest'")
    elif not PUBLIC_ISSUE_URL_RE.fullmatch(entry.issue):
        errors.append(f"{src}: invalid issue {entry.issue!r}; expected google/zerocopy URL")
    for fn in ("owner", "scope", "rationale"):
        if not getattr(entry, fn).strip(): errors.append(f"{src}: missing or empty `{fn}`")
    if not DATE_RE.fullmatch(entry.added_date): errors.append(f"{src}: invalid added_date {entry.added_date!r}")
    else:
        try: datetime.date.fromisoformat(entry.added_date)
        except ValueError: errors.append(f"{src}: non-calendar added_date {entry.added_date!r}")
    if REGRESSION_TEST_RE.fullmatch(entry.regression_test) is None:
        errors.append(f"{src}: invalid regression_test {entry.regression_test!r}")
    return errors


def _check_cargo_test_executed(view: RepoView, rel_path: str) -> str | None:
    parts = Path(rel_path).parts
    if len(parts) < 5 or parts[0] != "anneal" or parts[1] != "tests" or parts[3] != "tests":
        return f"{rel_path}: Rust test must live under anneal/tests/<crate>/tests/"
    if (ws_text := view.read_text("anneal/Cargo.toml")) is None:
        return f"{rel_path}: missing or unreadable workspace manifest anneal/Cargo.toml"
    try:
        ws = tomllib.loads(ws_text).get("workspace", {})
    except tomllib.TOMLDecodeError as exc:
        return f"anneal/Cargo.toml: invalid TOML: {exc}"
    crate_member = f"tests/{parts[2]}"
    members = {posixpath.normpath(str(m)) for m in ws.get("members", [])}
    excluded = {posixpath.normpath(str(m)) for m in ws.get("exclude", [])}
    if crate_member not in members or crate_member in excluded:
        return f"{rel_path}: crate {crate_member} is not an active anneal/Cargo.toml workspace member"
    if ci_err := _check_ci_wiring(view, kind="rust", crate_member=crate_member):
        return f"{rel_path}: {ci_err}"

    cargo_rel = f"anneal/tests/{parts[2]}/Cargo.toml"
    if (cargo_text := view.read_text(cargo_rel)) is None:
        return f"{rel_path}: missing crate manifest {cargo_rel}"
    try:
        data = tomllib.loads(cargo_text)
    except tomllib.TOMLDecodeError as exc:
        return f"{cargo_rel}: invalid TOML: {exc}"
    autotests = data.get("package", {}).get("autotests", True)
    sub_rel = posixpath.normpath("/".join(parts[3:]))
    is_sub_main = len(parts) == 6 and parts[5] == "main.rs"
    is_auto_layout = (len(parts) == 5) or is_sub_main
    auto_name = parts[4] if is_sub_main else (Path(parts[4]).stem if len(parts) == 5 else None)
    explicit: list[dict[str, object]] = []
    name_redirected = False
    for t in data.get("test", []):
        if not isinstance(t, dict):
            continue
        t_name = t.get("name") if isinstance(t.get("name"), str) else None
        if isinstance(t.get("path"), str):
            norm_p = posixpath.normpath(t["path"])
            if posixpath.isabs(norm_p) or norm_p == ".." or norm_p.startswith("../"):
                return f"{cargo_rel}: invalid [[test]] path {t['path']!r}"
            matches_this = norm_p == sub_rel
            if not matches_this and is_auto_layout and t_name == auto_name:
                name_redirected = True
        elif t_name is not None:
            matches_this = is_auto_layout and sub_rel in (
                f"tests/{t_name}.rs",
                f"tests/{t_name}/main.rs",
            )
        else:
            matches_this = False
        if matches_this:
            if t.get("test") is False:
                return f"{rel_path}: Cargo [[test]] test=false disables execution"
            if t.get("harness") is False:
                return f"{rel_path}: custom harness=false forbidden"
            if t.get("required-features"):
                return f"{rel_path}: required-features disables unconditional CI run"
            explicit.append(t)
    if explicit:
        return None
    if bool(autotests) and is_auto_layout and not name_redirected:
        return None
    return f"{rel_path}: Cargo test target not registered for unconditional run in {cargo_rel}"


def _enclosing_delimiters(code_ns: str, pos: int) -> list[tuple[str, int]]:
    stack: list[tuple[str, int]] = []
    match = {")": "(", "]": "[", "}": "{"}
    for i in range(pos):
        ch = code_ns[i]
        if ch in ("(", "[", "{"): stack.append((ch, i))
        elif (op := match.get(ch)) and stack and stack[-1][0] == op: stack.pop()
    return stack


def _strip_leading_attrs(hdr: str) -> str:
    s = hdr.lstrip()
    while s.startswith("#"):
        if (b := s.find("[")) == -1 or (eb := find_matching_delimiter(s, b)) is None: break
        s = s[eb + 1 :].lstrip()
    return s


def _extract_rust_test_fn(text: str, rel_path: str, fn_name: str) -> tuple[str | None, str | None]:
    scanned = scan_rust_tokens(text)
    code_ns = scanned.code_no_strings_or_comments
    attrs = find_rust_attributes(code_ns, scanned.code_no_comments)
    disallowed_items = []
    for s, e, inner, is_inner in attrs:
        if dis := cfg_disallows_ci(inner):
            if is_inner:
                return None, f"{rel_path}: inner attribute {dis} may disable CI tests"
            disallowed_items.append((s, find_rust_item_end(code_ns, e) or len(code_ns), dis))

    matches = list(re.compile(rf"\bfn\s+{re.escape(fn_name)}\s*\(").finditer(code_ns))
    if len(matches) != 1:
        return None, f"{rel_path}: {'missing test function' if not matches else 'duplicate definitions of'} `{fn_name}`"
    fn_pos = matches[0].start()
    lparen_idx = matches[0].end() - 1
    rparen_idx = find_matching_delimiter(code_ns, lparen_idx)
    if rparen_idx is None:
        return None, f"{rel_path}: unterminated signature for `{fn_name}`"
    brace_idx: int | None = None
    dp = db = 0
    for idx in range(rparen_idx + 1, len(code_ns)):
        ch = code_ns[idx]
        if ch == "(":
            dp += 1
        elif ch == ")" and dp > 0:
            dp -= 1
        elif ch == "[":
            db += 1
        elif ch == "]" and db > 0:
            db -= 1
        elif ch == "{" and dp == 0 and db == 0:
            brace_idx = idx
            break
        elif ch == ";" and dp == 0 and db == 0:
            break
    end_idx = None if brace_idx is None else find_matching_delimiter(code_ns, brace_idx)
    if brace_idx is None or end_idx is None:
        return None, f"{rel_path}: unterminated body for `{fn_name}`"

    for ds, de, dis in disallowed_items:
        if ds <= fn_pos < de:
            return None, f"{rel_path}::{fn_name}: enclosed by {dis}"
        if fn_pos <= ds <= end_idx:
            return None, f"{rel_path}::{fn_name}: body contains conditional {dis}"
    for dch, b_idx in _enclosing_delimiters(code_ns, fn_pos):
        if dch != "{":
            return None, f"{rel_path}::{fn_name}: enclosed by `{dch}` macro/expression"
        prev = max(code_ns.rfind(";", 0, b_idx), code_ns.rfind("{", 0, b_idx), code_ns.rfind("}", 0, b_idx))
        hdr = _strip_leading_attrs(code_ns[prev + 1 : b_idx].strip())
        if not re.fullmatch(r"(?:pub(?:\s*\([^)]*\))?\s+)?mod\s+[A-Za-z_][A-Za-z0-9_]*", hdr):
            return None, f"{rel_path}::{fn_name}: nested inside non-mod block or macro"

    attached: list[str] = []
    cur_start: int | None = None
    for s, e, inner, is_inner in reversed(attrs):
        if is_inner or e > fn_pos:
            continue
        if cur_start is None:
            if _FN_QUALIFIERS_RE.fullmatch(code_ns[e:fn_pos]):
                attached.append(normalize_rust_attr(inner))
                cur_start = s
        elif not code_ns[e:cur_start].strip():
            attached.append(normalize_rust_attr(inner))
            cur_start = s
    if not any(a == "test" or a.endswith("::test") for a in attached):
        return None, f"{rel_path}::{fn_name}: missing #[test] attribute"
    for a in attached:
        if re.search(r"(?:^|::)(?:ignore|should_panic)\b", a):
            return None, f"{rel_path}::{fn_name}: forbidden #[{a}] attribute"
        if dis := cfg_disallows_ci(a):
            return None, f"{rel_path}::{fn_name}: disabled by {dis}"
    return text[fn_pos : end_idx + 1], None


def _has_py_skip(node: ast.AST) -> bool:
    for sub in ast.walk(node):
        if (isinstance(sub, ast.Call) and isinstance(sub.func, ast.Attribute) and sub.func.attr == "skipTest") or (
            isinstance(sub, ast.Raise) and sub.exc is not None and "SkipTest" in ast.unparse(sub.exc)
        ):
            return True
    return False


def _extract_python_test_fn(text: str, rel_path: str, fn_name: str) -> tuple[ast.FunctionDef | None, str | None, str | None]:
    if not fn_name.startswith("test"):
        return None, None, f"{rel_path}::{fn_name}: unittest method name must start with `test`"
    try:
        tree = ast.parse(text, filename=rel_path)
    except (SyntaxError, RecursionError) as exc:
        return None, None, f"{rel_path}: Python parse error: {exc}"
    found: list[tuple[ast.ClassDef, ast.FunctionDef]] = []
    for stmt in _iter_scope_stmts(tree.body):
        if "load_tests" in _iter_assigned_or_deleted_names(stmt):
            return None, None, f"{rel_path}: module-level `load_tests` overrides unittest discovery"
        if isinstance(stmt, ast.FunctionDef) and stmt.name == "setUpModule" and _has_py_skip(stmt):
            return None, None, f"{rel_path}: `setUpModule` calls skip/SkipTest"
        if not isinstance(stmt, ast.ClassDef) and _has_py_skip(stmt):
            return None, None, f"{rel_path}: module-level statement calls skip/SkipTest"

    for cls in tree.body:
        if isinstance(cls, ast.ClassDef) and any(
            (isinstance(b, ast.Name) and b.id == "TestCase") or (isinstance(b, ast.Attribute) and b.attr == "TestCase")
            for b in cls.bases
        ):
            if any("skip" in (dl := ast.unparse(d).lower()) or "expectedfailure" in dl for d in cls.decorator_list):
                return None, None, f"{rel_path}: TestCase `{cls.name}` carries skip/expectedFailure"
            cls_fn_hits = 0
            for item in _iter_scope_stmts(cls.body):
                if isinstance(item, (ast.Assign, ast.AnnAssign, ast.AugAssign)) and "__unittest_skip__" in _iter_assigned_or_deleted_names(item):
                    return None, None, f"{rel_path}: `{cls.name}` sets __unittest_skip__"
                if isinstance(item, ast.FunctionDef) and item.name in ("setUp", "setUpClass") and _has_py_skip(item):
                    return None, None, f"{rel_path}: `{cls.name}.{item.name}` calls skip/SkipTest"
                if isinstance(item, ast.FunctionDef) and item.name == fn_name:
                    if item not in cls.body:
                        return None, None, f"{rel_path}::{fn_name}: unittest method conditionally defined"
                    found.append((cls, item))
                    cls_fn_hits += 1
                elif cls_fn_hits and fn_name in _iter_assigned_or_deleted_names(item):
                    return None, None, f"{rel_path}: `{cls.name}.{fn_name}` overwritten or deleted"
    if len(found) != 1:
        return None, None, f"{rel_path}: {'missing' if not found else 'duplicate'} unittest method `{fn_name}`"
    cls, fn = found[0]
    for stmt in _iter_scope_stmts(tree.body):
        if stmt is not cls and cls.name in _iter_assigned_or_deleted_names(stmt):
            if isinstance(stmt, ast.Delete):
                return None, None, f"{rel_path}: TestCase `{cls.name}` deleted after definition"
            return None, None, f"{rel_path}: TestCase `{cls.name}` reassigned or shadowed"
        for obj, attr in _iter_attr_mutations(stmt):
            if obj == cls.name and attr in (fn_name, "__unittest_skip__"):
                return None, None, f"{rel_path}: `{cls.name}.{attr}` mutated at module scope"
    if any("skip" in (dl := ast.unparse(d).lower()) or "expectedfailure" in dl for d in fn.decorator_list):
        return None, None, f"{rel_path}::{fn_name}: skip/expectedFailure decorator forbidden"
    try:
        if _has_py_skip(fn):
            return None, None, f"{rel_path}::{fn_name}: skip/SkipTest forbidden"
    except RecursionError as exc:
        return None, None, f"{rel_path}::{fn_name}: AST walk recursion overflow: {exc}"
    tokens = [
        s for n in ast.walk(fn)
        for s in (
            [n.value] if isinstance(n, ast.Constant) and isinstance(n.value, str)
            else [n.id] if isinstance(n, ast.Name)
            else [n.attr, f".{n.attr}"] if isinstance(n, ast.Attribute) else []
        )
    ]
    return fn, " ".join(tokens), None


def _has_phase1_unsupported_refusal(body_text: str, code_ns: str | None) -> bool:
    """Return True if a Phase-1 test still asserts `unsupported` / `FaultKind` refusal."""
    if re.search(
        r'==\s*"unsupported"|"unsupported"\s*==|'
        r'\.(?:contains|starts_with|ends_with)\s*\(\s*"unsupported"\s*\)|'
        r'\.fault\s+\.unsupported\b|'
        r'\bFaultKind(?:\.|::)[Uu]nsupported\b',
        body_text,
    ):
        return True
    if code_ns is None:
        return False
    for am in re.finditer(r"\b(?:debug_)?assert_eq\s*!\s*\(", code_ns):
        rparen = find_matching_delimiter(code_ns, am.end() - 1)
        call_src = body_text[am.start() : (rparen + 1 if rparen is not None else len(body_text))]
        if '"unsupported"' in call_src or re.search(r"\bFaultKind(?:\.|::)[Uu]nsupported\b", call_src):
            return True
    return False


def _validate_regression_test(view: RepoView, entry: TripwireEntry, *, phase: str) -> list[str]:
    if (m := REGRESSION_TEST_RE.fullmatch(entry.regression_test)) is None:
        return [f"{entry.source_path} ({entry.bug_id or 'unnamed'}): invalid regression_test {entry.regression_test!r}"]
    rel_path, fn_name = m.group(1), m.group(2)
    ok, err = view.is_regular_file(rel_path)
    if not ok:
        return [f"{entry.regression_test}: {err}"]
    if (text := view.read_text(rel_path)) is None:
        return [f"{entry.regression_test}: unable to read {rel_path}"]
    is_py = rel_path.endswith(".py")
    if is_py and entry.layer in ("static_capture", "runtime_semantics"):
        return [f"{entry.regression_test}: layer {entry.layer!r} requires a Cargo Rust test under anneal/tests/"]

    fn_node: ast.FunctionDef | None = None
    rs_code_ns: str | None = None
    if is_py:
        if ci_err := _check_ci_wiring(view, kind="python"):
            return [f"{entry.regression_test}: {ci_err}"]
        fn_node, body_text, py_err = _extract_python_test_fn(text, rel_path, fn_name)
        if py_err or fn_node is None or body_text is None:
            return [py_err or f"{entry.regression_test}: missing test"]
        has_assert = any(
            isinstance(n, ast.Assert) or (isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and n.func.attr.startswith("assert"))
            for n in ast.walk(fn_node)
        )
    else:
        if cargo_err := _check_cargo_test_executed(view, rel_path):
            return [cargo_err]
        fn_src, rs_err = _extract_rust_test_fn(text, rel_path, fn_name)
        if rs_err or fn_src is None:
            return [rs_err or f"{entry.regression_test}: missing test"]
        rs_scan = scan_rust_tokens(fn_src)
        rs_code_ns = rs_scan.code_no_strings_or_comments
        body_text = rs_scan.code_no_comments
        has_assert = bool(re.search(r"\bassert(?:_eq|_ne|_matches)?\s*!", rs_code_ns))

    if not has_assert:
        return [f"{entry.regression_test}: regression test has zero active assertions"]
    if phase == "phase0":
        has_bug = (
            any(isinstance(n, ast.Constant) and isinstance(n.value, str) and entry.bug_id in n.value for n in ast.walk(fn_node))
            if is_py and fn_node is not None else entry.bug_id in body_text
        )
        if not has_bug:
            return [f"{entry.regression_test}: active Phase-0 test must reference {entry.bug_id!r}"]
        if not any(tok in body_text for tok in _REFUSAL_SIGNALS):
            return [f"{entry.regression_test}: active Phase-0 test must assert capture/audit refusal"]
    else:
        tag = f"[PHASE0_TRIPWIRE:{entry.bug_id}]"
        if tag in body_text:
            return [f"{entry.regression_test}: Phase-1 test still asserts {tag!r} refusal"]
        # `trusted_comment` CLI tests may retain permanent exit-code assertions.
        if entry.layer != "trusted_comment" and _has_phase1_unsupported_refusal(body_text, rs_code_ns):
            return [f"{entry.regression_test}: Phase-1 test still asserts unsupported refusal"]
    return []


def load_known_bugs(path: Path) -> tuple[list[dict[str, object]], list[str]]:
    """Load JSON list, `{'known_bugs': [...]}` dict, or JSONL known-bug ledger."""
    if path.is_symlink(): return [], [f"known-bugs symlink forbidden: {path}"]
    try: stripped = path.read_text(encoding="utf-8").strip()
    except (OSError, UnicodeDecodeError) as exc: return [], [f"unable to read known-bugs file {path}: {exc}"]
    if not stripped: return [], []
    records: list[object] = []
    if stripped.startswith("["):
        try: parsed = json.loads(stripped)
        except (json.JSONDecodeError, RecursionError) as exc: return [], [f"{path}: invalid JSON list: {exc}"]
        if not isinstance(parsed, list): return [], [f"{path}: expected JSON list"]
        records = parsed
    elif stripped.startswith("{"):
        try: obj = json.loads(stripped)
        except (json.JSONDecodeError, RecursionError): obj = None
        if isinstance(obj, dict) and isinstance(obj.get("known_bugs"), list): records = obj["known_bugs"]
        elif isinstance(obj, dict) and "bug_id" in obj: records = [obj]
        elif obj is not None: return [], [f"{path}: expected 'known_bugs' list or bug record object"]
        else:
            for lno, line in enumerate(stripped.splitlines(), 1):
                if line_s := line.strip():
                    try: records.append(json.loads(line_s))
                    except (json.JSONDecodeError, RecursionError) as exc: return [], [f"{path}:{lno}: invalid JSONL line: {exc}"]
    else: return [], [f"{path}: expected JSON list, JSONL, or {{'known_bugs': [...]}}"]

    out, errs = [], []
    for idx, rec in enumerate(records):
        if not isinstance(rec, dict): errs.append(f"{path}: record {idx} is not a JSON object")
        else:
            if not isinstance(st := rec.get("status"), str) or st not in VALID_BUG_STATUSES:
                errs.append(f"{path}: record {idx} has invalid status {st!r}")
            out.append(rec)
    return out, errs


def _entry_metadata_key(entry: TripwireEntry) -> tuple[object, ...]:
    """Return canonical deduplication key ignoring source file location."""
    return (
        entry.issue, entry.owner, entry.added_date, entry.scope,
        entry.rationale, entry.regression_test, entry.layer, entry.is_synthetic_selftest,
    )


def _run_tree_checks(
    view: RepoView, *, known_bugs_path: Path | None = None, strict_mitigated_link: bool = False
) -> tuple[PolicyReport, list[TripwireEntry]]:
    """Run `--mode tree` against `view` and return report plus parsed entries."""
    try:
        entries, errors = collect_repo_tripwires(view)
    except RuntimeError as exc:
        return PolicyReport(False, "tree", (str(exc),)), []
    first_by_id: dict[str, TripwireEntry] = {}
    seen_static_ids: set[str] = set()
    validated_keys: set[tuple[str, str]] = set()
    active_ids: list[str] = []
    selftest_ids: list[str] = []
    for e in entries:
        errors.extend(_validate_entry_fields(e))
        if e.layer == "static_capture":
            if e.bug_id in seen_static_ids or e.bug_id in first_by_id:
                errors.append(f"duplicate active bug_id {e.bug_id!r}")
            seen_static_ids.add(e.bug_id)
            first_by_id.setdefault(e.bug_id, e)
        else:
            if e.bug_id in seen_static_ids:
                errors.append(f"duplicate active bug_id {e.bug_id!r}")
            elif (prev := first_by_id.get(e.bug_id)) is not None:
                if _entry_metadata_key(prev) != _entry_metadata_key(e):
                    errors.append(f"conflicting metadata on repeated bug_id {e.bug_id!r}")
            else:
                first_by_id[e.bug_id] = e
        v_key = (e.bug_id, e.regression_test)
        if v_key not in validated_keys and REGRESSION_TEST_RE.fullmatch(e.regression_test):
            validated_keys.add(v_key)
            errors.extend(_validate_regression_test(view, e, phase="phase0"))
        target = selftest_ids if e.is_synthetic_selftest else active_ids
        if e.bug_id not in target:
            target.append(e.bug_id)
    if known_bugs_path is not None:
        records, kb_errs = load_known_bugs(known_bugs_path)
        errors.extend(kb_errs)
        for rec in records:
            bid, st = str(rec.get("bug_id", "")), rec.get("status")
            if st == "mitigated_phase0" and strict_mitigated_link and bid not in active_ids:
                errors.append(f"{known_bugs_path}: mitigated_phase0 {bid!r} lacks active tripwire")
            if st == "fixed" and bid in active_ids:
                errors.append(f"{known_bugs_path}: fixed bug {bid!r} still has active tripwire")
    return PolicyReport(
        ok=not errors, mode="tree", errors=tuple(errors),
        active_production_tripwires=tuple(sorted(active_ids)),
        synthetic_selftest_tripwires=tuple(sorted(selftest_ids)),
    ), entries


def check_tree(
    repo_root: Path, *, rev: str | None = None,
    known_bugs_path: Path | None = None, strict_mitigated_link: bool = False,
) -> PolicyReport:
    """Validate all Phase-0 tripwires and test bindings across `repo_root`."""
    view: RepoView = GitRevRepoView(repo_root, rev) if rev else FilesystemRepoView(repo_root)
    return _run_tree_checks(
        view, known_bugs_path=known_bugs_path, strict_mitigated_link=strict_mitigated_link
    )[0]


def check_phase0_diff(
    repo_root: Path, *, base: str | None, head: str | None = None,
    diff_files: list[str] | None = None, allow_runtime_semantics_fallback: bool = False,
) -> PolicyReport:
    """Ensure Phase-0 containment diffs stay strictly scoped and annotated."""
    if not base:
        return PolicyReport(False, "phase0-diff", ("--base is required for phase0-diff",))
    try:
        actual = git_changed_files(repo_root, base, head)
    except RuntimeError as exc:
        return PolicyReport(False, "phase0-diff", (str(exc),))
    if diff_files is not None and sorted(diff_files) != actual:
        return PolicyReport(
            False, "phase0-diff",
            (f"--diff-files {sorted(diff_files)!r} differs from Git diff {actual!r}",),
        )

    errors = [] if actual else ["phase0-diff found no changed files against base"]
    head_view: RepoView = GitRevRepoView(repo_root, head) if head else FilesystemRepoView(repo_root)
    base_view = GitRevRepoView(repo_root, base)
    used_runtime_fallback = False
    disallowed: list[str] = []
    edited_phase0_tests: list[str] = []
    mir_semantics_edited: list[str] = []
    for rel in actual:
        ok_f, err_f = head_view.is_regular_file(rel)
        if not ok_f:
            errors.append(err_f or f"non-regular changed file {rel}")
        if rel == TRIPWIRES_REL:
            continue
        if PHASE0_TEST_FILE_RE.fullmatch(rel):
            edited_phase0_tests.append(rel)
            continue
        if is_lean_mir_semantics_rel(rel):
            used_runtime_fallback = True
            mir_semantics_edited.append(rel)
            if not allow_runtime_semantics_fallback:
                disallowed.append(rel)
            continue
        disallowed.append(rel)
    if disallowed:
        errors.append(f"phase0-diff forbids non-tripwire file edits: {', '.join(disallowed)}")

    if TRIPWIRES_REL in actual:
        b_tw, h_tw = base_view.read_text(TRIPWIRES_REL) or "", head_view.read_text(TRIPWIRES_REL) or ""
        if all(m in txt for txt in (b_tw, h_tw) for m in (MUTABLE_START_MARKER, MUTABLE_END_MARKER)):
            if (b_tw.split(MUTABLE_START_MARKER, 1)[0] != h_tw.split(MUTABLE_START_MARKER, 1)[0]
                    or b_tw.split(MUTABLE_END_MARKER, 1)[1] != h_tw.split(MUTABLE_END_MARKER, 1)[1]):
                errors.append(f"{TRIPWIRES_REL}: phase0-diff may only edit inside PHASE 0 MUTABLE REGISTRY fences")
            base_helpers, b_herr = extract_mutable_fence_helpers(b_tw, TRIPWIRES_REL)
            head_helpers, h_herr = extract_mutable_fence_helpers(h_tw, TRIPWIRES_REL)
            if b_herr:
                errors.append(b_herr)
            if h_herr:
                errors.append(h_herr)
            if base_helpers is not None and head_helpers is not None:
                for h_key, h_body in sorted(base_helpers.items()):
                    if h_key not in head_helpers:
                        errors.append(
                            f"{TRIPWIRES_REL}: phase0-diff may not remove existing fence helper {h_key[0]} `{h_key[1]}`"
                        )
                    elif head_helpers[h_key] != h_body:
                        errors.append(
                            f"{TRIPWIRES_REL}: phase0-diff may not modify existing fence helper {h_key[0]} `{h_key[1]}`"
                        )
        else:
            errors.append(f"{TRIPWIRES_REL}: missing PHASE 0 MUTABLE REGISTRY fences")

    tree_rep, head_entries = _run_tree_checks(head_view)
    errors.extend(tree_rep.errors)
    try:
        base_entries, base_errs = collect_repo_tripwires(base_view)
    except RuntimeError as exc:
        return PolicyReport(False, "phase0-diff", (str(exc),))
    errors.extend(base_errs)

    base_prod = [e for e in base_entries if not e.is_synthetic_selftest]
    head_prod = [e for e in head_entries if not e.is_synthetic_selftest]
    base_ids = {e.bug_id for e in base_prod}
    head_ids = {e.bug_id for e in head_prod}
    if dropped := sorted(base_ids - head_ids):
        errors.append(f"phase0-diff may not delete active tripwires {dropped!r}; use phase1-cleanup")
    base_counts = Counter(base_prod)
    head_counts = Counter(head_prod)
    reported_mod: set[str] = set()
    for base_e, needed in base_counts.items():
        if base_e.bug_id in head_ids and head_counts[base_e] < needed and base_e.bug_id not in reported_mod:
            reported_mod.add(base_e.bug_id)
            errors.append(f"phase0-diff may not modify existing active tripwire {base_e.bug_id!r}")

    base_id_paths = {(e.bug_id, e.source_path) for e in base_prod}
    added_entries = [e for e in head_prod if (e.bug_id, e.source_path) not in base_id_paths]
    if TRIPWIRES_REL in actual and not any(e.source_path == TRIPWIRES_REL for e in added_entries):
        errors.append(f"{TRIPWIRES_REL}: phase0-diff edit must introduce at least one new active PHASE0_TRIPWIRE!")
    added_test_files = {
        e.regression_test.split("::", 1)[0] for e in added_entries if "::" in e.regression_test
    }
    for rel in edited_phase0_tests:
        if rel not in added_test_files:
            errors.append(
                f"{rel}: phase0-diff changed unbound test file without a newly added PHASE0_TRIPWIRE referencing it"
            )
    if used_runtime_fallback:
        annotated_mir = {e.source_path for e in added_entries if e.layer == "runtime_semantics"}
        if missing_mir := [rel for rel in mir_semantics_edited if rel not in annotated_mir]:
            errors.append(
                "Trusted/MirSemantics fallback edits require a new -- PHASE0_TRIPWIRE(...) "
                f"annotation in: {', '.join(missing_mir)}"
            )
    return PolicyReport(
        ok=not errors, mode="phase0-diff", errors=tuple(errors),
        active_production_tripwires=tree_rep.active_production_tripwires,
        synthetic_selftest_tripwires=tree_rep.synthetic_selftest_tripwires,
        isolated_tripwire_surface=not used_runtime_fallback and not disallowed and not errors,
        requires_full_semantic_review=used_runtime_fallback,
    )


def check_phase1_cleanup(
    repo_root: Path, *, base: str | None = None, head: str | None = None,
    resolved_bugs: list[str] | None = None, test_refs: dict[str, str] | None = None,
    known_bugs_path: Path | None = None,
) -> PolicyReport:
    """Verify resolved bug IDs leave zero trusted stubs and retain flipped tests."""
    head_view: RepoView = GitRevRepoView(repo_root, head) if head else FilesystemRepoView(repo_root)
    base_view = GitRevRepoView(repo_root, base) if base else None
    try:
        head_entries, errors = collect_repo_tripwires(head_view)
        head_active_ids = {e.bug_id for e in head_entries if not e.is_synthetic_selftest}

        base_map: dict[str, TripwireEntry] = {}
        if base_view is not None:
            base_entries, base_errs = collect_repo_tripwires(base_view)
            errors.extend(base_errs)
            base_map = {e.bug_id: e for e in base_entries if not e.is_synthetic_selftest}
    except RuntimeError as exc:
        return PolicyReport(False, "phase1-cleanup", (str(exc),))

    known_map: dict[str, tuple[str | None, str | None]] = {}
    known_fixed: set[str] = set()
    if known_bugs_path is not None:
        records, kb_errs = load_known_bugs(known_bugs_path)
        errors.extend(kb_errs)
        for rec in records:
            if bid := str(rec.get("bug_id", "")):
                rt, lay = rec.get("regression_test"), rec.get("layer")
                known_map[bid] = (rt if isinstance(rt, str) else None, lay if isinstance(lay, str) else None)
                if rec.get("status") == "fixed": known_fixed.add(bid)

    targets = set(resolved_bugs or ()) | {bid for bid in base_map if bid not in head_active_ids} | known_fixed
    if not targets: errors.append("phase1-cleanup found no resolved bug IDs (pass --base, --resolved-bug, or --known-bugs)")

    trusted_texts = {
        rel: txt for rel in head_view.list_files(TRUSTED_DIR_REL, (".rs", ".lean"))
        if head_view.is_regular_file(rel)[0] and (txt := head_view.read_text(rel)) is not None
    }
    for bid in sorted(targets):
        if not BUG_ID_RE.fullmatch(bid): errors.append(f"invalid resolved bug_id {bid!r}"); continue
        if bid in head_active_ids: errors.append(f"Phase-1 incomplete for {bid}: tripwire still active")
        for rel, full_txt in sorted(trusted_texts.items()):
            if bid in full_txt: errors.append(f"Phase-1 incomplete for {bid}: residual reference in {rel}")
        base_e = base_map.get(bid)
        known_rt, known_lay = known_map.get(bid, (None, None))
        override_rt = (test_refs or {}).get(bid)
        if base_e and known_rt and known_rt != base_e.regression_test:
            errors.append(f"{bid}: known_bugs regression_test {known_rt!r} conflicts with --base {base_e.regression_test!r}")
        auth_rt = base_e.regression_test if base_e else known_rt
        if auth_rt and override_rt and override_rt != auth_rt:
            errors.append(f"{bid}: --test-ref {override_rt!r} conflicts with authoritative {auth_rt!r}")
        if not (bound_rt := auth_rt or override_rt):
            errors.append(f"{bid}: missing regression test binding (--base, --known-bugs, or --test-ref)"); continue
        inferred_layer = (
            base_e.layer if base_e
            else (
                known_lay
                or ("trusted_comment" if bound_rt.split("::", 1)[0].endswith(".py") else "static_capture")
            )
        )
        syn = TripwireEntry(
            bug_id=bid, issue="", owner="", added_date="", scope="", rationale="",
            regression_test=bound_rt, layer=inferred_layer,
            is_synthetic_selftest=False, source_path=TRIPWIRES_REL,
        )
        errors.extend(_validate_regression_test(head_view, syn, phase="phase1"))
    return PolicyReport(
        ok=not errors, mode="phase1-cleanup", errors=tuple(errors),
        active_production_tripwires=tuple(sorted(head_active_ids)),
        synthetic_selftest_tripwires=tuple(sorted(e.bug_id for e in head_entries if e.is_synthetic_selftest)),
    )
