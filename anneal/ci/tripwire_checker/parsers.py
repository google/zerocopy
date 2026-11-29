# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Token-aware Rust and Lean parsers for Phase-0 tripwires and comments."""

from __future__ import annotations

from dataclasses import dataclass
import re

from tripwire_checker.repo_view import BUG_ID_INNER_RE, TripwireEntry, is_lean_mir_semantics_rel


MUTABLE_START_MARKER = "// === PHASE 0 MUTABLE REGISTRY START ==="
MUTABLE_END_MARKER = "// === PHASE 0 MUTABLE REGISTRY END ==="
_ALLOWED_CI_CFGS = frozenset({
    "test", "unix", 'target_os="linux"',
    'all(target_os="linux",target_arch="x86_64")', 'all(target_arch="x86_64",target_os="linux")',
})
_COMMENT_KEYS = frozenset({"bug_id", "issue", "owner", "added_date", "scope", "rationale", "regression_test"})
_MACRO_KEYS = _COMMENT_KEYS | frozenset({"activation", "predicate"})
_ACTIVE_SLICE_RE = re.compile(r"pub(?:\(crate\))?\s+const\s+ACTIVE_PHASE0_TRIPWIRES\s*:\s*&\s*\[\s*Phase0Tripwire\s*\]\s*=\s*&\[")
_MACRO_CALL_RE = re.compile(r"\bPHASE0_TRIPWIRE\s*!\s*([{\[(])")
_SYNTHETIC_DECL_RE = re.compile(
    r"(?:^|[;\n}])\s*(?:pub(?:\(crate\))?\s+)?const\s+(SYNTHETIC_DEMO(?:_CRATE)?_TRIPWIRE)\s*:\s*Phase0Tripwire\s*=\s*$", re.DOTALL
)
_SYNTHETIC_ALLOWED = {
    "SYNTHETIC_DEMO_TRIPWIRE": ("ITREE-DEMO-000000000001", "SYNTHETIC_DEMO_ENV_KEY", "SYNTHETIC_DEMO_ENV_VALUE"),
    "SYNTHETIC_DEMO_CRATE_TRIPWIRE": ("ITREE-DEMO_CRATE-000000000001", "SYNTHETIC_DEMO_ENV_KEY", "SYNTHETIC_DEMO_CRATE_ENV_VALUE"),
}
_RAW_STR_RE = re.compile(r'(?:br|cr|r)(?P<hashes>#*)"')
_CHAR_LIT_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F_]+\}|.)|[^'\\\n])'")
_LEAN_CHAR_LIT_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^'\\\n])'")
_RUST_COMMENT_START_RE = re.compile(r"(//)\s*PHASE0_TRIPWIRE\s*\(")
_LEAN_COMMENT_START_RE = re.compile(r"(--)\s*PHASE0_TRIPWIRE\s*\(")
_STRUCT_DEF_RE = re.compile(r"\bstruct\s+Phase0Tripwire\s*\{")
_STRUCT_LIT_RE = re.compile(r"\bPhase0Tripwire\s*\{")
_SELF_LIT_RE = re.compile(r"\bSelf\s*\{")
_IMPL_ITEM_RE = re.compile(r"(?:^|[;{}\]])\s*(?:default\s+)?(?:unsafe\s+)?impl\b")
_IMPL_TRIPWIRE_RE = re.compile(r"(?:^|[;{}\]])\s*(?:default\s+)?(?:unsafe\s+)?impl\b[^;{]*\bPhase0Tripwire\b")
_ALIAS_OR_USE_RE = re.compile(r"\b(?:type\s+[A-Za-z_][A-Za-z0-9_]*\b[^;]*|use\s+[^;]*)\bPhase0Tripwire\b")
_EXTRA_MACRO_RE = re.compile(r"\bmacro_rules\s*!\s*(?!PHASE0_TRIPWIRE\b)([A-Za-z_][A-Za-z0-9_]*)")
_CORE_API_FNS = frozenset({
    "check_crate", "check_mir_body", "evaluate_crate_tripwires",
    "evaluate_body_tripwires", "SYNTHETIC_DEMO_TRIPWIRES", "ACTIVE_PHASE0_TRIPWIRES",
})
_TOP_ITEM_DECL_RE = re.compile(
    r"^(?:pub(?:\s*\([^()]*\))?\s+)?"
    r"(?:"
    r"(?:default\s+|const\s+|async\s+|unsafe\s+|extern(?:\s*(?:\"[^\"]*\"|'[^']*'))?\s+)*"
    r"(fn)\s+([A-Za-z_][A-Za-z0-9_]*)\b"
    r"|"
    r"(static)(?:\s+mut)?\s+([A-Za-z_][A-Za-z0-9_]*)\b"
    r"|"
    r"(const)\s+([A-Za-z_][A-Za-z0-9_]*)\s*:"
    r")"
)
_RUST_ITEM_DECL_PREFIX_RE = re.compile(
    r"^(?:pub(?:\s*\([^()]*\))?\s+)?"
    r"(?:"
    r"(?:default\s+|const\s+|async\s+|unsafe\s+|extern(?:\s*(?:\"[^\"]*\"|'[^']*'))?\s+)*"
    r"(?P<kw>fn|struct|enum|union|trait|impl|mod|type|static|use|macro_rules\s*!)\b"
    r"|(?P<ckw>const)\s+[A-Za-z_][A-Za-z0-9_]*\s*:"
    r"|(?P<ekw>extern)(?:\s*(?:\"[^\"]*\"|'[^']*'))?\s*(?:\{|crate\b)"
    r")"
)
_RUST_BLOCK_STMT_PREFIX_RE = re.compile(
    r"^(?:'[A-Za-z_][A-Za-z0-9_]*\s*:\s*)?"
    r"(?:(?P<kw>if|while|for|match|loop)\b"
    r"|(?:unsafe|const|try)\b\s*\{"
    r"|async(?:\s+move)?\b\s*\{"
    r"|\{)"
)
_STUB_FIELD_RE = re.compile(r"\bbug_id\s*[:=]|\bissue\s*[:=]|\bactivation\s*:")
_OPEN_TO_CLOSE = {"(": ")", "[": "]", "{": "}"}


@dataclass(frozen=True)
class RustScanResult:
    """Offset-preserving comment/string masks over a Rust source file."""
    code_no_comments: str
    code_no_strings_or_comments: str
    line_comment_spans: tuple[tuple[int, int], ...]
    comments: tuple[str, ...]


def normalize_rust_attr(attr_inner: str) -> str:
    """Strip whitespace edges and `r#` raw-identifier prefixes in attrs."""
    return re.sub(r"\br#", "", attr_inner.strip())


def cfg_disallows_ci(attr_inner: str) -> str | None:
    """Return formatted attr text if `cfg`/`cfg_attr` can hide CI items."""
    s = normalize_rust_attr(attr_inner)
    if s.startswith("cfg_attr"):
        return f"#[{s}]"
    m = re.fullmatch(r"cfg\s*\((.*)\)", s, re.DOTALL)
    if m is None:
        return None
    compact = re.sub(r",+\)", ")", re.sub(r"\s+", "", m.group(1)))
    return None if compact in _ALLOWED_CI_CFGS else f"#[{s}]"


def _blank_range(buf: list[str], start: int, end: int) -> None:
    for k in range(start, end):
        if buf[k] not in ("\n", "\r"):
            buf[k] = " "


def scan_rust_tokens(text: str) -> RustScanResult:
    """Mask comments and literals while preserving exact byte/char offsets."""
    n, nc, ns, line_spans, comments, i = len(text), list(text), list(text), [], [], 0
    while i < n:
        ch, nxt = text[i], text[i + 1] if i + 1 < n else ""
        if ch == "/" and nxt == "/":
            end = n if (end := text.find("\n", i)) == -1 else end
            _blank_range(nc, i, end); _blank_range(ns, i, end)
            line_spans.append((i, end)); comments.append(text[i:end]); i = end
        elif ch == "/" and nxt == "*":
            start, depth, i = i, 1, i + 2
            while i < n and depth > 0:
                if text.startswith("/*", i): depth, i = depth + 1, i + 2
                elif text.startswith("*/", i): depth, i = depth - 1, i + 2
                else: i += 1
            _blank_range(nc, start, i); _blank_range(ns, start, i); comments.append(text[start:i])
        elif (rm := _RAW_STR_RE.match(text, i)) is not None and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")):
            close_pat, q_idx = '"' + rm.group("hashes"), rm.end() - 1
            end_idx = text.find(close_pat, q_idx + 1)
            _blank_range(ns, q_idx + 1, end_idx if end_idx != -1 else n)
            i = (end_idx + len(close_pat)) if end_idx != -1 else n
        elif (ch == '"' and (i == 0 or text[i - 1] != "b")) or (ch == "b" and nxt == '"'):
            j = (i if ch == '"' else i + 1) + 1
            q_start = j - 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            _blank_range(ns, q_start + 1, j if j < n else n); i = min(n, j + 1)
        elif ch == "'" and (cm := _CHAR_LIT_RE.match(text, i)) is not None:
            _blank_range(ns, i + 1, cm.end() - 1); i = cm.end()
        else:
            i += 1
    return RustScanResult("".join(nc), "".join(ns), tuple(line_spans), tuple(comments))


def find_matching_delimiter(code_ns: str, open_idx: int) -> int | None:
    """Return closing delimiter index matching `code_ns[open_idx]`."""
    open_ch = code_ns[open_idx]
    if (close_ch := _OPEN_TO_CLOSE.get(open_ch)) is None:
        return None
    depth = 0
    for idx in range(open_idx, len(code_ns)):
        if code_ns[idx] == open_ch: depth += 1
        elif code_ns[idx] == close_ch:
            depth -= 1
            if depth == 0: return idx
    return None


def find_rust_attributes(code_ns: str, code_nc: str | None = None) -> list[tuple[int, int, str, bool]]:
    """Return `(start, end, inner_text, is_inner)` for `#![...]` / `#[...]`."""
    src, attrs, i, n = (code_nc if code_nc is not None else code_ns), [], 0, len(code_ns)
    while i < n:
        if code_ns[i] == "#":
            is_inner = i + 1 < n and code_ns[i + 1] == "!"
            j = i + (2 if is_inner else 1)
            while j < n and code_ns[j].isspace(): j += 1
            if j < n and code_ns[j] == "[" and (end_br := find_matching_delimiter(code_ns, j)) is not None:
                attrs.append((i, end_br + 1, src[j + 1 : end_br], is_inner)); i = end_br + 1; continue
        i += 1
    return attrs


def _skip_rust_leading_attrs(code_ns: str, idx: int) -> int:
    """Advance `idx` past whitespace and stacked Rust `#[...]` / `#![...]` attrs."""
    n = len(code_ns)
    while idx < n:
        while idx < n and code_ns[idx].isspace():
            idx += 1
        if idx >= n or code_ns[idx] != "#":
            break
        j = idx + (2 if idx + 1 < n and code_ns[idx + 1] == "!" else 1)
        while j < n and code_ns[j].isspace():
            j += 1
        if j >= n or code_ns[j] != "[" or (eb := find_matching_delimiter(code_ns, j)) is None:
            break
        idx = eb + 1
    return idx


def _has_matching_generic_gt(code_ns: str, lt_idx: int) -> bool:
    """Return True iff `<` at `lt_idx` balances a generic `>` before delim/op end."""
    dp = db = dc = 0
    da = 1
    i, n = lt_idx + 1, len(code_ns)
    while i < n:
        if dp == 0 and db == 0 and dc == 0:
            if code_ns.startswith(("=>", "&&", "||"), i):
                return False
            if code_ns.startswith(("->", "<=", ">=", "=="), i):
                i += 2
                continue
        ch = code_ns[i]
        if ch == "(":
            dp += 1
        elif ch == ")":
            if dp == 0 and db == 0 and dc == 0:
                return False
            dp -= 1
        elif ch == "[":
            db += 1
        elif ch == "]":
            if dp == 0 and db == 0 and dc == 0:
                return False
            db -= 1
        elif ch == "{":
            dc += 1
        elif ch == "}":
            if dp == 0 and db == 0 and dc == 0:
                return False
            dc -= 1
        elif dp == 0 and db == 0 and dc == 0:
            if ch == ";":
                return False
            if ch == "<" and not code_ns.startswith("<<", i):
                da += 1
            elif ch == ">":
                da -= 1
                if da == 0:
                    return True
        i += 1
    return False


def _word_at(code_ns: str, idx: int, word: str) -> bool:
    """Return True iff identifier `word` begins at `idx` outside `r#`."""
    if not code_ns.startswith(word, idx):
        return False
    prev_ok = idx == 0 or not (code_ns[idx - 1].isalnum() or code_ns[idx - 1] == "_")
    if not prev_ok or (idx >= 2 and code_ns[idx - 2 : idx] == "r#"):
        return False
    end = idx + len(word)
    return end >= len(code_ns) or not (code_ns[end].isalnum() or code_ns[end] == "_")


def _find_rust_block_stmt_end(
    code_ns: str,
    decl_pos: int,
    block_m: re.Match[str],
    *,
    allow_trailing_comma: bool = False,
) -> int | None:
    """Find end index of a block-delimited Rust control-flow statement."""
    n = len(code_ns)
    cur_kw = block_m.group("kw") or ""
    if not cur_kw:
        end_b = find_matching_delimiter(code_ns, decl_pos + block_m.end() - 1)
        if end_b is None:
            return None
        if allow_trailing_comma:
            k = end_b + 1
            while k < n and code_ns[k].isspace():
                k += 1
            if k < n and code_ns[k] == ",":
                return k + 1
        return end_b + 1

    hdr_start = decl_pos + block_m.end("kw")
    i = hdr_start
    in_pattern = cur_kw == "for"
    dp = db = dc = 0
    while i < n:
        ch = code_ns[i]
        if ch == "(":
            dp += 1
        elif ch == ")":
            if dp == 0 and db == 0 and dc == 0:
                return i
            if dp > 0:
                dp -= 1
        elif ch == "[":
            db += 1
        elif ch == "]":
            if db == 0 and dp == 0 and dc == 0:
                return i
            if db > 0:
                db -= 1
        elif dp == 0 and db == 0 and dc == 0:
            if cur_kw in ("if", "while"):
                if _word_at(code_ns, i, "let"):
                    in_pattern = True
                    i += 3
                    continue
                if code_ns.startswith(("==", "!=", "<=", ">=", "=>", "&&", "||"), i):
                    if code_ns.startswith("&&", i):
                        in_pattern = False
                    i += 2
                    continue
                if ch == "=" and (i == 0 or code_ns[i - 1] not in ".!<>="):
                    in_pattern = False
                    i += 1
                    continue
            elif cur_kw == "for" and _word_at(code_ns, i, "in"):
                in_pattern = False
                i += 2
                continue
            if ch == ";":
                return i + 1
            if ch == "{":
                is_inner = re.search(
                    r"\b(?:unsafe|const|try|async(?:\s+move)?)\s*$",
                    code_ns[hdr_start:i],
                )
                if in_pattern or is_inner is not None:
                    dc += 1
                else:
                    end_b = find_matching_delimiter(code_ns, i)
                    if end_b is None:
                        return None
                    k = end_b + 1
                    while k < n and code_ns[k].isspace():
                        k += 1
                    if cur_kw == "if" and _word_at(code_ns, k, "else"):
                        after_else = k + 4
                        while after_else < n and code_ns[after_else].isspace():
                            after_else += 1
                        if _word_at(code_ns, after_else, "if"):
                            cur_kw, hdr_start, i = "if", after_else + 2, after_else + 2
                            in_pattern = False
                            continue
                        cur_kw, hdr_start, i = "", after_else, after_else
                        in_pattern = False
                        continue
                    if allow_trailing_comma and k < n and code_ns[k] == ",":
                        return k + 1
                    return end_b + 1
        elif ch == "{":
            dc += 1
        elif ch == "}":
            if dc == 0 and dp == 0 and db == 0:
                return i
            if dc > 0:
                dc -= 1
        i += 1
    return None


def find_rust_item_end(code_ns: str, start_idx: int) -> int | None:
    """Find end index of the item, field, variant, or arm after `start_idx`."""
    decl_pos = _skip_rust_leading_attrs(code_ns, start_idx)
    item_m = _RUST_ITEM_DECL_PREFIX_RE.match(code_ns[decl_pos:])
    if item_m is not None:
        kw = item_m.group("kw") or item_m.group("ckw") or item_m.group("ekw") or ""
        prefer_semi = kw in ("use", "static", "const", "type")
        dp = db = dc = 0
        for i in range(decl_pos, len(code_ns)):
            ch = code_ns[i]
            if ch == "(":
                dp += 1
            elif ch == ")":
                if dp == 0 and db == 0 and dc == 0:
                    return i
                dp -= 1
            elif ch == "[":
                db += 1
            elif ch == "]":
                if db == 0 and dp == 0 and dc == 0:
                    return i
                db -= 1
            elif ch == "{":
                if not prefer_semi and dp == 0 and db == 0 and dc == 0:
                    end_b = find_matching_delimiter(code_ns, i)
                    return None if end_b is None else end_b + 1
                dc += 1
            elif ch == "}":
                if dc == 0 and dp == 0 and db == 0:
                    return i
                dc -= 1
            elif ch == ";" and dp == 0 and db == 0 and dc == 0:
                return i + 1
        return None

    if (block_m := _RUST_BLOCK_STMT_PREFIX_RE.match(code_ns[decl_pos:])) is not None:
        return _find_rust_block_stmt_end(code_ns, decl_pos, block_m)

    dp = db = dc = da = 0
    seen_fat_arrow = False
    i, n = decl_pos, len(code_ns)
    while i < n:
        if dp == 0 and db == 0 and dc == 0:
            if code_ns.startswith("=>", i):
                da = 0
                seen_fat_arrow = True
                i += 2
                while i < n and code_ns[i].isspace():
                    i += 1
                if (arm_bm := _RUST_BLOCK_STMT_PREFIX_RE.match(code_ns[i:])) is not None and arm_bm.group("kw"):
                    return _find_rust_block_stmt_end(code_ns, i, arm_bm, allow_trailing_comma=True)
                continue
            if code_ns.startswith(("&&", "||"), i):
                da = 0
                i += 2
                continue
            if code_ns.startswith(("->", "<=", ">=", "=="), i):
                i += 2
                continue
        ch = code_ns[i]
        if ch == "(":
            dp += 1
        elif ch == ")":
            if dp == 0 and db == 0 and dc == 0:
                return i
            if dp > 0:
                dp -= 1
        elif ch == "[":
            db += 1
        elif ch == "]":
            if db == 0 and dp == 0 and dc == 0:
                return i
            if db > 0:
                db -= 1
        elif ch == "{":
            if dp == 0 and db == 0 and dc == 0 and da == 0 and (i == decl_pos or seen_fat_arrow):
                end_b = find_matching_delimiter(code_ns, i)
                if end_b is None:
                    return None
                k = end_b + 1
                while k < n and code_ns[k].isspace():
                    k += 1
                if re.match(r"else\b", code_ns[k:]):
                    i = end_b + 1
                    continue
                return (k + 1) if k < n and code_ns[k] == "," else (end_b + 1)
            dc += 1
        elif ch == "}":
            if dc == 0 and dp == 0 and db == 0:
                return i
            if dc > 0:
                dc -= 1
        elif dp == 0 and db == 0 and dc == 0:
            if ch == "<" and not code_ns.startswith("<<", i) and _has_matching_generic_gt(code_ns, i):
                da += 1
            elif ch == ">" and da > 0:
                da -= 1
            elif ch == ";" or (ch == "," and da == 0):
                return i + 1
        i += 1
    return None


def split_rust_production_section(
    text: str, source_path: str, *, allow_multiple_cfg_test: bool = False
) -> tuple[str, list[str]]:
    """Return production Rust source with `#[cfg(test)]` removed fail-closed."""
    scanned = scan_rust_tokens(text)
    code = scanned.code_no_strings_or_comments
    attrs = find_rust_attributes(code, scanned.code_no_comments)
    if not allow_multiple_cfg_test:
        cfg_test, errors = [], []
        for s, e, inner, is_inner in attrs:
            norm = normalize_rust_attr(inner)
            if re.match(r"^(?:cfg|cfg_attr)\b", norm):
                if not is_inner and re.fullmatch(r"cfg\s*\(\s*test\s*\)", norm): cfg_test.append((s, e))
                else: errors.append(f"{source_path}: conditional attribute `{code[s:e].strip()}` forbidden in tripwires.rs")
        if errors or not cfg_test: return text, errors
        if len(cfg_test) > 1: return text, [f"{source_path}: multiple #[cfg(test)] blocks forbidden"]
        a_start, a_end = cfg_test[0]
        brace_idx, end_idx = code.find("{", a_end), find_rust_item_end(code, a_end)
        if brace_idx == -1 or end_idx is None or end_idx <= brace_idx:
            return text, [f"{source_path}: #[cfg(test)] must guard a trailing mod"]
        if not re.fullmatch(r"\s*(?:pub(?:\([^)]*\))?\s+)?mod\s+[A-Za-z_][A-Za-z0-9_]*\s*", code[a_end:brace_idx]):
            return text, [f"{source_path}: #[cfg(test)] may only guard a trailing mod"]
        if code[end_idx:].strip(): return text, [f"{source_path}: production code after #[cfg(test)]"]
        return text[:a_start], []

    chars, cursor = list(text), 0
    for s, e, inner, is_inner in attrs:
        norm = normalize_rust_attr(inner)
        if s < cursor or is_inner or not re.fullmatch(r"cfg\s*\(\s*(?:test|all\s*\(\s*test\s*\))\s*\)", norm):
            continue
        if (end := find_rust_item_end(code, e)) is None: return text, [f"{source_path}: unterminated #[cfg(test)] item"]
        _blank_range(chars, max(cursor, s), end); cursor = end
    return "".join(chars), []


def _decode_rust_string(raw: str) -> str | None:
    s = raw.strip()
    if (rm := _RAW_STR_RE.match(s)) is not None and not rm.group(0).startswith(("br", "cr")):
        close = '"' + rm.group("hashes")
        if len(s) >= rm.end() + len(close) and s.endswith(close): return s[rm.end() : len(s) - len(close)]
    if not (s.startswith('"') and s.endswith('"') and len(s) >= 2): return None
    inner, out, i = s[1:-1], [], 0
    while i < len(inner):
        if inner[i] != "\\": out.append(inner[i]); i += 1; continue
        if i + 1 >= len(inner): return None
        esc = inner[i + 1]
        if esc in ('"', "\\", "n", "r", "t", "0"):
            out.append({"n": "\n", "r": "\r", "t": "\t", "0": "\0"}.get(esc, esc)); i += 2
        elif esc == "x" and i + 3 < len(inner):
            try: out.append(chr(int(inner[i + 2 : i + 4], 16)))
            except ValueError: return None
            i += 4
        elif esc == "u" and i + 2 < len(inner) and inner[i + 2] == "{" and (eb := inner.find("}", i + 3)) != -1:
            try: out.append(chr(int(inner[i + 3 : eb].replace("_", ""), 16)))
            except ValueError: return None
            i = eb + 1
        else: return None
    return "".join(out)


def _parse_kv_fields(block: str, *, sep: str, allowed_keys: frozenset[str]) -> tuple[dict[str, str], list[str]]:
    scanned = scan_rust_tokens(block).code_no_strings_or_comments
    parts, depth, start = [], 0, 0
    for i, ch in enumerate(scanned):
        if ch in "([{": depth += 1
        elif ch in ")]}" and depth > 0: depth -= 1
        elif ch == "," and depth == 0:
            if chunk := block[start:i].strip(): parts.append(chunk)
            start = i + 1
    if tail := block[start:].strip(): parts.append(tail)
    fields, errors = {}, []
    for item in parts:
        if sep not in item: errors.append(f"malformed field entry {item!r}"); continue
        k, val = (p.strip() for p in item.split(sep, 1))
        if not k.isidentifier() or k not in allowed_keys: errors.append(f"unexpected or invalid tripwire field {k!r}")
        elif k in fields: errors.append(f"duplicate tripwire field {k!r}")
        else: fields[k] = val
    return fields, errors


def _entry_from_fields(
    fields: dict[str, str],
    *,
    layer: str,
    is_selftest: bool,
    source_path: str,
    activation: str = "",
    predicate: str = "",
) -> TripwireEntry:
    decoded = {k: (_decode_rust_string(fields[k]) or "" if k in fields else "") for k in _COMMENT_KEYS}
    return TripwireEntry(
        **decoded,
        layer=layer,
        is_synthetic_selftest=is_selftest,
        source_path=source_path,
        activation=activation,
        predicate=predicate,
    )


def _is_stub_text(text: str) -> bool:
    return bool(BUG_ID_INNER_RE.search(text) or (re.search(r"\bPHASE0_TRIPWIRE\s*(?:!\s*[{\[(]|\()", text) and _STUB_FIELD_RE.search(text)))


def _find_top_level_item_end(code_ns: str, start_idx: int, *, prefer_semicolon: bool) -> int:
    """Return end index of one top-level item starting at `start_idx`."""
    dp = db = dc = 0
    for i in range(start_idx, len(code_ns)):
        ch = code_ns[i]
        if ch == "(": dp += 1
        elif ch == ")" and dp > 0: dp -= 1
        elif ch == "[": db += 1
        elif ch == "]" and db > 0: db -= 1
        elif ch == "{": dc += 1
        elif ch == "}" and dc > 0:
            dc -= 1
            if not prefer_semicolon and dp == 0 and db == 0 and dc == 0:
                return i + 1
        elif ch == ";" and dp == 0 and db == 0 and dc == 0:
            return i + 1
    return len(code_ns)


def _iter_top_level_items(code_ns: str) -> list[tuple[int, int, int, str | None, str | None]]:
    """Yield `(item_start, decl_start, end_idx, kind, name)` across file-scope Rust items."""
    items: list[tuple[int, int, int, str | None, str | None]] = []
    pos, n = 0, len(code_ns)
    while pos < n:
        while pos < n and (code_ns[pos].isspace() or code_ns[pos] == ";"):
            pos += 1
        if pos >= n:
            break
        item_start = pos
        decl_start = _skip_rust_leading_attrs(code_ns, pos)
        if decl_start >= n:
            break
        m = _TOP_ITEM_DECL_RE.match(code_ns[decl_start:])
        kind = name = None
        if m is not None:
            for ki in (1, 3, 5):
                if m.group(ki) is not None:
                    kind, name = m.group(ki), m.group(ki + 1)
                    break
        end_idx = _find_top_level_item_end(
            code_ns, decl_start, prefer_semicolon=kind in ("const", "static")
        )
        items.append((item_start, decl_start, end_idx, kind, name))
        pos = max(end_idx, decl_start + 1)
    return items


def extract_mutable_fence_helpers(text: str, source_path: str) -> tuple[dict[tuple[str, str], str] | None, str | None]:
    """Return normalized top-level non-slice items inside mutable fences."""
    prod_text, errors = split_rust_production_section(text, source_path)
    if errors:
        return None, errors[0]
    starts = [m.start() for m in re.finditer(re.escape(MUTABLE_START_MARKER), prod_text)]
    ends = [m.start() for m in re.finditer(re.escape(MUTABLE_END_MARKER), prod_text)]
    if len(starts) != 1 or len(ends) != 1 or starts[0] >= ends[0]:
        return None, f"{source_path}: missing or malformed PHASE 0 MUTABLE REGISTRY fences"
    inner_start = starts[0] + len(MUTABLE_START_MARKER)
    fence_inner = prod_text[inner_start : ends[0]]
    scanned = scan_rust_tokens(fence_inner)
    helpers: dict[tuple[str, str], str] = {}
    for idx, (item_start, _decl_start, end_idx, kind, name) in enumerate(
        _iter_top_level_items(scanned.code_no_strings_or_comments)
    ):
        if name == "ACTIVE_PHASE0_TRIPWIRES":
            continue
        key = (kind or "item", name or f"__anon_{idx}")
        if key in helpers:
            return None, f"{source_path}: duplicate mutable-fence helper {key[0]} `{key[1]}`"
        helpers[key] = re.sub(r"\s+", " ", scanned.code_no_comments[item_start:end_idx]).strip()
    return helpers, None


def _check_unused_top_helpers(code_ns: str, source_path: str) -> list[str]:
    errors: list[str] = []
    for item_start, _decl_start, end_idx, kind, name in _iter_top_level_items(code_ns):
        if kind is None or name is None:
            continue
        if name not in _CORE_API_FNS and name not in _SYNTHETIC_ALLOWED:
            rest = code_ns[:item_start] + " " + code_ns[end_idx:]
            if not re.search(rf"\b{re.escape(name)}\b", rest):
                errors.append(f"{source_path}: unreferenced helper `{name}` in production code")
    return errors


def _validate_active_slice_elements(
    code_ns: str, slice_start: int, slice_end: int, source_path: str
) -> tuple[set[int], list[str]]:
    """Ensure `ACTIVE_PHASE0_TRIPWIRES` holds only `PHASE0_TRIPWIRE!` calls."""
    starts: set[int] = set()
    pos = slice_start
    while pos < slice_end:
        while pos < slice_end and code_ns[pos].isspace():
            pos += 1
        if pos >= slice_end:
            break
        m = _MACRO_CALL_RE.match(code_ns, pos)
        if m is None or (close_idx := find_matching_delimiter(code_ns, m.end() - 1)) is None or close_idx >= slice_end:
            return starts, [f"{source_path}: ACTIVE_PHASE0_TRIPWIRES must contain only PHASE0_TRIPWIRE! invocations"]
        starts.add(m.start())
        pos = close_idx + 1
        while pos < slice_end and code_ns[pos].isspace():
            pos += 1
        if pos < slice_end:
            if code_ns[pos] != ",":
                return starts, [f"{source_path}: expected `,` between ACTIVE_PHASE0_TRIPWIRES entries"]
            pos += 1
    return starts, []


def parse_rust_tripwires(text: str, source_path: str) -> tuple[list[TripwireEntry], list[str]]:
    """Parse `PHASE0_TRIPWIRE!` definitions and validate registry hygiene."""
    prod_text, errors = split_rust_production_section(text, source_path)
    if errors: return [], errors
    starts = [m.start() for m in re.finditer(re.escape(MUTABLE_START_MARKER), prod_text)]
    ends = [m.start() for m in re.finditer(re.escape(MUTABLE_END_MARKER), prod_text)]
    if len(starts) != 1 or len(ends) != 1 or starts[0] >= ends[0]:
        return [], [f"{source_path}: missing or malformed PHASE 0 MUTABLE REGISTRY fences"]

    scanned = scan_rust_tokens(prod_text)
    code_ns = scanned.code_no_strings_or_comments
    if len(_STRUCT_DEF_RE.findall(code_ns)) != 1: errors.append(f"{source_path}: expected exactly one struct Phase0Tripwire")
    if _ALIAS_OR_USE_RE.search(code_ns): errors.append(f"{source_path}: alias referencing Phase0Tripwire forbidden")
    if _IMPL_TRIPWIRE_RE.search(code_ns): errors.append(f"{source_path}: impl for Phase0Tripwire forbidden")
    if _IMPL_ITEM_RE.search(code_ns[starts[0] : ends[0]]):
        errors.append(f"{source_path}: impl block forbidden inside mutable fences")
    if em := _EXTRA_MACRO_RE.search(code_ns): errors.append(f"{source_path}: unexpected macro_rules! `{em.group(1)}` forbidden")
    macro_defs = list(re.finditer(r"\bmacro_rules\s*!\s*PHASE0_TRIPWIRE\s*\{", code_ns))
    if len(macro_defs) != 1: errors.append(f"{source_path}: expected exactly one macro_rules! PHASE0_TRIPWIRE")
    macro_spans = [(md.start(), cb + 1) for md in macro_defs if (cb := find_matching_delimiter(code_ns, md.end() - 1)) is not None]

    for lit_m in _STRUCT_LIT_RE.finditer(code_ns):
        if not re.search(r"\bstruct\s+$", code_ns[max(0, lit_m.start() - 16) : lit_m.start()]) and not any(s <= lit_m.start() < e for s, e in macro_spans):
            errors.append(f"{source_path}: raw Phase0Tripwire struct literal forbidden outside macro"); break
    for self_m in _SELF_LIT_RE.finditer(code_ns):
        if not any(s <= self_m.start() < e for s, e in macro_spans):
            errors.append(f"{source_path}: raw Self struct literal forbidden outside macro"); break

    active_matches, active_entry_starts = list(_ACTIVE_SLICE_RE.finditer(code_ns)), set()
    if len(active_matches) != 1: errors.append(f"{source_path}: expected exactly one ACTIVE_PHASE0_TRIPWIRES slice")
    else:
        am = active_matches[0]
        if (cbr := find_matching_delimiter(code_ns, am.end() - 1)) is None: errors.append(f"{source_path}: unterminated ACTIVE_PHASE0_TRIPWIRES")
        elif not (starts[0] < am.start() and cbr < ends[0]): errors.append(f"{source_path}: ACTIVE_PHASE0_TRIPWIRES must stay inside mutable fences")
        elif not re.match(r"\s*;", code_ns[cbr + 1 :]): errors.append(f"{source_path}: ACTIVE_PHASE0_TRIPWIRES must end with `;`")
        else:
            active_entry_starts, slice_errs = _validate_active_slice_elements(code_ns, am.end(), cbr, source_path)
            errors.extend(slice_errs)

    if any(_is_stub_text(c) for c in scanned.comments): errors.append(f"{source_path}: commented-out tripwire stub forbidden in production code")
    if any(re.match(r"^\s*doc\s*=", inner) and _is_stub_text(inner) for _, _, inner, _ in find_rust_attributes(code_ns, scanned.code_no_comments)):
        errors.append(f"{source_path}: doc-attribute tripwire stub forbidden in production code")
    if re.search(r"\benabled\s*:\s*false\b|TripwireActivation::Disabled", code_ns): errors.append(f"{source_path}: disabled tripwire stub forbidden")

    entries, seen_selftest = [], set()
    for m in _MACRO_CALL_RE.finditer(code_ns):
        if any(s <= m.start() < e for s, e in macro_spans): continue
        if (close_idx := find_matching_delimiter(code_ns, m.end() - 1)) is None:
            errors.append(f"{source_path}: unterminated PHASE0_TRIPWIRE! block"); continue
        fields, ferrs = _parse_kv_fields(scanned.code_no_comments[m.end() : close_idx], sep=":", allowed_keys=_MACRO_KEYS)
        errors.extend(f"{source_path}: {fe}" for fe in ferrs)

        act_raw = re.sub(r"\s+", " ", scan_rust_tokens(fields.get("activation", "")).code_no_comments).strip()
        pred_raw = re.sub(r"\s+", " ", scan_rust_tokens(fields.get("predicate", "")).code_no_comments).strip()
        is_selftest, selftest_keys = None, None
        if act_raw == "TripwireActivation::Always": is_selftest = False
        elif sm := re.fullmatch(r"TripwireActivation::SyntheticSelftestOnly\s*\{\s*env_key\s*:\s*([A-Za-z_][A-Za-z0-9_]*)\s*,\s*env_value\s*:\s*([A-Za-z_][A-Za-z0-9_]*)\s*,?\s*\}", act_raw):
            is_selftest, selftest_keys = True, (sm.group(1), sm.group(2))
        else: errors.append(f"{source_path}: invalid TripwireActivation {act_raw!r}")

        entry = _entry_from_fields(
            fields, layer="static_capture", is_selftest=bool(is_selftest),
            source_path=source_path, activation=act_raw, predicate=pred_raw,
        )
        in_slice = m.start() in active_entry_starts
        if in_slice and is_selftest: errors.append(f"{source_path}: SyntheticSelftestOnly forbidden in ACTIVE_PHASE0_TRIPWIRES")
        elif not in_slice:
            dm = _SYNTHETIC_DECL_RE.search(code_ns[max(0, m.start() - 160) : m.start()])
            cname = dm.group(1) if dm is not None else ""
            expected = _SYNTHETIC_ALLOWED.get(cname)
            if dm is None or not is_selftest or expected is None or entry.bug_id != expected[0] or selftest_keys != expected[1:] or cname in seen_selftest:
                errors.append(f"{source_path}: unauthorized PHASE0_TRIPWIRE! outside ACTIVE_PHASE0_TRIPWIRES")
            else: seen_selftest.add(cname)
        entries.append(entry)
    errors.extend(_check_unused_top_helpers(code_ns, source_path))
    return entries, errors


def _mask_non_comments(text: str, *, is_rust: bool) -> str:
    if is_rust:
        chars = [ch if ch in ("\n", "\r") else " " for ch in text]
        for s, e in scan_rust_tokens(text).line_comment_spans: chars[s:e] = list(text[s:e])
        return "".join(chars)
    chars_l, i, n, depth, in_str = [], 0, len(text), 0, False
    while i < n:
        ch, nxt = text[i], text[i + 1] if i + 1 < n else ""
        if in_str:
            if ch == "\\" and i + 1 < n: chars_l.extend("\n" if c == "\n" else " " for c in text[i : i + 2]); i += 2; continue
            if ch == '"': in_str = False
            chars_l.append("\n" if ch == "\n" else " "); i += 1
        elif depth > 0:
            if (ch == "/" and nxt == "-") or (ch == "-" and nxt == "/"):
                depth += 1 if ch == "/" else -1; chars_l.extend((" ", " ")); i += 2
            else: chars_l.append("\n" if ch in ("\n", "\r") else " "); i += 1
        elif ch == "/" and nxt == "-": depth, i = 1, i + 2; chars_l.extend((" ", " "))
        elif ch == "-" and nxt == "-":
            end = n if (end := text.find("\n", i)) == -1 else end
            chars_l.extend(text[i:end]); i = end
        elif ch == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'!")) and (cm := _LEAN_CHAR_LIT_RE.match(text, i)):
            chars_l.extend(" " * len(cm.group(0))); i = cm.end()
        else:
            in_str = True if ch == '"' else in_str
            chars_l.append("\n" if ch in ("\n", "\r") else " "); i += 1
    return "".join(chars_l)


def _extract_comment_paren(masked: str, start: int, prefix: str) -> tuple[str | None, int]:
    idx, depth, buf, in_str, raw_close = start, 1, [], False, None
    while idx < len(masked):
        ch = masked[idx]
        if raw_close is not None and masked.startswith(raw_close, idx):
            buf.append(raw_close); idx, raw_close = idx + len(raw_close), None; continue
        if raw_close is None and in_str:
            if ch == "\\" and idx + 1 < len(masked): buf.append(masked[idx : idx + 2]); idx += 2; continue
            if ch == '"': in_str = False
        elif raw_close is None and ch == "\n":
            buf.append(ch); idx += 1
            if (cont := re.match(rf"[ \t]*{re.escape(prefix)}[ \t]?", masked[idx:])) is None: break
            idx += cont.end(); continue
        elif raw_close is None and (rm := _RAW_STR_RE.match(masked, idx)) is not None and (idx == 0 or not (masked[idx - 1].isalnum() or masked[idx - 1] == "_")):
            raw_close = '"' + rm.group("hashes"); buf.append(rm.group(0)); idx = rm.end(); continue
        elif raw_close is None:
            if ch == '"': in_str = True
            elif ch == "(": depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0: return "".join(buf), idx + 1
        buf.append(ch); idx += 1
    return None, idx


def parse_comment_tripwires(text: str, source_path: str) -> tuple[list[TripwireEntry], list[str]]:
    """Parse `// PHASE0_TRIPWIRE(...)` or `-- PHASE0_TRIPWIRE(...)` annotations."""
    is_rust = source_path.endswith(".rs")
    scan_text, errors, disallowed_spans = text, [], []
    if is_rust:
        scan_text, split_errs = split_rust_production_section(text, source_path, allow_multiple_cfg_test=True)
        errors.extend(split_errs)
        scanned_rust = scan_rust_tokens(scan_text)
        code_ns = scanned_rust.code_no_strings_or_comments
        for s, e, inner, is_inner in find_rust_attributes(code_ns, scanned_rust.code_no_comments):
            if dis := cfg_disallows_ci(inner):
                end = len(scan_text) if is_inner else (find_rust_item_end(code_ns, e) or len(scan_text))
                disallowed_spans.append((0 if is_inner else s, end, dis))

    masked = _mask_non_comments(scan_text, is_rust=is_rust)
    start_re = _RUST_COMMENT_START_RE if is_rust else _LEAN_COMMENT_START_RE
    entries, cursor = [], 0
    while cursor < len(masked) and (m := start_re.search(masked, cursor)) is not None:
        for ds, de, dis in disallowed_spans:
            if ds <= m.start() < de:
                errors.append(f"{source_path}: comment PHASE0_TRIPWIRE inside conditional {dis}"); break
        body, end_idx = _extract_comment_paren(masked, m.end(), m.group(1))
        cursor = max(end_idx, m.end())
        if body is None:
            errors.append(f"{source_path}: unterminated comment PHASE0_TRIPWIRE(...)"); continue
        fields, ferrs = _parse_kv_fields(body, sep="=", allowed_keys=_COMMENT_KEYS)
        errors.extend(f"{source_path}: {fe}" for fe in ferrs)
        layer = "runtime_semantics" if is_lean_mir_semantics_rel(source_path) else "trusted_comment"
        entries.append(_entry_from_fields(fields, layer=layer, is_selftest=False, source_path=source_path))
    return entries, errors
