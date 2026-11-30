# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Lean source scanning, header parsing, and user-module linting."""

from __future__ import annotations

from dataclasses import dataclass
import unicodedata

from .constants import (
    BANNED_USER_ATTRIBUTE_RE,
    BANNED_USER_HASH_COMMAND_RE,
    BANNED_USER_IDENTS_RE,
    BANNED_USER_KEYWORDS_RE,
    BANNED_USER_TACTIC_FLAGS_RE,
    LEAN_IDENT_RE,
    LEAN_WHITESPACE,
    USER_IMPORT_EXACT,
    USER_IMPORT_PREFIXES,
)


def _scan_lean_char_literal(text: str, pos: int) -> int | None:
    """Return index past a Lean `'...'` literal at `pos`, or `None`."""
    n = len(text)
    if pos + 2 >= n or text[pos] != "'":
        return None
    if text[pos + 1] == "\\":
        esc = text[pos + 2]
        if esc == "x":
            end = pos + 5
        elif esc == "u":
            end = pos + 7
        elif esc in ("\\", "'", '"', "n", "r", "t", "0"):
            end = pos + 3
        else:
            return None
        if end < n and text[end] == "'":
            return end + 1
        return None
    if text[pos + 1] not in ("'", "\n") and text[pos + 2] == "'":
        return pos + 3
    return None


def _strip_lean_comments(
    text: str, *, allow_strings: bool = False
) -> tuple[str | None, str]:
    """Strip Lean comments, keeping `«...»` names opaque and spaced.

    Returns `(code, "")`, or `(None, reason)` for unterminated comments or
    names and (unless `allow_strings`) for string literals, which user modules
    never need. With `allow_strings`, string literals become `""`.
    """
    out: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if text.startswith("--", i):
            nl = text.find("\n", i)
            i = n if nl == -1 else nl
            continue
        if text.startswith("/-", i):
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth > 0:
                return None, "unterminated block comment"
            out.append(" ")
            continue
        if ch.isalpha() or ch == "_":
            j = i + 1
            while j < n and (text[j].isalnum() or text[j] in "_'"):
                j += 1
            out.append(text[i:j])
            i = j
            continue
        char_end = _scan_lean_char_literal(text, i)
        if char_end is not None:
            out.append("'a'")
            i = char_end
            continue
        if ch == '"':
            if not allow_strings:
                return None, "string literals are not allowed"
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            if j >= n:
                return None, "unterminated string literal"
            out.append('""')
            i = j + 1
            continue
        if ch == "\u00ab":
            end = text.find("\u00bb", i + 1)
            if end == -1 or "\n" in text[i:end]:
                return None, "unterminated `«...»` name"
            inner = text[i + 1 : end]
            if not allow_strings:
                m_id = BANNED_USER_IDENTS_RE.fullmatch(inner)
                if m_id:
                    return None, f"`{m_id.group(1)}` is not allowed in user modules"
                m_attr = BANNED_USER_ATTRIBUTE_RE.fullmatch(inner)
                if m_attr:
                    return (
                        None,
                        "metaprogramming attributes are not allowed in user modules",
                    )
                m_kw = BANNED_USER_KEYWORDS_RE.fullmatch(inner)
                if m_kw:
                    return None, f"`{m_kw.group(1)}` is not allowed in user modules"
            out.append(" _q_ ")
            i = end + 1
            continue
        out.append(ch)
        i += 1
    return "".join(out), ""


def _next_word(code: str, pos: int) -> tuple[str | None, int]:
    n = len(code)
    while pos < n and code[pos] in LEAN_WHITESPACE:
        pos += 1
    match = LEAN_IDENT_RE.match(code, pos)
    if match is None:
        return None, pos
    return match.group(0), match.end()


@dataclass(frozen=True)
class LeanHeader:
    """A parsed Lean module header (`module`? `prelude`? import*)."""

    is_module: bool
    has_prelude: bool
    # (modifiers, module) per import directive; modifiers from
    # `public` / `meta` / `private` / `all`.
    imports: tuple[tuple[tuple[str, ...], str], ...]
    body_start: int


def parse_lean_header(code: str) -> LeanHeader:
    """Parse the header of comment-stripped Lean source.

    Follows `Lean.Parser.Module.header`: whitespace (including newlines) may
    separate every token, and each `import` names exactly one module. Raises
    `ValueError` on a malformed `import` directive.
    """
    word, pos = _next_word(code, 0)
    is_module = word == "module"
    if is_module:
        start = pos
        word, pos = _next_word(code, pos)
    else:
        start = 0
    has_prelude = word == "prelude"
    if not has_prelude:
        pos = start
    imports: list[tuple[tuple[str, ...], str]] = []
    while True:
        mods: list[str] = []
        word, nxt = _next_word(code, pos)
        while word in ("public", "meta", "private"):
            mods.append(word)
            word, nxt = _next_word(code, nxt)
        if word != "import":
            break
        word, nxt = _next_word(code, nxt)
        if word == "all":
            mods.append("all")
            word, nxt = _next_word(code, nxt)
        if word is None:
            raise ValueError("malformed `import` directive")
        if nxt < len(code) and code[nxt] not in LEAN_WHITESPACE:
            raise ValueError(f"malformed import of `{word}`")
        imports.append((tuple(mods), word))
        pos = nxt
    return LeanHeader(is_module, has_prelude, tuple(imports), pos)


def _attribute_blocks(code: str) -> list[str] | None:
    """Return the contents of every `@[...]`, or `None` if one is unclosed."""
    blocks: list[str] = []
    i = 0
    while (start := code.find("@[", i)) != -1:
        depth = 1
        j = start + 2
        while j < len(code) and depth:
            if code[j] == "[":
                depth += 1
            elif code[j] == "]":
                depth -= 1
            j += 1
        if depth:
            return None
        blocks.append(code[start + 2 : j - 1])
        i = j
    return blocks


def lint_user_module(text: str, allowed_imports: frozenset[str]) -> str | None:
    """Reject user witness modules that could steer elaboration.

    Returns `None` if `text` passes, else a reason string. This is defense in
    depth: elaboration is sandboxed and the verdict comes from the kernel
    replay in the out-of-process inspector.
    """
    code, reason = _strip_lean_comments(text)
    if code is None:
        return reason
    for ch in code:
        if ch in LEAN_WHITESPACE:
            continue
        if ch.isspace() or unicodedata.category(ch) in ("Cc", "Cf", "Zl", "Zp"):
            return f"unsupported character U+{ord(ch):04X}"
    try:
        header = parse_lean_header(code)
    except ValueError as exc:
        return str(exc)
    if not header.has_prelude:
        return "user module must start with `prelude`"
    for mods, mod in header.imports:
        if "meta" in mods:
            return f"`meta import` of `{mod}` is not allowed in user modules"
        if "all" in mods or "private" in mods:
            return f"`import all`/`private import` of `{mod}` is not allowed"
        allowed = (
            mod in USER_IMPORT_EXACT
            or mod in allowed_imports
            or any(
                mod == p or mod.startswith(p + ".")
                for p in USER_IMPORT_PREFIXES
            )
        )
        if not allowed:
            return f"import of `{mod}` is not allowed"
    body = code[header.body_start:]
    banned = BANNED_USER_KEYWORDS_RE.search(body)
    if banned:
        return f"`{banned.group(1)}` is not allowed in user modules"
    banned = BANNED_USER_IDENTS_RE.search(body)
    if banned:
        return f"`{banned.group(1)}` is not allowed in user modules"
    tactic_flag = BANNED_USER_TACTIC_FLAGS_RE.search(body)
    if tactic_flag:
        tok = tactic_flag.group(0).strip()
        return f"`{tok}` is not allowed in user modules"
    if BANNED_USER_HASH_COMMAND_RE.search(body):
        return "`#` commands are not allowed in user modules"
    blocks = _attribute_blocks(body)
    if blocks is None:
        return "unterminated attribute list"
    if any(BANNED_USER_ATTRIBUTE_RE.search(b) for b in blocks):
        return "metaprogramming attributes are not allowed in user modules"
    return None
