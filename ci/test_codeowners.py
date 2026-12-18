# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Regression test: keep non-TCB `CODEOWNERS` rules that `ci-core` does not enforce.

`ci-core verify-repo` only checks that TCB paths (such as `/ci/**`) are owned,
so dropping a proof-spec or `.cargo` rule would otherwise pass CI silently.
"""

from pathlib import Path
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
OWNERS = "@joshlf @jswrenn @mdittmer"
REQUIRED_PATTERNS = (
    "**/*.spec-surface.golden.json",
    "**/spec-surface.golden.json",
    "/zerocopy/proofs/*/request.json",
    "/zerocopy/proofs/*/Spec*.lean",
    "/zerocopy/proofs/*/Specs/",
    "/zerocopy/proofs/*/spec_sources.json",
    ".cargo",
    ".cargo/",
    "rust-toolchain",
    "rust-toolchain.toml",
)


class CodeownersTests(unittest.TestCase):
    def test_required_patterns_present(self) -> None:
        text = (REPO_ROOT / ".github" / "CODEOWNERS").read_text(encoding="utf-8")
        rules = {
            line.split(None, 1)[0]: line.split(None, 1)[1].strip()
            for line in text.splitlines()
            if line.strip() and not line.lstrip().startswith("#")
        }
        for pattern in REQUIRED_PATTERNS:
            with self.subTest(pattern=pattern):
                self.assertEqual(rules.get(pattern), OWNERS)


if __name__ == "__main__":
    unittest.main()
