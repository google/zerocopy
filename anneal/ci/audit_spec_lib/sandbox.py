# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""`bwrap` sandboxing and `.olean` staging for untrusted Lean modules."""

from __future__ import annotations

from dataclasses import dataclass
import os
from pathlib import Path
import shutil
import subprocess
from typing import Protocol, Sequence

from .constants import (
    BWRAP_CANDIDATES,
    LEAN_COMPILE_INFRA_MARKERS,
    LEAN_COMPILE_NONSEMANTIC_MARKERS,
    LEAN_OUTPUT_SUFFIXES,
    _BWRAP_BASE_MOUNTS,
)


class SandboxUnavailable(RuntimeError):
    """No usable OS sandbox for elaborating untrusted Lean modules."""


class StageError(RuntimeError):
    """The Pole B / non-vacuity Lean stage could not be assembled."""


class SandboxRunner(Protocol):
    """Runs a command with only `ro`/`rw` host paths visible."""

    def run(
        self,
        cmd: Sequence[str],
        *,
        ro: Sequence[Path],
        rw: Sequence[Path],
        cwd: Path,
        env: dict[str, str],
        timeout: float,
    ) -> subprocess.CompletedProcess[str]: ...


@dataclass(frozen=True)
class LeanSandbox:
    """`bwrap` jail for Lean processes that may load untrusted user code.

    The child gets no network, IPC, or PID sharing with the host (it and any
    descendants die with the sandbox), no capabilities, an allowlisted
    environment, read-only system libraries, read-only `ro` paths, and
    writable `rw` paths only.
    """

    bwrap: Path
    disable_userns: bool = True

    def argv(
        self,
        cmd: Sequence[str],
        *,
        ro: Sequence[Path],
        rw: Sequence[Path],
        cwd: Path,
        env: dict[str, str],
    ) -> list[str]:
        args = [str(self.bwrap), "--unshare-all"]
        if self.disable_userns:
            args += ["--unshare-user", "--disable-userns"]
        args += [
            "--die-with-parent",
            "--new-session",
            "--clearenv",
            "--cap-drop",
            "ALL",
            *_BWRAP_BASE_MOUNTS,
        ]
        binds = [(Path(p), False) for p in ro] + [(Path(p), True) for p in rw]
        # Parents first, so a nested bind keeps its own access mode.
        for path, writable in sorted(binds, key=lambda b: len(b[0].parts)):
            if not path.is_absolute():
                raise ValueError(f"sandbox bind must be absolute: {path}")
            args += ["--bind" if writable else "--ro-bind", str(path), str(path)]
        args += ["--chdir", str(cwd)]
        for key, val in sorted(env.items()):
            args += ["--setenv", key, val]
        return [*args, "--", *cmd]

    def run(
        self,
        cmd: Sequence[str],
        *,
        ro: Sequence[Path],
        rw: Sequence[Path],
        cwd: Path,
        env: dict[str, str],
        timeout: float,
    ) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            self.argv(cmd, ro=ro, rw=rw, cwd=cwd, env=env),
            cwd="/",
            env={},
            capture_output=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
            check=False,
        )

    @classmethod
    def probe(
        cls, candidates: Sequence[Path] = BWRAP_CANDIDATES
    ) -> "LeanSandbox":
        """Return a working sandbox or raise `SandboxUnavailable`.

        Only canonical system paths are considered (never `PATH`).
        """
        errors: list[str] = []
        for cand in candidates:
            try:
                if not cand.is_file():
                    continue
            except OSError:
                continue
            for disable_userns in (True, False):
                sandbox = cls(cand, disable_userns)
                try:
                    proc = sandbox.run(
                        ["/usr/bin/true"],
                        ro=(),
                        rw=(),
                        cwd=Path("/"),
                        env={},
                        timeout=60,
                    )
                except (OSError, subprocess.TimeoutExpired) as exc:
                    errors.append(f"{cand}: {exc}")
                    continue
                if proc.returncode == 0:
                    return sandbox
                errors.append(
                    f"{cand} (disable_userns={disable_userns}): "
                    f"{proc.stderr.strip()[:200]}"
                )
        raise SandboxUnavailable(
            "elaborating untrusted Lean witnesses requires a working bubblewrap "
            "at /usr/bin/bwrap or /bin/bwrap: "
            + ("; ".join(errors) or "not found")
        )


def _copy_regular_tree(src: Path, dst: Path) -> None:
    """Copy a regular file/dir tree from `src` to `dst`, rejecting symlinks."""
    if src.is_symlink() or not src.is_dir():
        raise StageError(f"expected regular directory: {src}")
    dst.mkdir(parents=True, exist_ok=True)
    for root_str, dirs, files in os.walk(src, followlinks=False):
        root = Path(root_str)
        target_dir = dst / root.relative_to(src)
        target_dir.mkdir(parents=True, exist_ok=True)
        for d in dirs:
            if (root / d).is_symlink():
                raise StageError(f"symlink rejected in lean-lib: {root / d}")
        for fname in files:
            p = root / fname
            if p.is_symlink() or not p.is_file():
                raise StageError(f"non-regular file rejected in lean-lib: {p}")
            shutil.copy2(p, target_dir / fname)


def _module_file(base: Path, module: str, suffix: str) -> Path:
    parts = module.split(".")
    return base.joinpath(*parts[:-1]) / (parts[-1] + suffix)


def _lean_env(lean_bin: Path, lean_path: Path | None) -> dict[str, str]:
    """Allowlisted environment for Lean children.

    Built from scratch (never from `os.environ`), so CI credentials such as
    `ACTIONS_RUNTIME_TOKEN` and ambient `LEAN_*`/`LAKE_*`/`LD_*` variables never
    reach processes that elaborate user code.
    """
    bin_dir = lean_bin.parent
    env = {
        "PATH": f"{bin_dir}:/usr/bin:/bin",
        "HOME": "/tmp",
        "TMPDIR": "/tmp",
        "LANG": "C.UTF-8",
        "LC_ALL": "C.UTF-8",
    }
    sysroot = bin_dir.parent
    if (sysroot / "lib" / "lean").is_dir():
        env["LEAN_SYSROOT"] = str(sysroot)
    if lean_path is not None:
        env["LEAN_PATH"] = str(lean_path)
    return env


@dataclass
class _LeanStage:
    """Sandboxed Lean invocations over one staging directory."""

    sandbox: SandboxRunner
    lean_bin: Path
    stage_dir: Path
    lean_memory_mb: int | None
    timeout: float
    _outputs: int = 0

    @property
    def lib_dir(self) -> Path:
        return self.stage_dir / "lib"

    @property
    def toolchain_root(self) -> Path:
        return self.lean_bin.parent.parent

    def _fresh_out_dir(self) -> Path:
        self._outputs += 1
        out = self.stage_dir / "out" / str(self._outputs)
        out.mkdir(parents=True)
        return out

    def run(
        self,
        args: Sequence[str],
        *,
        cwd: Path,
        ro: Sequence[Path],
        lean_path: Path | None,
        out_dir: Path | None = None,
    ) -> subprocess.CompletedProcess[str]:
        """Run Lean with `ro` (plus toolchain) read-only.

        Only `out_dir` (a fresh directory by default) is writable.
        """
        return self.sandbox.run(
            [str(self.lean_bin), *args],
            ro=(self.toolchain_root, *ro),
            rw=(out_dir or self._fresh_out_dir(),),
            cwd=cwd,
            env=_lean_env(self.lean_bin, lean_path),
            timeout=self.timeout,
        )

    def compile_classified(
        self,
        *,
        module: str,
        src: Path,
        root: Path,
        overwrite: bool,
    ) -> tuple[str | None, bool]:
        """Compile `src` into `lib_dir`, returning `(err, is_infrastructure)`.

        Only a clean exit-`1` typecheck/proof rejection with no crash,
        resource-limit, sandbox, import/name-resolution, syntax, or
        warning-as-error linter markers has `is_infrastructure=False`.
        """
        mem = ["-M", str(self.lean_memory_mb)] if self.lean_memory_mb else []
        out_dir = self._fresh_out_dir()
        olean = _module_file(out_dir, module, ".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        proc = self.run(
            [
                *mem,
                "-DwarningAsError=true",
                "-R",
                str(root),
                "-o",
                str(olean),
                str(src),
            ],
            cwd=root,
            ro=(self.lib_dir, root),
            lean_path=self.lib_dir,
            out_dir=out_dir,
        )
        if proc.returncode != 0:
            combined_low = f"{proc.stderr}\n{proc.stdout}".lower()
            is_infra = (
                proc.returncode != 1
                or any(m in combined_low for m in LEAN_COMPILE_INFRA_MARKERS)
                or any(
                    m in combined_low for m in LEAN_COMPILE_NONSEMANTIC_MARKERS
                )
            )
            detail = (proc.stderr or proc.stdout).strip()[:400] or (
                f"exit {proc.returncode}"
            )
            return detail, is_infra
        if olean.is_symlink() or not olean.is_file():
            return f"no regular {olean.name} produced", True
        for suffix in LEAN_OUTPUT_SUFFIXES:
            produced = _module_file(out_dir, module, suffix)
            if not produced.exists() and not produced.is_symlink():
                continue
            if produced.is_symlink() or not produced.is_file():
                return f"non-regular output {produced.name}", True
            dest = _module_file(self.lib_dir, module, suffix)
            if dest.exists() and not overwrite:
                return f"refusing to overwrite staged {dest.name}", True
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(produced, dest)
        return None, False

    def compile(
        self,
        *,
        module: str,
        src: Path,
        root: Path,
        overwrite: bool,
    ) -> str | None:
        """Compile `src` (module `module` under `root`) into `lib_dir`."""
        err, _ = self.compile_classified(
            module=module, src=src, root=root, overwrite=overwrite
        )
        return err
