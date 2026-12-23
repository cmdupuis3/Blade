"""Finding the Blade compiler, running `blade build-lib`, and the cache of built libraries."""

import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from ._errors import BladeCompileError, BladeError
from ._types import demangle

ABI = 1
_WINDOWS = sys.platform == "win32"
_LIB = "lib.dll" if _WINDOWS else "lib.dylib" if sys.platform == "darwin" else "lib.so"


def compiler():
    """BLADE_EXE, else the build of the checkout this package sits in, else `blade` on PATH."""
    named = os.environ.get("BLADE_EXE")
    if named:
        if not Path(named).is_file():
            raise BladeError("", f"BLADE_EXE names no file: {named}")
        return Path(named)
    exe = "Blade.exe" if _WINDOWS else "Blade"
    built = Path(__file__).resolve().parents[2] / "bin" / "Release" / "net10.0" / exe
    if built.is_file():
        return built
    found = shutil.which("blade")
    if found:
        return Path(found)
    raise BladeError("", "no Blade compiler: set BLADE_EXE to its path, or put `blade` on PATH")


def cache_dir():
    """BLADE_PYTHON_CACHE, else the user's cache directory. Deleting it is always safe."""
    named = os.environ.get("BLADE_PYTHON_CACHE")
    if named:
        return Path(named)
    if _WINDOWS:
        return Path(os.environ.get("LOCALAPPDATA") or Path.home() / "AppData" / "Local") / "Blade" / "python-cache"
    return Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "blade" / "python"


def _stamp(path):
    try:
        s = os.stat(path)
        return f"{path}|{s.st_size}|{s.st_mtime_ns}"
    except OSError:
        return str(path)


def _toolchain(exe):
    """All that decides what a source text compiles to, besides the text: the compiler, g++, their settings, the CPU."""
    dll = exe.with_name("Blade.dll")
    settings = sorted(f"{k}={v}" for k, v in os.environ.items()
                      if (k.startswith("BLADE_") and k not in ("BLADE_EXE", "BLADE_PYTHON_CACHE")) or k == "OPENBLAS_DIR")
    return [_stamp(exe), _stamp(dll), _stamp(shutil.which("g++") or "g++"), platform.node(), platform.processor(), *settings]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def _current(manifest, own):
    """Are the files the build read besides `own` unchanged? (`own` is part of the key.)"""
    for s in manifest["sources"]:
        if Path(s["path"]) != own:
            try:
                if digest(Path(s["path"]).read_bytes()) != s["sha256"]:
                    return False
            except OSError:
                return False
    return True


def build(path, text_digest, wrapper="", exports=None, compile=True):
    """(directory, manifest) of the library for `path` with `wrapper` appended, from the cache when it is there.

    compile=False stops at the manifest."""
    exe = compiler()
    parts = [str(ABI), str(path), text_digest, wrapper, ",".join(exports or ()), str(compile), *_toolchain(exe)]
    key = digest("\0".join(parts).encode())[:32]
    home = cache_dir() / key
    if (home / "manifest.json").is_file():
        manifest = json.loads((home / "manifest.json").read_text(encoding="utf-8"))
        if _current(manifest, path):
            return home, manifest
        # A module it imports changed. The old library may be loaded, so the new one gets a directory of its own.
        stamps = [digest(Path(s["path"]).read_bytes()) if Path(s["path"]).is_file() else "" for s in manifest["sources"]]
        home = cache_dir() / digest("\0".join([key, *stamps]).encode())[:32]
        if (home / "manifest.json").is_file():
            manifest = json.loads((home / "manifest.json").read_text(encoding="utf-8"))
            if _current(manifest, path):
                return home, manifest
    cache_dir().mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="build-", dir=cache_dir()))
    try:
        command = [str(exe), "build-lib", str(path), "--manifest", str(work / "manifest.json"), "-o", str(work / _LIB)]
        if wrapper:
            (work / "wrapper.blade").write_text(wrapper, encoding="utf-8", newline="\n")
            command += ["--append", str(work / "wrapper.blade")]
        if exports:
            command += ["--export", ",".join(exports)]
        if not compile:
            command += ["--no-compile"]
        done = subprocess.run(command, stdin=subprocess.DEVNULL, capture_output=True, encoding="utf-8", errors="replace",
                              creationflags=subprocess.CREATE_NO_WINDOW if _WINDOWS else 0)
        if done.returncode != 0:
            report = demangle((done.stderr or done.stdout).strip())
            code = re.search(r"error\[(BL\d+)\]", report)
            raise BladeCompileError(code.group(1) if code else "", report)
        manifest = json.loads((work / "manifest.json").read_text(encoding="utf-8"))
        if manifest.get("abi") != ABI:
            raise BladeError("", f"{exe} speaks version {manifest.get('abi')} of the library interface; this package needs {ABI}")
        if any(Path(s["path"]) == path and s["sha256"] != text_digest for s in manifest["sources"]):
            raise BladeError("", f"{path} changed after it was loaded; load it again")
        try:
            os.rename(work, home)
        except OSError:
            # Another process built the same library first (or an outdated directory is in use): keep whichever is whole.
            if not (home / "manifest.json").is_file():
                raise
        return home, manifest
    finally:
        shutil.rmtree(work, ignore_errors=True)


def library_file(home):
    return home / _LIB
