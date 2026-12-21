#!/usr/bin/env python3
"""Verify the active Lean version and all checked-out Lake dependency commits."""
import json
from pathlib import Path
import re
import subprocess


def out(*argv):
    return subprocess.check_output(argv, text=True).strip()


toolchain = Path("lean-toolchain").read_text().strip()
version = toolchain.split(":v", 1)[-1]
if out("lean", "--version").split()[2].rstrip(",") != version:
    raise SystemExit(f"Use {toolchain}")
manifest = json.loads(Path("lake-manifest.json").read_text())
for package in manifest["packages"]:
    name, rev = package["name"], package["rev"]
    if package["type"] != "git" or not re.fullmatch(r"[a-f0-9]{40}|[a-f0-9]{64}", rev):
        raise SystemExit(f"Unpinned package: {name}")
    root = Path(manifest["packagesDir"]) / name
    actual = out("git", "-C", str(root), "rev-parse", "HEAD")
    if actual != rev:
        raise SystemExit(f"Wrong revision: {name} has {actual}, expected {rev}")
    if out("git", "-C", str(root), "status", "--porcelain", "--untracked-files=no"):
        raise SystemExit(f"Tracked changes in {name}")
    print(f"{name}: {actual}")
print(f"Verified {toolchain} and {len(manifest['packages'])} dependency checkouts.")
