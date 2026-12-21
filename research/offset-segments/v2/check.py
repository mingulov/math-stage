#!/usr/bin/env python3
"""Replay the OMSS working revision without downloading any datasets."""
# SPDX-License-Identifier: Apache-2.0
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
CONTROLS = ("linear_peel", "linear_range", "local_range", "linear_ties",
            "linear_select", "guard_tree", "slab_peel", "weighted_ties",
            "radix_range", "offset_cover", "omss_check", "epoch_gate")


def run(*args):
    print("+", *args, flush=True)
    subprocess.run(args, cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=["all", "controls", "weighted", "contest"],
                        default="all", nargs="?")
    suite = parser.parse_args().suite
    if not __debug__:
        raise SystemExit("Enable assertions for the exact controls.")
    if suite in ("all", "controls"):
        for name in CONTROLS:
            run(sys.executable, "-B", f"controls/{name}.py")
    with tempfile.TemporaryDirectory() as tmp:
        def compile_cpp(src, *flags):
            binary = Path(tmp) / src.stem
            run("g++", "-std=c++17", "-O2", "-Wall", "-Wextra", *flags,
                src, "-o", binary)
            return binary

        if suite in ("all", "weighted"):
            for src in sorted((ROOT / "weighted").glob("check_*.cpp")):
                run(compile_cpp(src))
        if suite in ("all", "contest"):
            editorial = compile_cpp(ROOT.parent / "contest/editorial.cpp")
            for src in sorted((ROOT / "contest").glob("*.cpp")):
                candidate = compile_cpp(src, "-DSTRICT_PORTABLE")
                run(sys.executable, "-B", "../tests/contest.py", "--no-python",
                    "--cpp", candidate, "--baseline", editorial)
    print("PASS", suite)


if __name__ == "__main__":
    main()
