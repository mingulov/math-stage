#!/usr/bin/env python3
"""Compare packed and explicit native indexes on identical generated queries."""
# SPDX-License-Identifier: Apache-2.0
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LOG = ROOT / "bench/native.json"
SOURCES = ("range/packed_bits.hpp", "range/index.hpp", "bench/native.cpp", "bench/native.py")
SIZES = (16384, 131072, 524289, 1048576)
SHAPES = ("increasing", "notched", "tent", "saw", "flat", "random")
METHODS = ("packed", "explicit")
TRIALS, QUERIES = 5, 32768


def sha(data):
    return hashlib.sha256(data).hexdigest()


def sources():
    return {f: sha((ROOT / f).read_bytes()) for f in SOURCES}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def measure(exe, shape, n, q, repeats):
    case = {"n": n, "shape": shape}
    for r in range(repeats):
        first = None
        for method in (METHODS if r % 2 == 0 else METHODS[::-1]):
            proc = subprocess.run([exe, method, shape, str(n), str(q)], capture_output=True)
            require(proc.returncode == 0, proc.stderr.decode(errors="replace")[:2000])
            require(len(proc.stdout) == 24 * q, "incomplete answers")
            if first is None:
                first = proc.stdout
            require(proc.stdout == first, f"answer mismatch: {shape} n={n}, trial={r}")
            digest = sha(proc.stdout)
            require(case.setdefault("sha256", digest) == digest, "trial mismatch")
            build, query, rss, *sizes, checks = map(int, proc.stderr.split())
            require(len(sizes) == 5 and checks == min(16, q), "bad counters")
            data = case.setdefault(method, {"bytes": sizes, "trials": []})
            require(data["bytes"] == sizes, "capacities changed between trials")
            data["trials"].append([build, query, rss])
    return case


def summary(row, q):
    out = []
    for key in METHODS:
        data = row[key]
        build, query, peak = zip(*data["trials"])
        out.append(f"{sum(data['bytes']) / 2**20:.2f} {max(peak)/1024:.1f} "
                   f"{statistics.median(build)/1e6:.2f} {statistics.median(query)/q/1000:.3f}")
    print(row["n"], row["shape"], *out, flush=True)


def inspect(report):
    require(report["sources"] == sources(), "source hash mismatch")
    require((report["queries"], report["repeats"]) == (QUERIES, TRIALS), "bad parameters")
    expected = [(n, shape) for n in SIZES for shape in SHAPES]
    require([(r["n"], r["shape"]) for r in report["results"]] == expected, "missing cases")
    for row in report["results"]:
        require(len(bytes.fromhex(row["sha256"])) == 32, "bad digest")
        for key in METHODS:
            b = row[key]["bytes"]
            require(len(b) == 5 and all(type(v) is int and v >= 0 for v in b), "bad sizes")
            trials = row[key]["trials"]
            require(len(trials) == TRIALS, "missing trials")
            for trial in trials:
                require(len(trial) == 3 and all(type(v) is int and v > 0 for v in trial),
                        "bad trial")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="validate archived log and sources")
    mode.add_argument("--record", type=Path, help="run full benchmark, write a new log")
    mode.add_argument("--replay", action="store_true", help="check full answer digests once")
    parser.add_argument("--cpu", type=int, help="pin to this logical CPU")
    args = parser.parse_args()
    print("n shape   packed: retained_MiB peak_MiB build_ms query_us   explicit: same")
    if args.check or args.replay:
        report = json.loads(LOG.read_text())
        inspect(report)
        if args.check:
            for row in report["results"]:
                summary(row, QUERIES)
            print("Checked archived source hashes and row structure, not a timing replay.")
            return
    if args.record and args.record.exists():
        parser.error("--record requires a new output file")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    flags = ["-std=gnu++17", "-O3", "-march=native", "-DNDEBUG"]
    cxx = os.environ.get("CXX", "g++")
    exe = ROOT / "build/native-bench"
    exe.parent.mkdir(exist_ok=True)
    subprocess.run([cxx, *flags, "bench/native.cpp", "-o", exe], cwd=ROOT, check=True)
    full = args.record or args.replay
    q, repeats = QUERIES if full else 64, TRIALS if args.record else 1
    rows = []
    for n in (SIZES if full else (1025,)):
        for shape in SHAPES:
            row = measure(exe, shape, n, q, repeats)
            if args.replay:
                require(report["results"][len(rows)]["sha256"] == row["sha256"],
                        f"archive mismatch {shape} {n}")
            summary(row, q)
            rows.append(row)
    if args.record:
        cpuinfo = Path("/proc/cpuinfo").read_text().splitlines()
        cpu = next(line.split(":", 1)[1].strip() for line in cpuinfo
                   if line.startswith("model name"))
        log = {
            "cpu": cpu, "affinity": sorted(os.sched_getaffinity(0)),
            "system": [platform.system(), platform.machine(), sys.byteorder],
            "compiler": subprocess.check_output([cxx, "--version"], text=True).splitlines()[0],
            "flags": flags, "sources": sources(), "queries": q, "repeats": repeats,
            "bytes": ["object", "prefix", "nodes", "directories", "pool_or_catalogs"],
            "trials": ["build_ns", "total_query_ns", "process_build_peak_KiB"],
            "results": rows,
        }
        inspect(log)
        with args.record.open("x", encoding="utf-8") as out:
            json.dump(log, out, indent=2)
            out.write("\n")
    print(f"PASS {len(rows)} cases, {q} queries per case, {repeats} paired trials")


if __name__ == "__main__":
    main()
