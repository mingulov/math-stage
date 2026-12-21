#!/usr/bin/env python3
"""Check archived run provenance, then summarize comparable runs."""
import contextlib
import hashlib
import io
import math
import json
from pathlib import Path
import statistics
import sys

from generate import CASES
import official

BENCH = Path(__file__).resolve().parent
PROGRAMS = ("cartesian_cpp", "editorial_cpp", "integer_python")


def read(name, q, trials, programs):
    data = json.loads((BENCH / name).read_text())
    if (data["N"], data["Q"], data["trials"]) != (10**6, q, trials):
        raise ValueError(f"{name}: wrong dimensions")
    if set(data["cases"]) != set(CASES):
        raise ValueError(f"{name}: wrong datasets")
    if set(data["source_sha256"]) != {"solve.cpp", "solve.py", "editorial.cpp"}:
        raise ValueError(f"{name}: wrong source list")
    for path, digest in data["source_sha256"].items():
        if hashlib.sha256((BENCH.parent / "contest" / path).read_bytes()).hexdigest() != digest:
            raise ValueError(f"{name}: source changed: {path}")
    for case, record in data["cases"].items():
        if record["independent_queries"] != min(q, 7):
            raise ValueError(f"{name}: {case} missing independent checks")
        if set(record["runs"]) != set(programs):
            raise ValueError(f"{name}: {case} wrong programs")
        for p in programs:
            if len(record["runs"][p]) != trials:
                raise ValueError(f"{name}: {case} missing trials for {p}")
    return data


def validate_tables(big, small, san):
    koi = json.loads((BENCH / "official.json").read_text())
    koi_san = json.loads((BENCH / "official-san.json").read_text())
    for data in (small, san, koi, koi_san):
        for key in ("system", "machine", "cpu", "affinity", "compiler", "interpreter",
                    "source_sha256"):
            if data[key] != big[key]:
                raise ValueError(f"mismatched {key}")
    doc = (BENCH / "README.md").read_text(encoding="utf-8")
    for data in (koi, koi_san):
        if (data["archive_bytes"], data["uncompressed_bytes"]) != (1357333423, 3063004016):
            raise ValueError("archive size mismatch")
        with contextlib.redirect_stdout(io.StringIO()):
            official.report(data)
    for name in koi["cases"]:
        for key in ("N", "Q"):
            if koi["cases"][name][key] != koi_san["cases"][name][key]:
                raise ValueError(f"official case {name}: dimensions changed")
    for data in (big, small, san, koi, koi_san):
        instrumented = data is san or data is koi_san
        expected = [p+"_san" for p in PROGRAMS[:2]] if instrumented else PROGRAMS
        for name, case in data["cases"].items():
            runs = case["runs"]
            maximum = "N" not in case or case["N"] == case["Q"] == 10**6
            count = 5 if maximum and not instrumented else 1
            if set(expected) != set(runs) or any(len(x) != count for x in runs.values()):
                raise ValueError(f"{name}: wrong program list or run count")
            for observations in runs.values():
                for obs in observations:
                    for key in ("wall_ms", "cpu_ms", "rss_kib"):
                        if not math.isfinite(obs[key]) or obs[key] < 0:
                            raise ValueError(f"{name}: bad {key}")
            if maximum and not instrumented and row(name, runs) not in doc.splitlines():
                raise ValueError(f"{name}: wrong table entry in README")


def row(name, runs):
    times = [statistics.median(r["wall_ms"] for r in runs[p]) for p in PROGRAMS]
    memory = [max(r["rss_kib"] for r in runs[p])/1024 for p in PROGRAMS]
    cells = [f"{t:.2f} / {m:.1f}" for t, m in zip(times, memory)]
    return f"| {name} | {' | '.join(cells)} | {times[1]/times[0]:.2f}× |"


def main():
    big = read("full.json", 10**6, 5, PROGRAMS)
    small = read("build-dominated.json", 1, 5, PROGRAMS)
    san = read("sanitized.json", 10**6, 1, [p+"_san" for p in PROGRAMS[:2]])
    for key in ("system", "machine", "cpu", "compiler", "interpreter", "seed"):
        if not big[key] == small[key] == san[key]:
            raise ValueError(f"mismatched {key}")
    for case in CASES:
        for field in ("input_sha256", "output_sha256"):
            if big["cases"][case][field] != san["cases"][case][field]:
                raise ValueError(f"{case}: {field} disagrees with sanitizer run")
    validate_tables(big, small, san)
    if "--check" in sys.argv:
        print("PASS: five logs, trial counts, source hashes, synthetic I/O hashes, 28 table rows")
        return
    for data in (big, small):
        print(f"N = {data['N']:,}, Q = {data['Q']:,}\n")
        print("| Data | Linear C++ | KOI C++ | Python | C++ ratio |")
        print("|:-----|-----------:|--------:|-------:|----------:|")
        for case in CASES:
            runs = data["cases"][case]["runs"]
            print(row(case, runs))
        print()


if __name__ == "__main__":
    main()
