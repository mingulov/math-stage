#!/usr/bin/env python3
"""Replay KOI's immutable seqquery.zip without extracting the entire archive."""
import argparse
import json
import os
from pathlib import Path
import platform
import re
import shutil
import statistics
import subprocess
import tempfile
import zipfile

from run import ROOT, PROGRAMS, digest, measure

ARCHIVE = "https://assets.koi.or.kr/koi/2025/2/tests/seqquery.zip"
SHA256 = "4d562f81dab3349e0f2af7649899153bdf097fff34e475cdf6c707397052c670"


def same(a, b):
    with a.open("rb") as left, b.open("rb") as right:
        for i in iter(lambda: left.read(65536), b""):
            if i != right.read(len(i)):
                return False
        return not right.read(1)


def copy(file, key, path):
    with file.open(key) as data, path.open("wb") as target:
        shutil.copyfileobj(data, target, 65536)


def replay(args):
    if digest(args.archive) != SHA256:
        raise ValueError(f"Expected {ARCHIVE}, SHA-256 {SHA256}")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    cpu = next((s.split(":", 1)[1].strip()
                for s in Path("/proc/cpuinfo").read_text().splitlines()
                if s.startswith("model name")), platform.machine())
    programs = PROGRAMS if not args.sanitizers else {
        k+"_san": [v[0]+"-san"] for k, v in PROGRAMS.items() if k.endswith("_cpp")}
    info = {"url": ARCHIVE, "archive_sha256": SHA256,
            "archive_bytes": args.archive.stat().st_size,
            "system": platform.system(), "machine": platform.machine(), "cpu": cpu,
            "affinity": sorted(os.sched_getaffinity(0)),
            "compiler": subprocess.check_output(["g++", "--version"], text=True).splitlines()[0],
            "interpreter": platform.python_implementation()+" "+platform.python_version(),
            "source_sha256": {p.name: digest(p) for p in sorted((ROOT / "contest").glob("*"))
                              if p.suffix in (".cpp", ".py")},
            "cases": {}}
    with zipfile.ZipFile(args.archive) as z, tempfile.TemporaryDirectory(dir=ROOT/"build") as d:
        src, ref, out = [Path(d)/k for k in ("in", "ref", "out")]
        names = sorted((p.partition(".")[0] for p in z.namelist()
                        if re.fullmatch(r"\d+\.in\.txt", p)), key=int)
        mapping = json.loads(z.read("subtasks_tests_mapping.json"))
        if set(names) != {x for group in mapping.values() for x in group}:
            raise ValueError("unexpected test mapping")
        info["members"] = len(z.infolist())
        info["uncompressed_bytes"] = sum(x.file_size for x in z.infolist())
        info["subtask_sizes"] = {k: len(v) for k, v in mapping.items()}
        for number, name in enumerate(names):
            copy(z, name+".in.txt", src)
            copy(z, name+".out.txt", ref)
            with src.open("rb") as reader:
                n, q = map(int, reader.readline().split())
            with ref.open("rb") as reader:
                lines = sum(block.count(b"\n") for block in iter(lambda: reader.read(65536), b""))
            if q != lines:
                raise ValueError(f"{name}: mismatching official answer count")
            trials = args.max_trials if n == q == 10**6 else 1
            runs = {k: [] for k in programs}
            order = list(programs)
            for t in range(trials):
                i = (number+t) % len(order)
                for key in order[i:]+order[:i]:
                    run = measure(programs[key], src, out)
                    if not same(out, ref):
                        raise ValueError(f"Output mismatch: {key}, test {name}")
                    runs[key].append(run)
            info["cases"][name] = {"N": n, "Q": q, "runs": runs}
            if name == names[-1] or trials > 1 or number % 10 == 0:
                args.output.write_text(json.dumps(info, indent=2)+"\n")
                print(f"PASS {name}: N={n}, Q={q}, {trials} trial(s)", flush=True)
    return info


def report(info):
    if info["archive_sha256"] != SHA256:
        raise ValueError("archive digest mismatch")
    for path, digest0 in info["source_sha256"].items():
        if digest(ROOT / "contest" / path) != digest0:
            raise ValueError(f"solver changed: {path}")
    cases = info["cases"]
    if sorted(map(int, cases.keys())) != list(range(1, 155)):
        raise ValueError("incomplete test set")
    full = {k: c for k, c in cases.items() if c["N"] == c["Q"] == 10**6}
    sizes = {k: sum(c[k] for c in cases.values()) for k in ("N", "Q")}
    print(f"{len(cases)} cases, {sizes['N']:,} elements, {sizes['Q']:,} queries, "
          f"{len(full)} maximum-size cases.")
    sanitized = "cartesian_cpp_san" in cases["01"]["runs"]
    programs = ["cartesian_cpp_san", "editorial_cpp_san"] if sanitized else list(PROGRAMS)
    if len(full) != 12 or sizes != {"N": 41481902, "Q": 132005433}:
        raise ValueError("unexpected number or size of official tests")
    for p in programs:
        trials = sum(len(c["runs"][p]) for c in cases.values())
        peak = max(r["rss_kib"] for c in cases.values() for r in c["runs"][p])
        totals = sum(statistics.median(r["wall_ms"] for r in c["runs"][p])
                     for c in cases.values())
        print(f"{p}: {trials} processes, sum of per-case median times {totals/1000:.3f} s, "
              f"max RSS {peak/1024:.1f} MiB")
    if sanitized:
        return
    print("\n| Official ID | Linear C++ | KOI C++ | Python | C++ ratio |")
    print("|:------------|-----------:|--------:|-------:|----------:|")
    for k, c in full.items():
        runs = c["runs"]
        ts = [statistics.median(r["wall_ms"] for r in runs[p]) for p in PROGRAMS]
        ms = [max(r["rss_kib"] for r in runs[p])/1024 for p in PROGRAMS]
        cells = [f"{t:.2f} / {m:.1f}" for t, m in zip(ts, ms)]
        print(f"| {k} | {' | '.join(cells)} | {ts[1]/ts[0]:.2f}× |")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("archive", nargs="?", type=Path)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--max-trials", type=int, default=5)
    parser.add_argument("--sanitizers", action="store_true")
    parser.add_argument("--output", type=Path, default=ROOT/"build"/"official.json")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.report:
        report(json.loads(args.report.read_text()))
        return
    if not args.archive or args.max_trials < 1:
        parser.error("supply the official zip and a positive trial count")
    report(replay(args))


if __name__ == "__main__":
    main()
