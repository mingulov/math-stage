#!/usr/bin/env python3
"""Benchmark complete solver processes on Linux; generation/checks are untimed."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import tempfile
import time

from generate import CASES, SEED

ROOT = Path(__file__).resolve().parents[1]
PROGRAMS = {
    "cartesian_cpp": [str(ROOT / "build" / "solve")],
    "editorial_cpp": [str(ROOT / "build" / "editorial")],
    "integer_python": [sys.executable, str(ROOT / "contest" / "solve.py")],
}


def digest(path):
    result = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            result.update(chunk)
    return result.hexdigest()


def measure(argv, source, target):
    # wait4 returns the individual child's peak RSS on Linux, not a cumulative
    # high-water mark spanning the generator, verifier and previous runs.
    with source.open("rb") as inp, target.open("wb") as out:
        actions = [(os.POSIX_SPAWN_DUP2, inp.fileno(), 0),
                   (os.POSIX_SPAWN_DUP2, out.fileno(), 1)]
        tic = time.perf_counter_ns()
        pid = os.posix_spawn(argv[0], argv, os.environ, file_actions=actions)
        _, code, usage = os.wait4(pid, 0)
        elapsed = (time.perf_counter_ns()-tic)/1_000_000
    if code != 0:
        raise RuntimeError(f"Child failed: {argv} status={code}")
    return {"wall_ms": round(elapsed, 2),
            "cpu_ms": round((usage.ru_utime+usage.ru_stime)*1000, 2),
            "rss_kib": usage.ru_maxrss}


def verify(source, result):
    with source.open("rb") as inp:
        n, q = map(int, inp.readline().split())
        a = list(map(int, inp.readline().split()))
        xs = list(map(int, inp.readline().split()))
    if len(a) != n or len(xs) != q:
        raise ValueError("wrong generated dimensions")
    ix = sorted(set(range(min(4, q))) | {q//3, 2*q//3, q-1})
    targets = {}
    count = 0
    with result.open("rb") as stream:
        for i, ln in enumerate(stream):
            if i in ix:
                targets[i] = int(ln)
            count += 1
    if count != q:
        raise ValueError("wrong output line count")
    for i in ix:
        x = xs[i]
        end = best = a[0] + x
        for v in a[1:]:
            end = (end if end > 0 else 0) + v + x
            if end > best:
                best = end
        if targets[i] != best:
            raise ValueError(f"Mismatch at query {i}, X={x}, expected {best}")
    return len(ix)


def main():
    if len(sys.argv) > 1 and sys.argv[1] == "--verify":
        print(verify(Path(sys.argv[2]), Path(sys.argv[3])))
        return
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", choices=CASES, nargs="+", default=CASES)
    ap.add_argument("--n", type=int, default=10**6)
    ap.add_argument("--q", type=int, default=10**6)
    ap.add_argument("--trials", type=int, default=3)
    ap.add_argument("--cpu", type=int, help="pin all runs to this logical CPU")
    ap.add_argument("--output", type=Path, default=ROOT / "build" / "timings.json")
    ap.add_argument("--sanitizers", action="store_true", help="run both C++ sanitizer builds only")
    args = ap.parse_args()
    if args.trials < 1:
        ap.error("trials must be positive")
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    programs = PROGRAMS if not args.sanitizers else {
        k+"_san": [v[0]+"-san"] for k, v in PROGRAMS.items() if k.endswith("_cpp")}
    cpu = next((s.split(":", 1)[1].strip()
                for s in Path("/proc/cpuinfo").read_text().splitlines()
                if s.startswith("model name")), platform.machine())
    info = {"system": platform.system(), "machine": platform.machine(), "cpu": cpu,
            "affinity": sorted(os.sched_getaffinity(0)),
            "compiler": subprocess.check_output(["g++", "--version"], text=True).splitlines()[0],
            "interpreter": platform.python_implementation()+" "+platform.python_version(),
            "seed": SEED, "N": args.n, "Q": args.q, "trials": args.trials,
            "source_sha256": {p.name: digest(p) for p in sorted((ROOT / "contest").glob("*"))
                              if p.suffix in (".cpp", ".py")},
            "cases": {}}
    with tempfile.TemporaryDirectory(dir=ROOT / "build") as directory:
        source, out = Path(directory) / "in", Path(directory) / "out"
        for case in args.cases:
            with source.open("wb") as f:
                subprocess.run([sys.executable, str(ROOT / "bench" / "generate.py"), case,
                                "--n", str(args.n), "--q", str(args.q)], stdout=f, check=True)
            data = {"input_sha256": digest(source), "runs": {k: [] for k in programs}}
            order = list(programs)
            for _ in range(args.trials):
                for name in order:
                    run = measure(programs[name], source, out)
                    h = digest(out)
                    if data.setdefault("output_sha256", h) != h:
                        raise ValueError(f"{case}: output mismatch for {name}")
                    data["runs"][name].append(run)
                order = order[1:]+order[:1]
            data["independent_queries"] = int(subprocess.check_output(
                [sys.executable, __file__, "--verify", str(source), str(out)]))
            info["cases"][case] = data
            args.output.write_text(json.dumps(info, indent=2)+"\n")
            for name, runs in data["runs"].items():
                middle = statistics.median(r["wall_ms"] for r in runs)
                peak = max(r["rss_kib"] for r in runs)
                print(f"{case:13} {name:20} {middle:9.2f} ms  {peak/1024:7.1f} MiB",
                      flush=True)


if __name__ == "__main__":
    main()
