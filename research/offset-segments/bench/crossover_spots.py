#!/usr/bin/env python3
"""Matched 128-query controls and high-Q check of the tight baseline crossover."""
# SPDX-License-Identifier: Apache-2.0
import argparse
import json
import os
from pathlib import Path
import statistics
import subprocess

from crossover import (ARCHIVE, FLAGS, PROFILES, ROOT, comparison, inspect, need,
                       paired, per_query, run, sha, sources)

LOG = ROOT / "bench/crossover-spots.json"
Q, REPEATS = 128, 5
SPOTS = ((16384,"notched"), (1048576,"notched"))
LONG = (1048576,"saw",131072,6)


def manifest():
    return dict(sources(), **{"bench/crossover_spots.py": sha(Path(__file__).read_bytes())})


def long_pair(exe, original):
    """Time the high-Q side of the projected packed/tight saw crossover."""
    n, shape, q, repeats = LONG
    row = {"n": n, "shape": shape, "q": q, "repeats": repeats, "methods": {}, "old_prefix": {}}
    for t in range(repeats):
        order = ("packed", "tight") if t%2 == 0 else ("tight", "packed")
        first = None
        for method in order:
            setup, memory, records, times, raw, _ = run(exe,method,shape,n,q,t%len(PROFILES),t%2)
            v = row["methods"].setdefault(method, {"bytes": memory, "records": records, "trials": []})
            need(v["bytes"] == memory and v["records"] == records, "nondeterministic construction")
            v["trials"].append(setup + [times[p] for p in PROFILES])
            digests = {key: sha(out) for key,out in raw.items()}
            need(row.setdefault("digests",digests)==digests, "high-Q outputs changed")
            need(sha(raw["mixed"][:32768*24]) == original["digests"]["mixed"], "prefix mismatch")
            row["old_prefix"][method] = original["digests"]["mixed"]
            if first is None:
                first = raw
            else:
                need(first == raw, "high-Q paired outputs differ")
    return row


def validate(log):
    need(log["sources"] == manifest() and log["q"] == Q and log["repeats"] == REPEATS,
         "spot checksum or dimensions")
    need([(row["n"],row["shape"]) for row in log["rows"]] == list(SPOTS), "spot cases")
    for row in log["rows"]:
        need(row["digests"] == row["scan_digests"], "not matched to the full batch")
        for impl in row["methods"].values():
            need(len(impl["trials"]) == REPEATS and
                 all(len(t) == 12 and all(type(v) is int and v > 0 for v in t) for t in impl["trials"]),
                 "invalid spot trials")
    row = log["long"]
    need((row["n"],row["shape"],row["q"],row["repeats"]) == LONG and
         set(row["methods"]) == set(row["old_prefix"]) == {"packed","tight"} and
         row["old_prefix"]["packed"] == row["old_prefix"]["tight"] and
         set(row["digests"]) == set(PROFILES), "invalid high-Q case")
    for impl in row["methods"].values():
        need(len(impl["trials"]) == LONG[-1] and
             all(len(t) == 12 and all(type(v) is int and v > 0 for v in t) for t in impl["trials"]),
             "invalid high-Q trials")


def report(log):
    for row in log["rows"]:
        vals = []
        for method,m in row["methods"].items():
            work = [(0 if method == "scan" else t[0])+Q*per_query(t,"mixed",method,Q)
                    for t in m["trials"]]
            vals.append(f"{method}={statistics.median(work)/1e6:.3f} ms")
        print(row["n"],row["shape"],"Q=128",*vals)
        print("   paired mixed packed/scan:",comparison(row,"scan","mixed",Q))
    row = log["long"]
    totals = [statistics.median(t[0]+row["q"]*per_query(t,"mixed",method,row["q"])
                                for t in row["methods"][method]["trials"])/1e6
              for method in ("packed","tight")]
    print(row["n"],row["shape"],f"Q={row['q']}",
          f"packed={totals[0]:.3f} ms tight={totals[1]:.3f} ms",
          comparison(row,"tight","mixed",row["q"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", type=Path)
    parser.add_argument("--cpu",type=int)
    args = parser.parse_args()
    if not args.record:
        log = json.loads(LOG.read_text())
        validate(log)
        report(log)
        return
    if args.cpu is not None:
        os.sched_setaffinity(0,{args.cpu})
    if args.record.exists() or len(os.sched_getaffinity(0)) != 1:
        parser.error("--record needs a fresh output and single-CPU affinity")
    main_log = json.loads(ARCHIVE.read_text())
    inspect(main_log)
    exe = ROOT / "build/range-crossover"
    exe.parent.mkdir(exist_ok=True)
    compiler = os.environ.get("CXX","g++")
    subprocess.run([compiler,*FLAGS,"bench/crossover.cpp","-o",exe],cwd=ROOT,check=True)
    cpu = next(l.split(":",1)[1].strip() for l in Path("/proc/cpuinfo").read_text().splitlines()
               if l.startswith("model name"))
    log = {"sources": manifest(), "q": Q, "repeats": REPEATS, "flags": list(FLAGS),
           "cpu": cpu, "affinity": sorted(os.sched_getaffinity(0)),
           "compiler": subprocess.check_output([compiler,"--version"],text=True).splitlines()[0],
           "rows": [paired(exe,shape,n,Q,REPEATS) for n,shape in SPOTS],
           "long": long_pair(exe,next(z for z in main_log["rows"]
                                      if (z["n"],z["shape"]) == LONG[:2]))}
    validate(log)
    with args.record.open("x",encoding="utf-8") as out:
        json.dump(log,out,separators=(",",":"))
        out.write("\n")
    report(log)


if __name__ == "__main__":
    main()
