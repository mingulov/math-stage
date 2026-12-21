#!/usr/bin/env python3
"""Replay exact range answers, record paired trials, or analyze an archived run."""
# SPDX-License-Identifier: Apache-2.0
import argparse
import hashlib
import itertools
from fractions import Fraction
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "bench/crossover.json"
PROFILES = ("mixed", "positive", "zero", "short", "local", "full", "nearfull", "small")
SHAPES = ("increasing", "notched", "tent", "saw", "flat", "random")
METHODS = ("packed", "tight", "jk_linear", "jk_sakai", "scan")
SOURCES = ("range/index.hpp", "range/packed_bits.hpp", "bench/range_baselines.hpp",
           "bench/crossover.cpp", "bench/crossover.py", "tests/range_baselines.cpp")
FLAGS = ("-std=gnu++17", "-O3", "-march=native", "-DNDEBUG")
FIELDS = ("build_ns", "before_HWM_KiB", "build_HWM_KiB", "after_build_RSS_KiB")
Q = 32768
SIZES = (16384, 131072, 1048576)
CASES = tuple(itertools.product(SIZES, SHAPES)) + ((524289, "notched"), (524289, "random"))


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def sources():
    return {f: sha((ROOT / f).read_bytes()) for f in SOURCES}


def old_digests():
    old = json.loads((ROOT / "bench/native.json").read_text())
    need(old["queries"] == Q, "original suite Q changed")
    return {(r["n"], r["shape"]): r["sha256"] for r in old["results"]}


def count(profile, method, q):
    if profile == "small":
        q = min(q, 1024)
    if method == "scan" and profile not in ("short", "local"):
        q = min(q, 128)
    return q


def geometry(n):
    h = (n-1).bit_length()
    return 1 << h, 1 << ((max(1, h)-1).bit_length())


def run(exe, method, shape, n, q, rotate, reverse):
    p = subprocess.run([exe, method, shape, str(n), str(q), str(rotate), str(reverse)],
                       capture_output=True, timeout=600, check=False)
    err = p.stderr.decode(errors="replace").splitlines()
    need(not p.returncode and len(err) == 1+len(PROFILES), (n, shape, method, err))
    header = err[0].split()
    need(header[0] == "build" and len(header) == 13, err[0])
    setup = list(map(int, header[1:]))
    raw, times, workloads, pos = {}, {}, {}, 0
    for line in err[1:]:
        profile, *fields = line.split()
        sz, elapsed, *stats = map(int, fields)
        lo, hi, total, positive, zero = stats
        need(0 < lo <= hi <= n and sz*lo <= total <= sz*hi and
             0 <= positive <= sz and 0 <= zero <= sz-positive, (method,line))
        workloads[profile] = stats
        need(profile in PROFILES and profile not in raw and sz == count(profile, method, q)
             and elapsed > 0, (method, line))
        raw[profile] = p.stdout[pos:pos+sz*24]
        times[profile] = elapsed
        pos += sz*24
    need(pos == len(p.stdout), "truncated binary answers")
    return setup[:4], setup[4:9], setup[9:], times, raw, workloads


def paired(exe, shape, n, q, repeats):
    cap, block = geometry(n)
    row = {"n": n, "shape": shape, "N": cap, "B": block, "digests": {}, "scan_digests": {},
           "methods": {}, "orders": [], "workloads": {}}
    first = CASES.index((n, shape)) if (n, shape) in CASES else 0
    for trial in range(repeats):
        shift = (trial+first) % len(METHODS)
        methods = list(METHODS[shift:] + METHODS[:shift])
        # Five trials give every method one position in the order.
        row["orders"].append(methods)
        reference, scanned = None, None
        for method in methods:
            setup, memory, records, times, raw, workloads = run(
                exe, method, shape, n, q, (trial+first)%len(PROFILES), trial%2)
            if method != "scan":
                need(not row["workloads"] or row["workloads"] == workloads, "non-identical queries")
                row["workloads"] = workloads
            v = row["methods"].setdefault(method, {"bytes": memory, "records": records, "trials": []})
            need(v["bytes"] == memory and v["records"] == records, "nondeterministic construction")
            v["trials"].append(setup + [times[p] for p in PROFILES])
            digests = {key: sha(out) for key, out in raw.items()}
            key = "scan_digests" if method == "scan" else "digests"
            need(not row[key] or row[key] == digests, (n, shape, method, "answer digest mismatch"))
            row[key] = digests
            if method == "scan":
                scanned = raw
            elif reference is None:
                reference = raw
            else:
                need(reference == raw, (n, shape, method, "indexed answers differ"))
        need(all(reference[m][:len(out)] == out for m, out in scanned.items()),
             (n, shape, "O(length) scan mismatch"))
    a, b, c = (row["methods"][s]["records"] for s in ("tight", "jk_linear", "jk_sakai"))
    need(a[1:] == b[1:] == c[1:], "the unrestricted catalogs differ")
    return row


def valid_digest(h):
    return len(h) == 64 and len(bytes.fromhex(h)) == 32


def inspect(r):
    need(r["schema"] == 1 and r["sources"] == sources(), "source or schema mismatch")
    need(r["q"] == Q and r["repeats"] == 5 and r["profiles"] == list(PROFILES)
         and r["fields"] == list(FIELDS) and r["flags"] == list(FLAGS), "invalid parameters")
    need([(z["n"], z["shape"]) for z in r["rows"]] == list(CASES), "missing rows")
    prior = old_digests()
    for row in r["rows"]:
        m = row["methods"]
        need(set(m) == set(METHODS), "missing method")
        need((row["N"], row["B"]) == geometry(row["n"]), "layout geometry")
        need(row["digests"]["mixed"] == prior[row["n"], row["shape"]], "prior protocol mismatch")
        for profile in PROFILES:
            lo,hi,total,pos,zero = row["workloads"][profile]
            sz = count(profile,"packed",Q)
            need(0 < lo <= hi <= row["n"] and sz*lo <= total <= sz*hi and
                 pos >= 0 and zero >= 0 and pos+zero <= sz, "workload metadata")
        need(row["workloads"]["positive"][3:] == [Q,0], "positive offsets")
        need(row["workloads"]["zero"][3:] == [0,Q], "offset zero")
        for group in ("digests", "scan_digests"):
            need(set(row[group]) == set(PROFILES) and all(map(valid_digest,row[group].values())),
                 "answer digests")
        a, b, c = (m[s]["records"] for s in ("tight","jk_linear","jk_sakai"))
        need(a[0] >= a[1] >= a[2] > 0 and a[1:] == b[1:] == c[1:], "catalog size records")
        need(len(row["orders"]) == r["repeats"], "missing order")
        need(all({order[i] for order in row["orders"]} == set(METHODS)
                 for i in range(len(METHODS))), "order not balanced")
        for impl in m.values():
            need(len(impl["bytes"]) == 5 and all(type(b) is int and b >= 0 for b in impl["bytes"]),
                 "retained bytes")
            need(len(impl["trials"]) == r["repeats"], "trial count")
            for t in impl["trials"]:
                need(len(t) == len(FIELDS)+len(PROFILES) and all(type(x) is int and x > 0 for x in t)
                     and t[1] <= t[2] and t[3] <= t[2], "invalid RSS or elapsed time")


def per_query(t, profile, method, q=Q):
    return Fraction(t[len(FIELDS)+PROFILES.index(profile)], count(profile, method, q))


def crossing(a, d):
    """Solve a - Q*d <= 0 for real Q>=0. Return a regime and, if finite, Q*."""
    if a <= 0 and d >= 0:
        return "all", None
    if a > 0 and d <= 0:
        return "none", None
    if a > 0:
        return "after", Fraction(a)/d
    return "until", Fraction(a)/d


def comparison(row, baseline, profile, q=Q):
    case = row["methods"]
    a, b = case["packed"]["trials"], case[baseline]["trials"]
    states = []
    for x, y in zip(a,b):
        # The scan owns only the already supplied raw array. An
        # empty timed constructor is overhead noise, not setup work.
        build = x[0]-(0 if baseline == "scan" else y[0])
        delta = per_query(y,profile,baseline,q)-per_query(x,profile,"packed",q)
        states.append(crossing(build,delta))
    modes = {s[0] for s in states}
    if len(modes) != 1:
        return "unstable"
    state = next(iter(modes))
    if state in ("all", "none"):
        return state
    limits = sorted(float(s[1]) for s in states)
    return f"{state} {statistics.median(limits):.0f} [{limits[0]:.0f},{limits[-1]:.0f}]"


def median(row, method, profile, q):
    z = row["methods"][method]
    ts = z["trials"]
    return (statistics.median(t[0] for t in ts)/1e6,
            statistics.median(per_query(t,profile,method,q) for t in ts)/1000,
            sum(z["bytes"])/2**20, max(t[2] for t in ts)/1024)


def summarize(row,q=Q,profile="mixed"):
    labels = " ".join(
        f"{method}={b:.1f}ms/{t:.3f}us/{m:.2f}MiB/{p:.1f}MiB"
        for method in METHODS for b,t,m,p in [median(row,method,profile,q)])
    print(f"{row['n']} {row['shape']} {profile} {labels}",flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--check", action="store_true", help="validate archived raw trials and hashes")
    action.add_argument("--replay", action="store_true", help="reproduce all archived answers, not timing")
    action.add_argument("--record", type=Path, help="write the five-trial run to a new file")
    action.add_argument("--report", choices=PROFILES, help="show summaries and paired crossover intervals")
    parser.add_argument("--case", nargs=2, metavar=("N","SHAPE"), help="one case for replay or smoke")
    parser.add_argument("--cpu", type=int, help="pin all programs to one logical CPU")
    args = parser.parse_args()
    saved = None
    if args.check or args.replay or args.report:
        saved = json.loads(ARCHIVE.read_text())
        inspect(saved)
        if args.check:
            print(f"PASS: {len(saved['rows'])} cases, eight profiles, five paired trials, legacy answer hashes")
            return
        if args.report:
            for row in saved["rows"]:
                summarize(row,profile=args.report)
                print("   packed vs:", *(s+" "+comparison(row,s,args.report) for s in METHODS[1:]))
            return
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    if args.record and (args.record.exists() or args.case or len(os.sched_getaffinity(0)) != 1):
        parser.error("--record needs a fresh output, all cases and single-CPU affinity")
    cxx = os.environ.get("CXX","g++")
    need(sys.byteorder == "little" and platform.system() == "Linux", "requires little-endian Linux")
    exe = ROOT / "build/range-crossover"
    exe.parent.mkdir(exist_ok=True)
    subprocess.run([cxx,*FLAGS,"bench/crossover.cpp","-o",exe],cwd=ROOT,check=True)
    if args.case:
        cases = ((int(args.case[0]),args.case[1]),)
    else:
        cases = CASES if args.record or args.replay else ((1025,"notched"),(1025,"random"))
    q, repeats = (Q if args.record or args.replay else 64), (5 if args.record else 1)
    if args.replay:
        old = {(z["n"],z["shape"]): z for z in saved["rows"]}
        need(all(c in old for c in cases), "unknown replay case")
    rows = []
    for n, shape in cases:
        row = paired(exe,shape,n,q,repeats)
        if args.replay:
            want = old[n,shape]
            need(row["digests"] == want["digests"] and row["scan_digests"] == want["scan_digests"],
                 "archived answers changed")
        summarize(row,q)
        rows.append(row)
    if args.record:
        cpu = next(l.split(":",1)[1].strip() for l in Path("/proc/cpuinfo").read_text().splitlines()
                   if l.startswith("model name"))
        log = {
            "schema": 1, "q": Q, "repeats": repeats, "profiles": list(PROFILES), "fields": list(FIELDS),
            "compiler": subprocess.check_output([cxx,"--version"],text=True).splitlines()[0],
            "flags": list(FLAGS), "sources": sources(), "cpu": cpu,
            "affinity": sorted(os.sched_getaffinity(0)), "system": [platform.system(), platform.machine()],
            "rows": rows,
        }
        inspect(log)
        with args.record.open("x",encoding="utf-8") as out:
            json.dump(log,out,separators=(",",":"))
            out.write("\n")
    print(f"PASS: {len(rows)} cases × {len(PROFILES)} profiles × {repeats} paired trials.")


if __name__ == "__main__":
    main()
