#!/usr/bin/env python3
"""Paired benchmark of the proof-guarded explicit alternative and two packed optimizations."""
# SPDX-License-Identifier: Apache-2.0
import argparse
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys

from crossover import (ARCHIVE as PRIOR, CASES as PUBLISHED, FLAGS, PROFILES, Q, ROOT, geometry,
                       inspect as check_prior, need, sha)

ARCHIVE = ROOT / "bench/hybrid.json"
METHODS = ("packed","tight","fast","sampled","hybrid")
CASES = PUBLISHED + ((131072,"island"), (131072,"shifted"))
SOURCES = ("range/index.hpp", "range/packed_bits.hpp", "range/hybrid.hpp",
           "bench/range_baselines.hpp", "bench/hybrid.cpp", "bench/hybrid.py", "tests/hybrid.cpp")
PHASES = ("build_ns", "before_HWM_KiB", "build_HWM_KiB", "after_build_RSS_KiB")
METADATA = ("explicit", "refusal", "written_words", "probe_bound", "block_item_visits", "pilot_items", "root_samples")
REPEATS = 5


def sources():
    return {f: sha((ROOT / f).read_bytes()) for f in SOURCES}


def read_prior():
    log = json.loads(PRIOR.read_text())
    check_prior(log)
    return {(r["n"],r["shape"]):r["digests"] for r in log["rows"]}


def count(p,q):
    return min(q,1024) if p=="small" else q


def trial(exe, method, shape, n, q, rotate, reverse):
    p = subprocess.run([exe,method,shape,str(n),str(q),str(rotate),str(reverse)],
                       capture_output=True,timeout=600,check=False)
    lines = p.stderr.decode(errors="replace").splitlines()
    need(p.returncode == 0 and len(lines) == 1+len(PROFILES),(n,shape,method,lines))
    header = lines[0].split()
    need(header[0]=="build" and len(header)==1+len(PHASES)+5+len(METADATA),header)
    setup = list(map(int,header[1:]))
    raw,times,pos = {},{},0
    for line in lines[1:]:
        kind,k,elapsed = line.split()
        k,elapsed = int(k),int(elapsed)
        need(kind in PROFILES and kind not in raw and k==count(kind,q) and elapsed>0,line)
        raw[kind] = p.stdout[pos:pos+k*24]
        times[kind] = elapsed
        pos += k*24
    need(pos==len(p.stdout),"truncated answer records")
    return setup[:4],setup[4:9],setup[9:],times,raw


def paired(exe,n,shape,q,repeats):
    cap,block = geometry(n)
    row = {"n":n,"shape":shape,"N":cap,"B":block,"methods":{},"orders":[],"digests":{}}
    shift = CASES.index((n,shape)) if (n,shape) in CASES else 0
    for t in range(repeats):
        order = (shift+t)%len(METHODS)
        methods = list(METHODS[order:]+METHODS[:order])
        row["orders"].append(methods)
        first = None
        for method in methods:
            setup,capacity,metadata,times,raw = trial(exe,method,shape,n,q,(t+shift)%len(PROFILES),t%2)
            v = row["methods"].setdefault(method,{"bytes":capacity,"policy":metadata,"trials":[]})
            need(v["bytes"]==capacity and v["policy"]==metadata,"nondeterministic construction")
            v["trials"].append(setup+[times[p] for p in PROFILES])
            digests = {key:sha(out) for key,out in raw.items()}
            need(not row["digests"] or row["digests"]==digests,(n,shape,method,"digest mismatch"))
            row["digests"] = digests
            if first is None:
                first = raw
            else:
                need(first==raw,(n,shape,method,"answer byte mismatch"))
    return row


def inspect(r):
    need(r["schema"]==1 and r["q"]==Q and r["profile_order"]==list(PROFILES) and
         r["fields"]==list(PHASES) and r["policy_fields"]==list(METADATA) and
         r["repeats"]==REPEATS and r["sources"]==sources() and r["flags"]==list(FLAGS),"log schema")
    need([(z["n"],z["shape"]) for z in r["rows"]]==list(CASES),"missing cases")
    prev = read_prior()
    admitted = set()
    for row in r["rows"]:
        n,shape,cap,b = row["n"],row["shape"],row["N"],row["B"]
        need((cap,b)==geometry(n),"layout geometry")
        if (n,shape) in prev:
            need(row["digests"]==prev[n,shape],"prior workload mismatch")
        else:
            need(set(row["digests"])==set(PROFILES) and
                 all(len(bytes.fromhex(d))==32 for d in row["digests"].values()),"holdout digests")
        need(set(row["methods"])==set(METHODS) and len(row["orders"])==r["repeats"],
             "missing methods or repeats")
        need(all({order[j] for order in row["orders"]}==set(METHODS) for j in range(len(METHODS))),
             "order not balanced")
        for method,x in row["methods"].items():
            need(len(x["bytes"])==5 and all(type(b) is int and b>=0 for b in x["bytes"]),
                 "retained capacity")
            e,refusal,words,probes,total,pilot,samples = x["policy"]
            if method == "hybrid":
                need(e in (0,1) and e==(refusal==0) and words<=4*n and total>=0 and 0<=pilot<=cap//32,
                     "wrong gate")
                if e:
                    need(probes<=24*cap.bit_length(),"excess probes")
                    admitted.add(shape)
                if refusal==4:
                    need(not words and not total and not probes and pilot>0,"pilot must stop before attempt")
            need(0<=samples<=6*cap//64,"sample size")
            need(len(x["trials"])==r["repeats"],"missing trial")
            for t in x["trials"]:
                need(len(t)==len(PHASES)+len(PROFILES) and all(type(k) is int and k>0 for k in t)
                     and t[1]<=t[2] and t[3]<=t[2],"malformed timing or RSS")
    need(admitted and len(admitted)<len({z["shape"] for z in r["rows"]}),"no meaningful mode exercise")


def elapsed(t,profile,q):
    return t[len(PHASES)+PROFILES.index(profile)]/count(profile,q)


def display(row,q=Q,profile="mixed"):
    labels = []
    for method in METHODS:
        z = row["methods"][method]
        ts = z["trials"]
        build = statistics.median(t[0] for t in ts)/1e6
        query = statistics.median(elapsed(t,profile,q) for t in ts)/1000
        both = statistics.median(t[0]+t[len(PHASES)+PROFILES.index(profile)] for t in ts)/1e6
        label = ("exp" if z["policy"][0] else "fallback") if method=="hybrid" else method
        labels.append(f"{label}={build:.2f}ms/{query:.3f}us/{both:.2f}ms/"
                      f"{sum(z['bytes'])/2**20:.2f}MiB/{max(t[2] for t in ts)/1024:.1f}MiB")
    print(row["n"],row["shape"],profile,*labels,flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--check", action="store_true", help="validate all archived cases and source hashes")
    action.add_argument("--replay", action="store_true", help="reproduce answers, not historical timings")
    action.add_argument("--record", type=Path, help="write all paired measurements to a fresh file")
    action.add_argument("--report", choices=PROFILES, help="report medians in an archived query profile")
    parser.add_argument("--case",nargs=2,metavar=("N","SHAPE"),help="one case for replay or smoke")
    parser.add_argument("--cpu",type=int)
    args = parser.parse_args()
    saved = None
    if args.check or args.replay or args.report:
        saved = json.loads(ARCHIVE.read_text())
        inspect(saved)
        if args.check:
            print(f"PASS {len(CASES)} workloads and all stored answer/source hashes")
            return
        if args.report:
            for z in saved["rows"]:
                display(z,profile=args.report)
            return
    if args.cpu is not None:
        os.sched_setaffinity(0,{args.cpu})
    if args.record and (args.record.exists() or args.case or len(os.sched_getaffinity(0))!=1):
        parser.error("--record requires a fresh output, all cases and single-CPU affinity")
    need(platform.system()=="Linux" and sys.byteorder=="little","requires little-endian Linux")
    cxx = os.environ.get("CXX","g++")
    exe = ROOT / "build/range-hybrid"
    exe.parent.mkdir(exist_ok=True)
    subprocess.run([cxx,*FLAGS,"bench/hybrid.cpp","-o",exe],cwd=ROOT,check=True)
    cases = ((int(args.case[0]),args.case[1]),) if args.case else (
        CASES if args.record or args.replay else ((1025,"notched"),(1025,"flat"),(1025,"random")))
    q,repeats = (Q if args.record or args.replay else 64),(REPEATS if args.record else 1)
    if args.replay:
        old = {(z["n"],z["shape"]):z["digests"] for z in saved["rows"]}
        need(all(c in old for c in cases),"unknown replay case")
    rows = []
    for n,shape in cases:
        row = paired(exe,n,shape,q,repeats)
        if args.replay:
            need(row["digests"]==old[n,shape],"archived answers changed")
        display(row,q)
        rows.append(row)
    if args.record:
        cpu = next(l.split(":",1)[1].strip() for l in Path("/proc/cpuinfo").read_text().splitlines()
                   if l.startswith("model name"))
        log = {"schema":1,"q":Q,"repeats":repeats,"profile_order":list(PROFILES),
               "fields":list(PHASES),"policy_fields":list(METADATA),"sources":sources(),
               "flags":list(FLAGS),"compiler":subprocess.check_output([cxx,"--version"],text=True).splitlines()[0],
               "cpu":cpu,"affinity":sorted(os.sched_getaffinity(0)),"rows":rows}
        inspect(log)
        with args.record.open("x",encoding="utf-8") as out:
            json.dump(log,out,separators=(",",":"))
            out.write("\n")
    print(f"PASS: {len(rows)} cases × {len(PROFILES)} profiles × {repeats} paired trials.")


if __name__=="__main__":
    main()
