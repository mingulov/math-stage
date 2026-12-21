#!/usr/bin/env python3
"""Deterministic legal KOI inputs; no dependence on any judge's tests."""
import argparse
import random
import sys

LIMIT = 1_000_000_000
SEED = 260718739
CASES = ("uniform", "increasing", "decreasing", "alternating", "plateau", "positive", "pyramid", "near_ties")


def values(kind, n):
    m = LIMIT
    rng = random.Random(SEED)
    for i in range(n):
        if kind == "uniform":
            yield rng.randint(-m, m)
        elif kind == "increasing":
            yield 1999*i - m
        elif kind == "decreasing":
            yield m - 1999*i
        elif kind == "alternating":
            yield m if i & 1 else -m
        elif kind == "plateau":
            yield -m
        elif kind == "positive":
            yield m
        elif kind == "pyramid":
            # Every length is active; successively extend on alternating sides.
            yield 999 * (n - 2*abs(i-n//2) - (i > n//2))
        elif kind == "near_ties":
            # Almost equal slopes; long positive runs exercise wide products.
            yield m - 1 + (i % 131071 == 0) - (i % 131069 == 0)
        else:
            raise ValueError(kind)


def queries(kind, q):
    m = LIMIT
    rng = random.Random(SEED+1)
    forced = (-m, m, 0, -m+1, 1, -1, m-1, -m+2)
    for i in range(q):
        if i < len(forced):
            yield forced[i]
        elif kind == "near_ties" and i % 2:
            yield -m + rng.randrange(3)
        else:
            yield rng.randint(-m, m)


def line(items):
    chunk = []
    out = sys.stdout.write
    for v in items:
        chunk.append(str(v))
        if len(chunk) == 8192:
            out(" ".join(chunk) + " ")
            chunk.clear()
    out(" ".join(chunk) + "\n")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("case", choices=CASES)
    parser.add_argument("--n", type=int, default=10**6)
    parser.add_argument("--q", type=int, default=10**6)
    args = parser.parse_args()
    if not (1 <= args.n <= 10**6 and 1 <= args.q <= 10**6):
        parser.error("n and q must be in [1,1000000]")
    print(args.n, args.q)
    line(values(args.case, args.n))
    line(queries(args.case, args.q))


if __name__ == "__main__":
    main()
