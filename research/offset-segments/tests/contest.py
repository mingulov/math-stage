#!/usr/bin/env python3
"""Differential checks of the actual stdin/stdout programs. Standard library only."""
import argparse
import itertools
from pathlib import Path
import random
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
M = 10**9


def exact(a, x):
    # Enumerate literal nonempty sums. No envelopes or shared geometric code.
    return max(sum(v + x for v in a[i:j])
               for i in range(len(a)) for j in range(i + 1, len(a) + 1))


def kadane(a, x):
    end = best = a[0] + x
    for v in a[1:]:
        end = max(0, end) + v + x
        best = max(best, end)
    return best


def cases(depth, random_count):
    # Same numeric input/output examples as the official KOI statement.
    for a, out in (
        ([6, -7, 3, -1, 5, 2], [-1, 0, 1, 2, 3, 4, 5, 9, 14, 20, 26, 32, 38, 44, 50]),
        ([-2, 6, 3, -8, 1, 2, 0, -3, 9, 6],
         [2, 3, 5, 7, 9, 11, 13, 16, 25, 34, 44, 54, 64, 74, 84]),
    ):
        yield a, list(range(-7, 8)), out
    for n in range(1, depth + 1):
        for a in itertools.product((-1, 0, 1), repeat=n):
            yield a, [-M, -3, -2, -1, 0, 1, 2, 3, M, 0], None
    tricky = [
        [0], [M], [-M], [4, -3, 1], [1, -2, 1], [1, 1, -1, 0],
        [M, -M, M-1, -M+1, 3], [0, -1, 0, -1, 0],
        [M] * 101, [-M] * 101, [0] * 103,
        [M, -M] * 101, [M-1, -M, 1] * 61, [-1, -2, 9, -5] * 51,
        list(range(-97, 128)), list(range(97, -128, -1)),
        [M - i for i in range(123)], [-M + i for i in range(123)],
        [-M] * 180 + [M] * 181 + [-M] * 180,
        [M-1] * 181 + [M] + [M-1] * 180 + [M] + [M-1] * 179,
        [3] * 183 + [-7] + [3] * 181 + [-7] + [3] * 179,
    ]
    xs = [-M, -M+1, -M+2, *range(-12, 13), M-2, M-1, M, -M, M]
    for a in tricky:
        yield a, xs, None
        yield a[::-1], xs[::-1], None
    rng = random.Random(20261214)
    for it in range(random_count):
        n = rng.randrange(1, 201)
        kind = it % 7
        if kind == 0:
            a = [rng.randint(-M, M) for _ in range(n)]
        elif kind == 1:
            a = [rng.choice((-M, -M+1, -1, 0, 1, M-1, M)) for _ in range(n)]
        elif kind == 2:
            a = [rng.randrange(-5, 6) for _ in range(n)]
        elif kind == 3:
            a = sorted(rng.randint(-M, M) for _ in range(n))
        elif kind == 4:
            a = [rng.choice((-1, 1)) * (M - rng.randrange(4)) for _ in range(n)]
        elif kind == 5:
            pivot = rng.randrange(-M+2, M-1)
            a = [pivot + rng.randrange(-2, 3) for _ in range(n)]
        else:
            a = [(-1)**i * (n-i) for i in range(n)]
        q = [-M, -M+1, -1, 0, 1, M-1, M]
        q += [rng.randint(-M, M) for _ in range(12)]
        # Probe integer neighbours of data values and nonintegral means.
        for _ in range(7):
            l = rng.randrange(n)
            r = rng.randrange(l+1, n+1)
            t = -sum(a[l:r]) // (r-l)
            q.extend(v for v in (t-1,t,t+1,-a[l]) if -M <= v <= M)
        rng.shuffle(q)
        yield a, q, None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--depth", type=int, default=4)
    parser.add_argument("--random", type=int, default=40)
    parser.add_argument("--cpp", type=Path, default=ROOT / "build" / "solve")
    parser.add_argument("--baseline", type=Path, default=ROOT / "build" / "editorial")
    parser.add_argument("--no-python", action="store_true")
    args = parser.parse_args()
    progs = [[str(args.cpp.resolve())], [str(args.baseline.resolve())]]
    if not args.no_python:
        progs.append([sys.executable, str(ROOT / "contest" / "solve.py")])
    count = queries = 0
    for a, xs, sample in cases(args.depth, args.random):
        oracle = exact if len(a) <= 11 else kadane
        expected = [oracle(a, x) for x in xs]
        if sample is not None and expected != sample:
            raise AssertionError("official example disagrees with literal enumeration")
        data = (f"{len(a)} {len(xs)}\n" + " ".join(map(str, a)) + "\n"
                + " ".join(map(str, xs)) + "\n").encode()
        target = "".join(f"{z}\n" for z in expected).encode()
        for cmd in progs:
            got = subprocess.run(cmd, input=data, capture_output=True, timeout=30)
            if got.returncode or got.stdout != target or got.stderr:
                raise AssertionError((cmd, data[:2600], target[:2600], got.stdout[:2600],
                                      got.stderr[:3000], got.returncode))
        count += 1
        queries += len(xs)
    print(f"PASS: {len(progs)} programs, {count} arrays, {queries} queries per program")


if __name__ == "__main__":
    main()
