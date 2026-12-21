#!/usr/bin/env python3
"""Independent exact checks for the packed cascade. No third-party packages."""
import argparse
from bisect import bisect_left
from fractions import Fraction
import itertools
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "range"))
from compact import Bits, Layout, RangeIndex, Ragged  # noqa: E402


def bit_tests(rng):
    # Exercise short and long groups, exact boundaries and unaligned fields.
    vectors = 0
    for b in (2, 4, 7, 12):
        layout = Layout(1 << 14, block=b)
        for size in (0, 1, b-1, b, b+1, 200, 4097):
            for rate in (0, 0.002, 0.1, 0.5, 0.9, 1):
                a = [rng.random() < rate for _ in range(size)]
                bits = Bits(layout, a)
                ones = [i for i, x in enumerate(a) if x]
                for i in range(size+1):
                    assert bits.rank(i) == bisect_left(ones, i)
                assert [bits.select(i) for i in range(len(ones))] == ones
                vectors += 1
        fields = []
        for width in range(4*layout.word):
            fields.append((rng.getrandbits(width), width))
        rng.shuffle(fields)
        packed = Ragged(layout, fields)
        assert [packed.get(i) for i in range(len(fields))] == fields
    return vectors


def lines(a, l, r):
    # Literal interval scores, independent of prefix sums and catalogs.
    rows = []
    for i in range(l, r):
        raw = 0
        for j in range(i+1, r+1):
            raw += a[j-1]
            rows.append((raw, j-i, i))
    return rows


def critical(rows):
    # Include every pairwise intersection, every intervening open cell,
    # and prices outside both ends, even for globally dominated lines.
    xs = {Fraction(0)}
    for i, (y, k, _) in enumerate(rows):
        for z, h, _ in rows[:i]:
            if k != h:
                xs.add(Fraction(y-z, k-h))
    order = sorted(xs)
    yield order[0]-1
    for i, x in enumerate(order):
        if i:
            yield (order[i-1]+x)/2
        yield x
    yield order[-1]+1


def direct(rows, x):
    u, v = x.numerator, x.denominator
    score, neg_len, neg_i = max((y*v-u*k, -k, -i) for y, k, i in rows)
    return Fraction(score, v), -neg_i, -neg_i-neg_len


def scan(a, l, r, x):
    # Independent linear recurrence. A zero prefix is discarded on a tie.
    best = None
    acc = 0
    start = l
    for i in range(l, r):
        if acc <= 0:
            acc, start = 0, i
        acc += a[i] - x
        z = (acc, start-i-1, -start)
        if best is None or z > best:
            best = z
    y, nk, ni = best
    return y, -ni, -ni-nk


def worked_example():
    # Keep the manuscript's slot example realizable under the precise tie order.
    x = RangeIndex([1, 2, 3, 4])
    root = x.nodes[1]
    assert root.size == 18
    slots = [(p, root.owner(p)[1]) for p in range(root.size) if root.owner(p)[0] == 2]
    assert slots == [(3, 0), (4, 2), (9, 5), (10, 6)]
    assert ["".join(str(t.bit(i)) for i in range(t.raw.end))
            for t in root.directory[2]] == ["101010011", "1010101"]
    # Reusing the whole-array path for a range would fail on this example.
    x = RangeIndex([-3, 1, 2, -1, 5])
    assert x.query(0, 4, 0) == (3, 1, 3)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--depth", type=int, default=4)
    parser.add_argument("--max-power", type=int, default=7)
    parser.add_argument("--sampled", type=int, default=30)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("checks require Python assertions")
    rng = random.Random(20261215)
    worked_example()
    vectors = bit_tests(rng)
    arrays = ranges = prices = 0
    metrics = {}
    for n in range(1, args.depth+1):
        for a in itertools.product((-1, 0, 1), repeat=n):
            index = RangeIndex(a, audit=metrics)
            arrays += 1
            for l in range(n):
                for r in range(l+1, n+1):
                    ranges += 1
                    rows = lines(a, l, r)
                    for x in critical(rows):
                        ref = direct(rows, x)
                        ans = index.query(l, r, x)
                        assert ans == ref, (a, l, r, x, ref, ans)
                        prices += 1
    for e in range(1, args.max_power+1):
        n = 1 << e
        for a in (
            [0]*n, list(range(n)), list(range(n, 0, -1)),
            [(-1)**i * (10**15+i) for i in range(n-1)],
            [rng.choice((-1, 0, 1)) for _ in range(n+1)],
            [Fraction(rng.randrange(-99, 100), rng.randrange(1, 40)) for _ in range(n)],
            [Fraction(2**64+1, 2**64) + Fraction(i, 2**100) for i in range(n)],
        ):
            index = RangeIndex(a, audit=metrics)
            arrays += 1
            for _ in range(args.sampled):
                l = rng.randrange(len(a))
                r = rng.randrange(l+1, len(a)+1)
                x = rng.choice((Fraction(0), Fraction(rng.randrange(-n, n), 3),
                                Fraction(a[l]), Fraction(sum(a[l:r]), r-l)))
                ans = index.query(l, r, x)
                ref = scan(a, l, r, x)
                assert ans == ref, (len(a), l, r, x, ref, ans)
                ranges += 1
                prices += 1
    print(f"PASS: {vectors} bitvectors, {arrays} indexes, {ranges} ranges, {prices} queries")
    print("Validated at construction:", dict(sorted(metrics.items())))


if __name__ == "__main__":
    main()
