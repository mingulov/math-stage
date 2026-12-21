"""Exact independent all-interval checks of the cut certificate. Python 3.10+."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from omss import catalog, cuts, nodes, query


def oracle(values, *, family="U", offset=0):
    """No stack/hull: enumerate all intervals; solve every line's inequalities."""
    n = len(values)
    lines = {}
    for i in range(n):
        score = 0
        for j in range(i + 1, n + 1):
            score += values[j-1]
            if (family == "P" and i) or (family == "S" and j != n):
                continue
            d = j - i
            if d not in lines or lines[d][0] < score:
                lines[d] = score, []
            if lines[d][0] == score:
                lines[d][1].append((i+offset, j+offset))
    for d in reversed(range(1, n + 1)):
        b, ranges = lines[d]
        lo = max((F(r-b, k-d) for k,(r,_) in lines.items() if k>d), default=None)
        hi = min((F(b-r, d-k) for k,(r,_) in lines.items() if k<d), default=None)
        if lo is None or hi is None or lo < hi:
            yield lo, hi, ranges


def direct(values, *, family="U", offset=0):
    for lo, hi, ranges in oracle(values, family=family, offset=offset):
        if hi is None or hi > 0:
            yield max(0, lo or 0), *ranges[0]


def check(values, counts):
    n = len(values)
    d = cuts(values)
    assert len(d) == n-1
    for j in range(1, n):
        left = max(F(sum(values[i:j]), j-i) for i in range(j))
        right = max(F(sum(values[j:k]), k-j) for k in range(j+1, n+1))
        assert d[j-1] == min(left, right)
    tree = list(nodes(d))
    candidates = set(tree)
    assert len(candidates) == len(tree) == 2*n-1
    rows = list(oracle(values))
    all_prices = catalog(values, nonnegative=False)
    assert all_prices == [(lo, *ii[0]) for lo, _, ii in rows], values
    pos = [(max(0, lo or 0), *ii[0]) for lo, hi, ii in rows if hi is None or hi>0]
    assert catalog(values) == pos
    for price, left, right in pos:
        assert query(pos, price) == (left, right)
    for lo, hi, ii in rows:
        price = lo if lo is not None else (hi or 0) - 1
        assert query(all_prices, price) == ii[0]
        if hi is not None:
            assert query(all_prices, (price + hi)/2) == ii[0]
        for i,j in ii:
            assert (i,j) in candidates
            # Every occurrence, throughout [lo,hi): boundaries blocked from
            # lo onwards, internal cuts strictly above every price below hi.
            if i:
                assert lo is not None and d[i-1] <= lo
            if j<n:
                assert lo is not None and d[j-1] <= lo
            if j>i+1:
                assert hi is not None and min(d[i:j-1]) >= hi
        counts["tied_occurrences"] += len(ii)-1
        counts["pieces"] += 1
    counts["arrays"] += 1


def main():
    counts = Counter()
    for n in range(1, 11):
        for v in product((-1, 0, 2), repeat=n):
            check(v, counts)
    print("ternary 1..10:", dict(counts))
    counts = Counter()
    rng = Random(260718739)
    for _ in range(160):
        n = rng.randrange(1, 46)
        v = tuple(F(rng.randrange(-10**30, 10**30), rng.randrange(1, 17)) for _ in range(n))
        check(v, counts)
    for sign in (-1, 1):
        for n in (3, 10, 23, 45):
            # Integer and tiny rational perturbations too small for binary64.
            check(tuple(10**20+sign*F(i*i, 10**40) for i in range(n)), counts)
    print("rational + near-collinear:", dict(counts))
    n = 1 << 16
    for v in [range(1,n+1), range(n,0,-1), [1]*n, [0]*n, [-5]*n]:
        c = catalog(v)
        if v[0] == v[-1]:
            assert c == ([(0, 0, n), (1, 0, 1)] if v[0]>0 else [(0, 0, 1)])
        else:
            assert len(c) == n
            for k, (a, i, j) in enumerate(c):
                assert a == k
                assert (i,j) == ((k,n) if v[0]==1 else (0,n-k))
    print("long controls: 5 arrays of length", n)


if __name__ == "__main__":
    main()
