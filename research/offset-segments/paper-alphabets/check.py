#!/usr/bin/env python3
"""Independent finite checks; no external packages, numerical tolerances or random inputs."""
# SPDX-License-Identifier: Apache-2.0
from bisect import bisect_right
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from functools import total_ordering
from itertools import combinations, product
from math import gcd


@total_ordering
@dataclass(frozen=True)
class Q2:
    """a+b sqrt(2), ordered by an exact comparison of squares."""
    a: F = F(0)
    b: F = F(0)

    def __add__(self, v):
        v = q2(v)
        return Q2(self.a + v.a, self.b + v.b)

    __radd__ = __add__

    def __sub__(self, v):
        return self + (-q2(v))

    def __neg__(self):
        return Q2(-self.a, -self.b)

    def __mul__(self, k):
        return Q2(self.a*k, self.b*k)

    __rmul__ = __mul__

    def __truediv__(self, k):
        return self * F(1, k)

    def __lt__(self, v):
        t = self - v
        a, b = t.a, t.b
        if b == 0:
            return a < 0
        if a == 0:
            return b < 0
        if (a < 0) == (b < 0):
            return a < 0
        return (a*a > 2*b*b) if a < 0 else (a*a < 2*b*b)


def q2(v):
    return v if isinstance(v, Q2) else Q2(F(v))


def need(ok):
    if not ok:
        raise AssertionError("certificate mismatch")


# A line stores global half-open endpoints and the unadjusted sum.
def width(line):
    return line[1]-line[0]


def meet(x, y):
    return (x[2]-y[2]) / (width(x)-width(y))


def key(x, price):
    return x[2] - price*width(x), -width(x), -x[0]


def pieces(lines):
    """Build the canonical upper envelope from a supplied candidate set.
    The sort here is for clarity, not the linear merge charged in the proof."""
    bywidth = {}
    for z in lines:
        w = width(z)
        if w not in bywidth or (z[2], -z[0]) > (bywidth[w][2], -bywidth[w][0]):
            bywidth[w] = z
    hull, keys = [], []
    for w in sorted(bywidth, reverse=True):
        z = bywidth[w]
        while keys and meet(hull[-1], z) <= keys[-1]:
            hull.pop()
            keys.pop()
        if hull:
            keys.append(meet(hull[-1], z))
        hull.append(z)
    return hull, keys


def pick(cat, t):
    return cat[0][bisect_right(cat[1], t)]


def plus(x, y):
    need(x[1] == y[0])
    return x[0], y[1], x[2]+y[2]


def overlay(x, y):
    """Canonical suffix+prefix at every price, including simultaneous events."""
    a, ak = x
    b, bk = y
    i = j = 0
    yield plus(a[i], b[j])
    for t in sorted(set(ak+bk)):
        i += i < len(ak) and ak[i] == t
        j += j < len(bk) and bk[j] == t
        yield plus(a[i], b[j])


def assemble(left, right, price):
    a, p, s, w = left
    b, q, t, u = right
    choose = lambda *zs: max(zs, key=lambda x: key(x, price))
    return (plus(a, b), choose(p, plus(a, q)), choose(t, plus(s, b)),
            choose(w, u, plus(s, q)))


class Tree:
    """Logical catalogs and fractional-cascade ranks, including duplicate keys."""
    def __init__(self, word, a, b):
        self.a, self.b = a, b
        if b == a+1:
            self.whole = a, b, word[a]
            self.kids = []
            self.cats = [( [self.whole], []) for _ in range(3)]
        else:
            c = (a+b)//2
            l, r = self.kids = [Tree(word, a, c), Tree(word, c, b)]
            self.whole = plus(l.whole, r.whole)
            p, s, w = l.cats
            q, t, u = r.cats
            self.cats = [pieces(p[0] + [plus(l.whole, x) for x in q[0]]),
                         pieces(t[0] + [plus(x, r.whole) for x in s[0]]),
                         pieces(w[0]+u[0]+list(overlay(s, q)))]
        streams = [c[1] for c in self.cats]+[u.aug[1::2] for u in self.kids]
        ordered = sorted((t, i) for i, stream in enumerate(streams) for t in stream)
        self.aug = [t for t, _ in ordered]
        ranks = [0]*len(streams)
        self.ranks = [tuple(ranks)]
        for t, i in ordered:
            ranks[i] += 1
            self.ranks.append(tuple(ranks))

    def search(self, a, b, price, k, counts):
        if b <= self.a or self.b <= a:
            return None
        need(k == bisect_right(self.aug, price))
        ranks = self.ranks[k]
        if a <= self.a and self.b <= b:
            return (self.whole, *(cat[0][j] for cat,j in zip(self.cats, ranks)))
        parts = []
        for u, j in zip(self.kids, ranks[3:]):
            k0 = 2*j
            if k0 < len(u.aug) and u.aug[k0] <= price:
                k0 += 1
                counts['passing-unsampled'] += 1
            s = u.search(a, b, price, k0, counts)
            if s:
                parts.append(s)
        return parts[0] if len(parts) == 1 else assemble(*parts, price)


def enumerate_lines(word, a, b):
    return [(i, j, sum(word[i:j], word[i]*0))
            for i in range(a, b) for j in range(i+1, b+1)]


def all_prices(lines):
    zero = lines[0][2]*0
    cuts = {zero}
    cuts.update(meet(u, v) for u, v in combinations(lines, 2) if width(u) != width(v))
    cuts = sorted(cuts)
    return sorted(set(cuts + [cuts[0]-1, cuts[-1]+1]
                           + [(l+r)/2 for l, r in zip(cuts, cuts[1:])]))


def pack(lines, prices):
    """Exact maximum number of disjoint winner sets along sorted prices.
    A line optimal at two prices is optimal throughout the interval. Thus
    adjacent disjoint sets imply pairwise disjointness for an ordered chain."""
    sets, dp = [], []
    for t in prices:
        best = max(key(z,t)[0] for z in lines)
        win = {(width(z), z[2]) for z in lines if key(z,t)[0] == best}
        if sets and win == sets[-1]:
            continue
        dp.append(1+max((v for group,v in zip(sets,dp) if group.isdisjoint(win)), default=0))
        sets.append(win)
    return max(dp)


def audit_word(word, counts):
    root = Tree(word, 0, len(word))
    for a in range(len(word)):
        for b in range(a+1, len(word)+1):
            lines = enumerate_lines(word, a, b)
            tests = all_prices(lines)
            kinds = [[z for z in lines if z[0] == a], [z for z in lines if z[1] == b], lines]
            for t in tests:
                want = [max(zs, key=lambda z:key(z,t)) for zs in kinds]
                got = root.search(a,b,t,bisect_right(root.aug,t),counts)
                need(list(got[1:]) == want)
                counts['window-prices'] += 1
            if a == 0 and b == len(word):
                for i,zs in enumerate(kinds):
                    h,k = root.cats[i]
                    zero = word[0]*0
                    need(pack(zs, tests) == len(h))
                    need(pack(zs, [t for t in tests if t >= zero]) == len(h)-bisect_right(k,zero))
                    counts['packing-equalities'] += 2
    counts['words'] += 1


def streaming_winner(word, t):
    # All best endpoints: track optimum multiplicities, not canonical winners only.
    end = best = None
    localn = total = 0
    for j,y in enumerate(word, 1):
        gain = y-t
        if end is None or end < gain*0:
            start, end, localn = j-1, gain, 1
        else:
            if end == gain*0:
                localn += 1
            end = end + gain
        if best is None or end > best:
            best, pair, total = end,(start,j),localn
        elif end == best:
            total += localn
    return pair,total


def construction(values, L, C, counts):
    vectors = []
    for a,b in product(range(1,L+1),repeat=2):
        if gcd(a,b) != 1:
            continue
        if len(values) == 2:
            vectors.append((b,a+C*b))
        else:
            for mids in product(range(1,L+1),repeat=len(values)-3):
                for big in range(C*L+1,(C+1)*L+1):
                    vectors.append((a,b,*mids,big))
    blocks = [[x for x,c in zip(values,v) for _ in range(c)] for v in vectors]
    means = [sum(w,w[0]*0)/len(w) for w in blocks]
    need(len(means) == len(set(means)) and min(means) > values[0]*0)
    blocks = [blocks[i] for i in sorted(range(len(blocks)),key=means.__getitem__, reverse=True)]
    means.sort(reverse=True)
    tail = [x for w in blocks for x in w]
    lead = len(tail)+1
    word = [max(values)]*lead+tail
    target = lead
    for before, after, block in zip(means, means[1:], blocks):
        target += len(block)
        need(streaming_winner(word,(before+after)/2) == ((0,target),1))
        counts['forced-unique-offsets'] += 1


def main():
    c = Counter()
    for vals, sizes in [((F(-2),F(0),F(3)),range(1,5)), ((F(0),F(1),F(2)),range(1,5)),
                        ((q2(0),q2(1),Q2(F(0),F(1))),range(1,4)), ((F(-2),F(-1)),(4,)),
                        ((F(1),),(1,5)), ((F(0),),(4,))]:
        for n in sizes:
            for w in product(vals, repeat=n):
                audit_word(w,c)
    construction((F(-3),F(1)),5,4,c)
    construction((q2(-2),q2(0),Q2(F(0),F(1))),3,3,c)
    need(c['passing-unsampled'] > 0)
    for k in sorted(c):
        print(f'{k}: {c[k]}')


if __name__ == '__main__':
    main()
