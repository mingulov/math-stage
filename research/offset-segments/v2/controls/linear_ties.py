"""Exact equality-aware control for LINEAR-TIES.

Run python3 -B controls/linear_ties.py. Uses range_hulls, tie_payload,
linear_range, linear_peel. No downloaded data. Literal scans are checks.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random

from linear_peel import Peel, select
from linear_range import chronology
from tie_payload import C, Tagged, cross_lists, labels, prefix_tree

rng = Random(301715)


def height(Y, i, h):
    p, q = h.as_integer_ratio()
    return Y[i]*q-p*i


def candidate(Y, a, b, h):
    return height(Y, b, h)-height(Y, a, h)


def ext(I, D, v, h, low):
    """Extreme positions via persistent dyadic hull; count from split contacts."""
    p, q = h.as_integer_ratio()
    H = I.Y if low else I.minus
    k = p if low else -p
    X = I.X
    best = None
    for T in I.blocks([(v.a, v.b-1)], int(not low)):
        u = I.support(T, H, k, q)
        a, b = 0, T[0]-1
        while a < b:
            m = (a+b)//2
            i, j = select(T, m), select(T, m+1)
            if q*(H[j]-H[i]) <= k*(X[j]-X[i]):
                a = m+1
            else:
                b = m
        w = select(T, a)
        y = q*H[u]-k*X[u]
        assert u <= w and y == q*H[w]-k*X[w]
        if best is None or y < best:
            best, f, t = y, u, w
        elif y == best:
            f, t = min(f, u), max(t, w)
    count = 1
    if f != t:
        while True:
            l, r = v.children
            if f < l.b <= t:
                break
            v = l if t < l.b else r
        price, P = D.bridge[v]
        assert price == h
        count = P.size
    return best if low else -best, f, t, count


def overlap(u, v):
    return max(u[1], v[1]) <= min(u[2], v[2])


class Wings:
    def __init__(self, P):
        self.Y, self.I = P.Y, P.idx
        self.lo, self.hi = prefix_tree(P.Y, -1), prefix_tree(P.Y, 1)
        self.special = {}
        self.build(self.lo.root, self.hi.root)

    def contribution(self, u, v, low, high, h, key):
        a = u[3] if u[0] == low else 0
        b = v[3] if v[0] == high else 0
        pairs = 0
        if a and b:
            if u[2] < v[1]:
                pairs = a*b
            elif overlap(u, v) and key in self.special:
                price, pairs = self.special[key]
                assert price == h
                C['width lookups'] += 1
        return a, b, pairs

    def build(self, l, r):
        if not l.children:
            return
        candidates = [self.lo.bridge[l][0], self.hi.bridge[r][0]]
        for x, y in zip(l.children, r.children):
            self.build(x, y)
            if (x.a, x.b) in self.special:
                candidates.append(self.special[x.a, x.b][0])
        good = None
        for h in candidates:
            U = [ext(self.I, self.lo, x, h, True) for x in l.children]
            V = [ext(self.I, self.hi, x, h, False) for x in r.children]
            low, high = min(u[0] for u in U), max(v[0] for v in V)
            lo = (low, min(u[1] for u in U if u[0] == low),
                  max(u[2] for u in U if u[0] == low))
            hi = (high, min(v[1] for v in V if v[0] == high),
                  max(v[2] for v in V if v[0] == high))
            if not overlap(lo, hi):
                continue
            A, B = [self.contribution(u, v, low, high, h, (x.a, x.b))
                    for x, u, v in zip(l.children, U, V)]
            count = A[2]+B[2]+A[0]*B[1]
            assert good is None or good == (h, count)
            good = h, count
        assert good
        self.special[l.a, l.b] = good
        # Independent check on original positions, not on hull edges.
        h, count = good
        F = [height(self.Y, i, h) for i in range(l.a, l.b)]
        lo, hi = min(F), max(F)
        k = pairs = 0
        for y in F:
            if y == hi:
                pairs += k
            k += y == lo
        assert count == pairs
        C['four-price certificates'] += 1

    def pairs(self, a, b, h):
        low, high = height(self.Y, a, h), height(self.Y, b, h)
        U, V = self.lo.cover(a, b+1, h), self.hi.cover(a, b+1, h)
        assert len(U) == len(V)
        count = seen = 0
        lows, highs = [], []
        for (v, x, _, A), (w, y, _, B) in zip(U, V):
            assert (v.a, v.b) == (w.a, w.b)
            u = (height(self.Y, x.a, h), A.lo, A.hi, A.size)
            t = (height(self.Y, y.a, h), B.lo, B.hi, B.size)
            n, m, p = self.contribution(u, t, low, high, h, (v.a, v.b))
            count += p+seen*m
            seen += n
            if n:
                lows.extend(reversed([z.a for z in labels(A.raw)]))
            if m:
                highs.extend(z.a for z in labels(B.raw))
        assert lows == sorted(lows) and highs == sorted(highs)
        pairs = []
        cut = 0
        for i in lows:
            while cut < len(highs) and i >= highs[cut]:
                cut += 1
            pairs.extend((i, j) for j in highs[cut:])
        assert count == len(pairs)
        C['wings'] += 1
        return pairs


class Query:
    def __init__(self, row):
        n = len(row)
        P = Peel([1]*n, row)
        self.Y, self.n = Y, n = P.Y, len(row)
        self.split = S = {(a, b): (t, Q(p, q)) for (a, b), (_, _, p, q, t, kind)
                          in P.run().items()}
        self.cross = cross_lists(Y, S)
        stats = {I: (S[I][1], l.size*r.size-1) for I, (l, r) in self.cross.items()}
        for (a, b), (t, h) in S.items():
            l, r = self.cross[a, b]
            assert {x.a for x in labels(l.raw)} == {
                x for x in range(a, t) if height(Y, x, h) == height(Y, a, h)}
            assert {x.a for x in labels(r.raw)} == {
                x for x in range(t+1, b+1) if height(Y, x, h) == height(Y, b, h)}
            C['split contact lists'] += 2
        tree = chronology(n, {I: S[I][0] for I in S}, lambda a, b: Y[b]-Y[a])
        self.T = Tagged(tree, n, stats)
        self.W = Wings(P)

    def ask(self, a, b, h):
        Y, W = self.Y, self.W
        lo = W.lo.query(a, b+1, h)[2]
        hi = W.hi.query(a, b+1, h)[2]
        z, shortest, allties = self.T.query(a, b, h, True)
        extra = set()
        if hi.lo > a:
            extra.add((W.lo.query(a, hi.lo, h)[2].hi, hi.lo))
        if lo.hi < b:
            extra.add((lo.hi, W.hi.query(lo.hi+1, b+1, h)[2].lo))
        extra = {I for I in extra if I[1] > I[0]+1 and I not in self.split}

        def score(I):
            return candidate(Y, *I, h)

        M, neg_d = max((score(I), I[0]-I[1]) for I in [*extra, (z.a, z.b)])
        irr = [I for I in extra if score(I) == M]
        short = [I for I in irr if I[0]-I[1] == neg_d]
        C['unguarded nonnodes'] += len(irr)
        if score((z.a, z.b)) == M:
            raw, count = allties.above(h)
            part = [(t.a, t.b) for t in labels(raw)]
            assert len(part) == count
            irr.extend(part)
            if z.x == -neg_d:
                short.extend((t.a, t.b) for t in labels(shortest.raw))

        allpairs = []
        e, s = hi.hi, lo.lo

        def wing(i, j):
            if score((i, j)) == M:
                allpairs.extend(W.pairs(i, j, h))

        if s < e:
            wing(s, e)
        else:
            assert e < s
            if a < e:
                wing(W.lo.query(a, e, h)[2].lo, e)
            if s < b:
                wing(s, W.hi.query(s+1, b+1, h)[2].hi)
            y, _, A = self.T.query(e, s, h, True)
            if score((y.a, y.b)) == M:
                expected = A.size+(A.extra if h == A.minimum else 0)
                old = len(allpairs)
                for t in labels(A.raw):
                    I = t.a, t.b
                    if I in self.split and self.split[I][1] == h:
                        l, r = self.cross[I]
                        allpairs.extend((x.a, y.a) for x in labels(l.raw)
                                        for y in labels(r.raw))
                        C['threshold owner nodes'] += 1
                        C['threshold pairs'] += l.size*r.size
                    else:
                        allpairs.append(I)
                assert len(allpairs)-old == expected
        return short, irr, allpairs


def check(row, exhaustive=False, forced=()):
    T = Query(row)
    n, Y = len(row), T.Y
    prices = {Q(0), Q(-1, 2), Q(1, 2), *row}
    prices.update(h for _, h in T.split.values())
    if exhaustive:
        controls = [(a, b, h) for a in range(n) for b in range(a+1, n+1) for h in prices]
    else:
        controls = []
        for _ in range(40):
            a, b = sorted(rng.sample(range(n+1), 2))
            controls.append((a, b, rng.choice(list(prices))))
    controls.extend(forced)
    for a, b, h in controls:
        short, irr, allpairs = T.ask(a, b, h)
        F = [height(Y, i, h) for i in range(n+1)]
        score = {(x, y): F[y]-F[x] for x in range(a, b) for y in range(x+1, b+1)}
        M = max(score.values())
        A = {I for I in score if score[I] == M}
        d = min(y-x for x, y in A)
        B = {(x, y) for x, y in A if y-x == d}
        D = {(x, y) for x, y in A if all(F[x] < F[i] < F[y] for i in range(x+1, y))}
        for got, exp in [(short, B), (irr, D), (allpairs, A)]:
            assert len(got) == len(exp) and set(got) == exp, (row, a, b, h, got, exp)
        C['window prices'] += 1
        C['maximizers'] += len(A)
        C['largest all-pair report'] = max(C['largest all-pair report'], len(A))
        C['nonshortest irreducibles'] += len(D-B)
        C['shortest'] += len(B)
        C['irreducibles'] += len(D)
    C['arrays'] += 1


if __name__ == '__main__':
    for n in range(1, 6):
        for row in product((-1, 0, 1), repeat=n):
            check(row, True)
    for n in (9, 19, 47, 83):
        for i in range(9):
            check([rng.randrange(-2, 3) for j in range(n)])
        for row in [[0]*n, [(-1)**i for i in range(n)], [0, 1, 0, -1]*(n//4)]:
            check(row)
    for reps in (3, 9, 23, 61):
        for j, middle in enumerate(([0, 5], [0, 0, 2, 5, 5], [0, 2, 5, 0, 5])):
            F = [9]+middle*reps+[-3]
            row = [y-x+j for x, y in zip(F, F[1:])]
            n = len(row)
            check(row, forced=[(a, n-b, j) for a in range(3) for b in range(3)])
    for k in sorted(C):
        print(k, C[k])
