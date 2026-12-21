"""Linear-build unit OMSS: chronological groups, exact tries, change cascades.

Run python3 -B controls/linear_range.py. Also imports linear_peel.py and
range_hulls.py. Brute oracle scans, rational arithmetic and assertions are
verification overhead; see Section 7 of the working manuscript for the abstract model.
"""
from bisect import bisect_left
from fractions import Fraction as Q
from itertools import accumulate, combinations, product
from random import Random

from linear_peel import Peel
from range_hulls import C, Cascade, Line, Node, merge

rng = Random(177031)


def chronology(n, seams, value):
    def label(a, b):
        return Node(Line(a, b, b-a, value(a, b)))

    def group(a, b):
        m = b-a
        if m == 1:
            v = label(a, b)
            v.convert = 1
            return v
        s = 1 << (m.bit_length()-1)
        sides, chain, ws = [], [], [0]

        def add_side(i, j, color):
            sides.append((color, group(i, j)))
            ws.append(ws[-1]+j-i)

        while True:
            chain.append(label(a, b))
            t = seams[a, b]
            if t-a >= s:
                add_side(t, b, 'R')
                b = t
            elif b-t >= s:
                add_side(a, t, 'L')
                a = t
            else:
                add_side(a, t, 'L')
                add_side(t, b, 'R')
                break
        assert len(chain)+1 == len(sides) and ws[-1] == m
        chain.append(None)

        def weighted(i, j, kind):
            if i+1 == j:
                if kind == 'C':
                    return chain[i]
                col, v = sides[i]
                return v if col == kind else None
            total = ws[j]-ws[i]
            k = bisect_left(ws, ws[i]+(total+1)//2, i+1, j+1)-1
            mid = weighted(k, k+1, kind)
            l = weighted(i, k, kind) if i < k else None
            r = weighted(k+1, j, kind) if k+1 < j else None
            typ, weight = ('C', 0) if kind == 'C' else ('P', total)
            return merge(merge(l, mid, typ, weight), r, typ, weight)

        L, R, T = [weighted(0, len(sides), k) for k in 'LRC']
        T.convert = m
        return merge(merge(L, R, 'P', m), T, 'P', m)

    return group(0, n)


def directional(Y, sign, check):
    n = len(Y)-1

    def tree(a, b):
        if a+1 == b:
            return Node(Line(a, b, a if sign > 0 else n-a, sign*Y[a]))
        t = (a+b)//2
        return merge(tree(a, t), tree(t, b))
    return Cascade(tree(0, n+1), n, check)


class Index:
    def __init__(self, row, check):
        self.n = n = len(row)
        self.Y = Y = [0, *accumulate(row)]
        P = Peel([1]*n, row)
        seams = {t: r[4] for t, r in P.run().items()}
        self.high, self.low = [directional(Y, s, check) for s in (1, -1)]
        root = chronology(n, seams, lambda a, b: Y[b]-Y[a])
        self.contained = Cascade(root, n, check)
        C['unit arrays'] += 1

    def ask(self, a, b, price):
        Y = self.Y
        p, q = price.as_integer_ratio()

        def key(I):
            l, r = I
            return q*(Y[r]-Y[l])-p*(r-l), l-r, -l

        e = self.high.query(a, b+1, price).a
        s = self.low.query(a, b+1, price).a
        if s < e:
            C['direct'] += 1
            return s, e
        assert e < s
        z = self.contained.query(e, s, price)
        assert e <= z.a < z.b <= s
        candidates = [(z.a, z.b)]
        if a < e:
            candidates.append((self.low.query(a, e, price).a, e))
        if s < b:
            candidates.append((s, self.high.query(s+1, b+1, price).a))
        C['drawdown'] += 1
        return max(candidates, key=key)


def brute(row, a, b, price):
    """Independent streaming oracle, with last minimum and right-active ties."""
    p, q = price.as_integer_ratio()
    best, bestkey = None, None
    start, score = a, 0
    for i in range(a, b):
        if score <= 0:
            start, score = i, 0
        score += q*row[i]-p
        key = score, start-i-1, -start
        if best is None or key > bestkey:
            best, bestkey = (start, i+1), key
    return best


def trials(row, all_prices=False):
    n = len(row)
    I = Index(row, all_prices)
    if all_prices:
        prices = {-20, 0, 20}
        pts = [(0, 0)]+[(b-a, sum(row[a:b]))
                         for a in range(n) for b in range(a+1, n+1)]
        for (x, y), (u, v) in combinations(pts, 2):
            if x != u:
                prices.add(Q(y-v, x-u))
        pp = sorted(prices)
        pp.extend((x+y)/2 if isinstance(x+y, Q) else Q(x+y, 2)
                  for x, y in zip(pp[:], pp[1:]))
        cases = ((l, r, p) for l in range(n) for r in range(l+1, n+1) for p in pp)
    else:
        def randomcase():
            l = rng.randrange(n)
            r = rng.randint(l+1, n)
            price = rng.choice([Q(rng.randrange(-35, 36), rng.randint(1, 15)),
                                0, row[l], Q(sum(row[l:r]), r-l)])
            return l, r, price
        cases = [randomcase() for _ in range(80)]+[(0, n, 0)]
    for l, r, p in cases:
        got = I.ask(l, r, p)
        exp = brute(row, l, r, p)
        assert got == exp, (row, l, r, p, got, exp)


def arbitrary(n, mode):
    """No peel promise or additive labels, including a convex all-on-hull stress."""
    def split(a, b):
        span = b-a
        if mode == 'random':
            return rng.randrange(a+1, b)
        if mode == 'balanced':
            return (a+b)//2
        if mode == 'two-combs':
            return (a+b)//2 if span == n else (a+1 if a < n//2 else b-1)
        if mode == 'alternating':
            return a+1 if span%2 else b-1
        return a+max(1, span//3)

    y, seams, tasks = {}, {}, [(0, n)]
    while tasks:
        a, b = tasks.pop()
        h = b-a
        y[a, b] = rng.randint(-200, 200) if mode == 'random' else -h*h
        if h > 1:
            t = seams[a, b] = split(a, b)
            tasks.extend([(a, t), (t, b)])
    I = Cascade(chronology(n, seams, lambda a, b: y[a, b]), n, True)
    for _ in range(65):
        a, b = sorted(rng.sample(range(n+1), 2))
        p, q = -rng.randrange(2*n+1), 1
        z = I.query(a, b, p)
        exp = max((t for t in y if a <= t[0] and t[1] <= b),
                  key=lambda t: (q*y[t]-p*(t[1]-t[0]), t[0]-t[1], -t[0]))
        assert (z.a, z.b) == exp
        C['arbitrary label queries'] += 1
    C['arbitrary trees'] += 1


def suite():
    for n in range(1, 6):
        for row in product((-1, 0, 1), repeat=n):
            trials(row, True)
    for n in (9, 31, 32, 81, 128, 201, 295, 543):
        for mode in ('random', 'balanced', 'two-combs', 'alternating', 'thirds'):
            arbitrary(n, mode)
        for row in [[0]*n, list(range(n)), list(reversed(range(n))),
                    [(-1)**i for i in range(n)],
                    [rng.randint(-200000, 200000) for _ in range(n)],
                    [rng.randint(-4, 4) for _ in range(n)]]:
            trials(row)


if __name__ == '__main__':
    suite()
    for x in sorted(C):
        print(x, C[x])
    assert C['consumed collisions'] <= C['trie cells']
    assert C['augmented keys'] <= 2*C['exception or root keys']
