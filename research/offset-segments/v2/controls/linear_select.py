"""Independent arm/selection semantics, not a duplicate of the FC implementation.

Run python3 -B controls/linear_select.py. Uses the real peel constructor, and
an independent destructive implementation of restricted contact counts. For
clarity the test expands all side lists and supplies literal extrema queries.
"""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random

from linear_peel import Peel

rng = Random(700019)
C = Counter()


class Group:
    def __init__(self, a, b, seams, center):
        self.a, self.b, self.seq = a, b, []
        self.L, self.R = [], []
        if b == a+1:
            return
        s = 1 << ((b-a).bit_length()-1)
        cuts = []

        def side(l, r, left, owner):
            v = Group(l, r, seams, center)
            (self.L if left else self.R).append((v, owner))

        while True:
            t, h = seams[a, b]
            self.seq.append((a, b))
            cuts.append((a, b))
            if b-t >= s:
                side(a, t, True, (a, b))
                a = t
            elif t-a >= s:
                side(t, b, False, (a, b))
                b = t
            else:
                side(a, t, True, (a, b))
                side(t, b, False, None)
                self.z = t
                break
        self.R.reverse()
        for key in cuts:
            center[key] = self.z

    def order(self, hits):
        if self.b == self.a+1:
            return [(self.a, self.b)] if (self.a, self.b) in hits else []
        center = [I for I in self.seq if I in hits]
        assert len(center) <= 1
        before = [I for v, _ in self.L for I in v.order(hits)]
        after = [I for v, _ in self.R for I in v.order(hits)]
        return before+center+after


class ArmHull:
    def __init__(self, Y, high):
        n = len(Y)-1
        self.high = high
        self.x = [i if high else n-i for i in range(n)]
        self.y = [Y[i+1] if high else -Y[i] for i in range(n)]
        self.hull = {(i, i+1): (i, i) for i in range(n)}
        self.prev = [None]*n
        self.next = [None]*n
        self.edge = {}

    def price(self, i, j):
        return Q(self.y[j]-self.y[i], self.x[j]-self.x[i])

    def counts(self, u, v, record, z):
        h, k, left, cut = record
        if max(u, v) < z:
            return k, k
        if min(u, v) >= z:
            return k, 0
        assert z == cut
        C['straddling tag reads'] += 1
        return k, left

    def query(self, key, h, z):
        _, v = self.hull[key]
        u = self.prev[v]
        if u is not None and self.edge[u][0] == h:
            return self.counts(u, v, self.edge[u], z)
        return 1, int(v < z)

    def unite(self, a, t, b, z):
        L, R = self.hull.pop((a, t)), self.hull.pop((t, b))
        if not self.high:
            L, R = R, L
        l, u = L
        v, r = R
        old, popped = [], []
        while True:
            p, q = self.prev[u], self.next[v]
            if p is not None and self.price(p, u) <= self.price(u, v):
                old.append((p, u, self.edge.pop(p)))
                popped.append(u)
                u = p
            elif q is not None and self.price(u, v) <= self.price(v, q):
                old.append((v, q, self.edge.pop(v)))
                popped.append(v)
                v = q
            else:
                break
        h = self.price(u, v)
        k, left = 2, (u < z)+(v < z)
        for w in popped:
            if self.price(w, v) == h:
                k += 1
                left += w < z
        for i, j, record in old:
            if record[0] == h and (i == u or self.price(u, i) == h):
                m, x = self.counts(i, j, record, z)
                k += m-2
                left += x-(i < z)-(j < z)
        self.next[u], self.prev[v] = v, u
        self.edge[u] = (h, k, left, z)
        self.hull[a, b] = l, r


class Sample:
    def __init__(self, row, policy=None):
        n = self.n = len(row)
        P = Peel([1]*n, row)
        self.Y = Y = P.Y
        self.seams = S = {(a, b): (t, Q(p, q)) for (a, b), (_, _, p, q, t, kind)
                          in P.run().items()}
        if policy:
            S.clear()
            pending = [(0, n)]
            while pending:
                a, b = pending.pop()
                if b-a <= 1:
                    continue
                opts = [(Q(self.Y[t]-self.Y[a], t-a), t, 0) for t in range(a+1, b)]
                opts += [(Q(self.Y[b]-self.Y[t], b-t), t, 1) for t in range(a+1, b)]
                v = min(opts)[0]
                ties = [r for r in opts if r[0] == v]
                _, t, side = (max(ties, key=lambda e: (e[2], e[1])) if policy == 'right'
                              else rng.choice(ties))
                S[a, b] = t, v
                C['altered-policy exact split ties'] += len(ties) > 1
                pending.extend([(a, t), (t, b)])
        center = {}
        self.root = Group(0, n, S, center)
        low, high = ArmHull(Y, False), ArmHull(Y, True)
        self.tables = {}
        by_size = [[] for i in range(n+1)]
        for a, b in S:
            by_size[b-a].append((a, b))
        for layer in by_size:
            for a, b in layer:
                t, h = S[a, b]
                z = center[a, b]
                u, ul = low.query((a, t), h, z)
                v, vl = high.query((t, b), h, z)
                rho = u*vl if t < z else (u-ul)*v if t > z else 0
                self.tables[a, b] = u*v, rho
                p, q = h.as_integer_ratio()
                F = lambda i: q*Y[i]-p*i
                xs = [i for i in range(a, t) if F(i) == F(a)]
                ys = [j for j in range(t+1, b+1) if F(j) == F(b)]
                assert (u, ul) == (len(xs), sum(i < z for i in xs))
                assert (v, vl) == (len(ys), sum(j <= z for j in ys))
                assert rho == sum((x < z) == (y <= z) for x in xs for y in ys)
                low.unite(a, t, b, z)
                high.unite(a, t, b, z)
                C['restricted product rows'] += 1
                C['positive restricted rows'] += rho > 0
        C['arrays'] += 1


def central(S, F, M, h, e, s, exp):
    """Check the equations on every clipped arm, then descend by ordinal."""
    assert e < s

    def own(I):
        if not I:
            return 0, 0
        a, b = I
        if a < e or b > s or F[b]-F[a] != M:
            return 0, 0
        if b == a+1 or h < S.seams[I][1]:
            return 1, 0
        assert h == S.seams[I][1]
        return S.tables[I]

    def X(a, b, c, d):
        if b <= a or d <= c:
            return 0
        u, v = min(F[a:b]), max(F[c+1:d+1])
        return F[a:b].count(u)*F[c+1:d+1].count(v) if v-u == M else 0

    def visit(g):
        a, b = max(e, g.a), min(s, g.b)
        if b <= a:
            return 0, 0, None
        if g.b == g.a+1:
            K = own((g.a, g.b))[0]
            return K, K+X(a, b, b, s), a
        split = max(a, min(b, g.z))
        inside, children = {}, {}
        for label, arm in [('L', g.L), ('R', g.R)]:
            data = []
            for q, I in arm:
                k, total, ptr = visit(q)
                if ptr is not None:
                    data.append((q, k, total, ptr, own(I)[1]))
            children[label] = data
            inside[label] = sum(k+rho for q, k, total, ptr, rho in data)
        K = inside['L']+inside['R']+X(a, split, split, b)
        allstarts = K+X(a, b, b, s)
        leftstarts = inside['L']+X(a, split, split, s)
        assert allstarts == leftstarts+inside['R']+X(split, b, b, s)
        assert K == (sum(own(I)[0] for I in g.seq)+
                     sum(k for data in children.values() for q, k, total, ptr, rho in data))
        C['partially clipped groups'] += a != g.a or b != g.b
        cumulative, desc = [], []
        for side in ('L', 'R'):
            mass = previous = 0
            for q, k, total, ptr, rho in children[side]:
                lo, hi = max(a, q.a), min(b, q.b)
                mass += k+rho
                if side == 'L':
                    prefix = mass+X(a, hi, split, s)
                else:
                    prefix = mass+X(split, hi, hi, s)
                    C['right end-to-start changes'] += prefix != mass
                    C['right internal changes'] += X(split, hi, hi, b) > 0
                assert prefix-previous == total
                assert total == sum(lo <= x < hi for x, y in exp)
                previous = prefix
                cumulative.append(prefix+(0 if side == 'L' else leftstarts))
                desc.append(ptr)
                C['arm prefix checks'] += 1
            assert previous == (leftstarts if side == 'L' else allstarts-leftstarts)
        return K, allstarts, (cumulative, desc)

    count, total, origin = visit(S.root)
    assert count == total == len(exp)
    for j, answer in enumerate(exp):
        ptr, rank = origin, j
        while not isinstance(ptr, int):
            cumulative, desc = ptr
            i = bisect_right(cumulative, rank)
            if i:
                rank -= cumulative[i-1]
            ptr = desc[i]
        ends = [u for u in range(ptr+1, s+1) if F[u]-F[ptr] == M]
        assert (ptr, ends[rank]) == answer
        C['central ranks'] += 1


def box(F, M, answers, mode, box):
    a, b, c, d = box
    target = [(i, j) for i, j in answers if a <= i < b and c <= j-1 < d]
    P = []
    if a < min(b, c):
        L, H = min(F[a:min(b, c)]), max(F[c+1:d+1])
        starts = [i for i in range(a, min(b, c)) if F[i] == L]
        ends = [j for j in range(c+1, d+1) if F[j] == H]
        if mode == 0 and H-L == M:
            P.extend((i, j) for i in starts for j in ends)
        if mode != 0 and any(i < c for i, j in target):
            P.append((starts[-1], ends[0]))
    u = max(a, c)
    if u < min(b, d):
        local = [(i, j) for i, j in answers if u <= i < j <= d]
        P.extend(local[:sum(i < b for i, j in local)])
    assert P == target
    C['rectangle tests'] += 1
    C['rectangle ranks'] += len(P)


def exercise(row, full=True, special=None, policy=None):
    S = Sample(row, policy)
    n, Y = S.n, S.Y
    prices = sorted(set(row) | {Q(0), Q(1, 2)} | {h for t, h in S.seams.values()})
    tasks = ([(l, r, h) for l in range(n) for r in range(l+1, n+1) for h in prices]
             if full else [])
    if not full:
        for i in range(22):
            l, r = sorted(rng.sample(range(n+1), 2))
            tasks.append((l, r, rng.choice(prices)))
    if special is not None:
        tasks.extend((l, n-r, special) for l in range(3) for r in range(3))
    for l, r, h in tasks:
        p, q = h.as_integer_ratio()
        F = [q*y-p*i for i, y in enumerate(Y)]
        values = {(x, y): F[y]-F[x] for x in range(l, r) for y in range(x+1, r+1)}
        M = max(values.values())
        answers = [I for I in values if values[I] == M]
        irr = [(x, y) for x, y in answers if all(F[x] < F[i] < F[y]
                                                 for i in range(x+1, y))]
        d = min(y-x for x, y in answers)
        short = [(x, y) for x, y in answers if y-x == d]
        for mode in [irr, short]:
            tree = {I for I in mode if I in S.seams or I[1]-I[0] == 1}
            found = S.root.order(tree)
            assert found == sorted(tree) and len(mode)-len(tree) <= 2
            for j, I in enumerate(mode):
                if I not in tree:
                    found.insert(j, I)
            assert found == mode
            C['disjoint ranks'] += len(mode)
        e = max(range(l, r+1), key=lambda i: (F[i], i))
        s = min(range(l, r+1), key=lambda i: (F[i], i))
        if e < s:
            central(S, F, M, h, e, s, [(x, y) for x, y in answers if e <= x < y <= s])
        for _ in range(2):
            a, b = sorted(rng.sample(range(l, r+1), 2))
            c, d1 = sorted(rng.sample(range(l, r+1), 2))
            for j, mode in enumerate([answers, irr, short]):
                box(F, M, mode, j, (a, b, c, d1))
        C['window prices'] += 1


if __name__ == '__main__':
    for n in range(1, 6):
        for row in product((-1, 0, 1), repeat=n):
            exercise(row)
    for n in (9, 17, 29, 62):
        for _ in range(12):
            exercise([rng.randint(-2, 2) for i in range(n)], False)
    for j, m in enumerate(([0, 1], [0, 0, 5, 5], [0, 3, 5, 0, 5], [0, 5, 2, 5])):
        for reps in (2, 8, 18):
            path = [11]+m*reps+[-4]
            for policy in (None, 'right', 'random'):
                exercise([y-x+j for x, y in zip(path, path[1:])], False, j, policy)
    for _ in range(48):
        m = [rng.choice([0, 0, 0, 1, 2, 4, 5, 5, 5]) for i in range(47)]
        path = [11, 0]+m+[5, -4]
        exercise([y-x for x, y in zip(path, path[1:])], False, 0, 'right')
    for k in sorted(C):
        print(k, C[k])
