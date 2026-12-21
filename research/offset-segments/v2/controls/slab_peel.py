"""Independent exact replay: inward bridge walk and four-record slab batching.
No geometric package. The middle hull oracle is replaced by a literal scan.
Run python3 -B controls/slab_peel.py. Never use floating point.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import accumulate, product
from random import Random

C = Counter()
rng = Random(0x9208)


class Wing:
    """Undo a stack, preserving O(1) access to inward neighbors of contacts."""

    def __init__(self, path, X, Z, direction):
        self.path, self.history, self.inner = [], [], {}
        for v in path:
            h, undone = self.path, []
            while len(h) >= 2:
                p, q = h[-2:]
                turn = (Z[v]-Z[q])*(X[q]-X[p])-(X[v]-X[q])*(Z[q]-Z[p])
                assert turn
                if turn*direction > 0:
                    break
                undone.append(h.pop())
            self.inner[v] = h[-1] if h else None
            h.append(v)
            self.history.append(undone)

    def erase(self):
        self.path.pop()
        self.path.extend(reversed(self.history.pop()))
        assert self.path


class Bridge:
    def __init__(self, X, Z, left, right):
        self.X, self.Z = X, Z
        self.gap2 = X[left[-1]]+X[right[0]]
        self.L = Wing(reversed(left), X, Z, -1)
        self.R = Wing(right, X, Z, +1)
        self.u, self.v, self.moves = left[0], right[-1], 0
        self.walk()

    def erase(self, left):
        old_u, old_v = self.u, self.v
        if left:
            self.L.erase()
            self.u = max(self.u, self.L.path[-1])
        else:
            self.R.erase()
            self.v = min(self.v, self.R.path[-1])
        self.walk()
        assert old_u <= self.u < self.v <= old_v

    def walk(self):
        X, Z, w = self.X, self.Z, self.gap2
        u, v = self.u, self.v
        while True:
            i, j = self.L.inner[u], self.R.inner[v]
            if i is not None:
                a, b = Z[i]-Z[u], X[i]-X[u]
            if j is not None:
                c, d = Z[v]-Z[j], X[v]-X[j]
            if i is not None and j is not None and a*d < b*c:
                left = (2*Z[u]*b+a*(w-2*X[u]))*d < (2*Z[v]*d+c*(w-2*X[v]))*b
                C['crossing edge decisions'] += 1
            else:
                p, q = Z[v]-Z[u], X[v]-X[u]
                if i is not None and p*b > a*q:
                    left = True
                elif j is not None and p*d < c*q:
                    left = False
                else:
                    break
                C['ordered edge decisions'] += 1
            if left:
                u = i
            else:
                v = j
            self.moves += 1
        self.u, self.v = u, v
        # Independent witness: every active vertex, not just a hull neighbor.
        assert all((Z[t]-Z[u])*(X[v]-X[u]) >= (X[t]-X[u])*(Z[v]-Z[u])
                   for t in self.active)
        C['supporting bridge checks'] += 1

    @property
    def active(self):
        return self.L.history and self._active()

    def _active(self):
        # In tests X is the compressed vertex vector, so both groups contiguous.
        return range(self.L.path[-1], self.R.path[-1]+1)

    def edge_tip(self, is_left):
        h = (self.L if is_left else self.R).path
        if is_left:
            return self.v if h[-1] == self.u else h[-2]
        return self.u if h[-1] == self.v else h[-2]


def brute(X, Y, a, b, candidates):
    return min((Q(Y[j]-Y[i], X[j]-X[i]), t, k)
               for t in candidates for i, j, k in [(a, t, 0), (t, b, 1)])


def simulate(X, Y, w, target):
    # X carries positive integral increments, Y integral. K makes x^2/K
    # smaller than every nonzero comparison of any two secant slopes.
    K = 16*(X[-1]-X[0]+1)**4
    Z = [K*y+(x-X[0])**2 for x, y in zip(X, Y)]
    a, b = 0, len(X)-1
    lower, upper = (Bridge(X, [s*z for z in Z], range(w), range(w, b+1))
                    for s in (+1, -1))
    trace = []
    records = [None]*4
    while a < target and b > len(X)-1-target:
        i, j = lower.edge_tip(True), upper.edge_tip(False)
        (price, t, kind) = min([(Q(Z[i]-Z[a], X[i]-X[a]), i, 0),
                                (Q(Z[b]-Z[j], X[b]-X[j]), j, 1)])
        assert a < t < b
        value = Q(Y[t]-Y[a], X[t]-X[a]) if not kind else Q(Y[b]-Y[t], X[b]-X[t])
        assert value == brute(X, Y, a, b, range(a+1, b))[0]
        record = a, b, value, t, kind
        records[kind] = record
        if (t >= w) != bool(kind):
            records[2+kind] = record
            C['opposite-slab cuts'] += 1
        trace.append((record, tuple(records)))
        while t < w and a < t or t >= w and b > t:
            for H in (lower, upper):
                H.erase(t < w)
            if t < w:
                a += 1
            else:
                b -= 1
        C['slab cuts'] += 1
    for H in (lower, upper):
        assert H.moves <= len(X)-2
    return trace


def test(durations, masses, B):
    X = [0, *accumulate(durations)]
    Y = [0, *accumulate(masses)]
    n = len(durations)
    todo, made = [(0, n)], {}
    while todo:
        i, j = todo.pop()
        if j-i <= 4*B+1:
            if j-i > 1:
                p, t, kind = brute(X, Y, i, j, range(i+1, j))
                made[i, j] = p, t, kind
                todo.extend([(i, t), (t, j)])
            continue
        w = 2*B+1
        keep = [*range(i, i+w), *range(j+1-w, j+1)]
        middle = range(i+w, j+1-w)
        assert middle
        P, Qy = ([vec[t] for t in keep] for vec in (X, Y))
        trace = simulate(P, Qy, w, B)

        def line(record, x, top):
            r = record[int(top)]
            return Qy[r]+record[2]*(x-P[r])

        # Test the full envelope, not just membership of a given middle.
        for top, ids, fn in [(True, (0, 1, 3), min), (False, (0, 1, 2), max)]:
            for x in [P[w-1], P[w], *[X[t] for t in middle]]:
                old = None
                for r, records in trace:
                    exact = line(r, x, top)
                    old = exact if old is None else fn(old, exact)
                    assert old == fn(line(records[k], x, top)
                                     for k in ids if records[k] is not None)
                    C['envelope comparisons'] += 1

        def valid(m):
            records = trace[m-1][1]
            return all((line(records[k], X[t], True) >= Y[t] if high else
                        line(records[k], X[t], False) <= Y[t])
                       for high, ids in [(True, (0, 1, 3)), (False, (0, 1, 2))]
                       for k in ids if records[k] for t in middle)

        lo, hi = 0, len(trace)+1
        while lo+1 < hi:
            m = (lo+hi)//2
            if valid(m):
                lo = m
            else:
                hi = m
        for idx, (r, records) in enumerate(trace):
            ai, bi, p, ti, kind = r
            a, b, t = keep[ai], keep[bi], keep[ti]
            best = brute(X, Y, a, b, range(a+1, b))
            if idx == lo:
                assert best[0] < p
                p, t, kind = brute(X, Y, a, b, middle)
                assert p == best[0] and a+B < t < b-B
                made[a, b] = (p, t, kind)
                todo.extend([(a, t), (t, b)])
                C['strict failures'] += 1
                C['delayed failures'] += idx > 0
                break
            assert best[0] == p
            made[a, b] = (p, t, kind)
            if ti < w:
                todo.append((a, t))
                a = t
            else:
                todo.append((t, b))
                b = t
            C['certified splits'] += 1
        else:
            assert max(a-i, j-b) >= B
            C['fully certified batches'] += 1
            todo.append((a, b))
    assert len(made) == n-1
    C['arrays'] += 1
    C['tree cuts'] += len(made)


if __name__ == '__main__':
    for n in (6, 7):
        for row in product((-1, 0, 1), repeat=n):
            test([1]*n, row, 1)
    for n in (16, 42, 80, 132):
        for B in (1, 2, 3, 7, 12, 25):
            if 4*B+1 >= n:
                continue
            for row in [[0]*n, list(range(n)), list(reversed(range(n))),
                        [1, -1]*(n//2), [1]*(n//2)+[-1]*(n//2)]:
                test([1]*n, row, B)
            for _ in range(10):
                test([rng.randrange(1, 100) for i in range(n)],
                     [rng.randrange(-500, 501) for i in range(n)], B)
    for k in sorted(C):
        print(k, C[k])
