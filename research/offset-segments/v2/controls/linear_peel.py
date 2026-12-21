"""Exact independent full algorithm: dyadic geometry, nested summaries and failures.

Run python3 -B controls/linear_peel.py. The independent brute comparisons at
the end, plus assertions and counters, are not part of the time bound.
"""
from collections import Counter
from itertools import accumulate
from random import Random

C = Counter()
rng = Random(885901)
empty = (0, None, None)


def join(l, r):
    return (l[0]+r[0], l, r)


def select(T, j):
    assert 0 <= j < T[0]
    while T[2] is not None:
        l, r = T[1:]
        if j < l[0]:
            T = l
        else:
            T, j = r, j-l[0]
    return T[1]


def clip(T, k, left):
    """Keep first k (left=True), otherwise keep last k."""
    if not k:
        return empty
    if k == T[0]:
        return T
    l, r = T[1:]
    if left:
        return join(clip(l, min(k, l[0]), left),
                    clip(r, max(0, k-l[0]), left))
    return join(clip(l, max(0, k-r[0]), left),
                clip(r, min(k, r[0]), left))


class Index:
    def __init__(self, X, Y):
        self.X, self.Y, self.minus = X, Y, [-y for y in Y]
        K = 16*(X[-1]-X[0]+1)**4
        Z = [K*y+(x-X[0])**2 for x, y in zip(X, Y)]
        self.N = 1 << (len(X)-1).bit_length()
        self.H = []
        for H in (Z, [-z for z in Z]):
            tree = [empty]*(2*self.N)
            for i in range(len(X)):
                tree[self.N+i] = (1, i, None)
            for j in reversed(range(1, self.N)):
                l, r = tree[2*j], tree[2*j+1]
                tree[j] = self.merge(H, l, r) if l[0] and r[0] else join(l, r)
            self.H.append(tree)

    def support(self, T, H, p, q):
        """Minimize H - p X/q on the given lower convex path."""
        a, b = 0, T[0]-1
        X = self.X
        while a < b:
            m = (a+b)//2
            u, v = select(T, m), select(T, m+1)
            if q*(H[v]-H[u]) < p*(X[v]-X[u]):
                a = m+1
            else:
                b = m
        return select(T, a)

    def merge(self, H, l, r):
        X = self.X

        def cut(T):
            a, b = 0, T[0]-1
            while a < b:
                m = (a+b)//2
                u, v = select(T, m), select(T, m+1)
                p, q = H[v]-H[u], X[v]-X[u]
                i, j = self.support(l, H, p, q), self.support(r, H, p, q)
                relation = q*(H[i]-H[j])-p*(X[i]-X[j])
                assert relation
                if relation < 0:
                    a = m+1
                else:
                    b = m
            return a

        C['persistent merges'] += 1
        return join(clip(l, 1+cut(l), True), clip(r, r[0]-cut(r), False))

    def blocks(self, A, side):
        H, N = self.H[side], self.N
        for a, b in A:
            l, r = N+a, N+b+1
            while l < r:
                if l & 1:
                    yield H[l]
                    l += 1
                if r & 1:
                    r -= 1
                    yield H[r]
                l, r = l//2, r//2

    def ok(self, A, record, side):
        a, b, p, q, t, kind = record
        X, H, pivot = self.X, self.Y, a
        if side:
            H, p, pivot = self.minus, -p, b
        for T in self.blocks(A, side):
            u = self.support(T, H, p, q)
            if q*(H[u]-H[pivot]) < p*(X[u]-X[pivot]):
                return False
        return True

    def split(self, A, a, b):
        """Exact minimum using retained interior runs A; endpoints are outside."""
        X, Y = self.X, self.Y
        best = None
        for side in (0, 1):
            def chord(t):
                i, j = (t, b) if side else (a, t)
                return Y[j]-Y[i], X[j]-X[i]

            for T in self.blocks(A, side):
                l, r = 0, T[0]-1
                while l < r:
                    m = (l+r)//2
                    p, q = chord(select(T, m))
                    h, k = chord(select(T, m+1))
                    if p*k > h*q:
                        l = m+1
                    else:
                        r = m
                t = select(T, l)
                p, q = chord(t)
                if best is None or p*best[3] < q*best[2]:
                    best = a, b, p, q, t, side
        assert best
        return best


class Trace:
    def __init__(self, a, b):
        self.a, self.b = a, b
        self.size = self.nested = 0
        self.last = [None]*4
        self.first = self.tail = None
        self.correction = False

    def emit(self, r, L):
        assert (self.a, self.b) == r[:2]
        t, kind = r[4:6]
        right = t > L
        if right:
            self.b = t
        else:
            self.a = t
        self.last[kind] = r
        if right != bool(kind):
            self.last[2+kind] = r
        u = [r, None]
        if self.size:
            self.tail[1] = u
        else:
            self.first = u
        self.tail = u
        self.size += 1

    def extend(self, child):
        assert (self.a, self.b) == child.first[0][:2]
        if self.size:
            self.tail[1] = child.first
        else:
            self.first = child.first
        self.tail = child.tail
        self.a, self.b = child.a, child.b
        self.size += child.size
        self.last = [v or u for u, v in zip(self.last, child.last)]
        self.nested += child.nested
        C['constant-time transfers'] += 1

    def records(self):
        x = self.first
        while x:
            yield x[0]
            x = x[1]


class Peel:
    def __init__(self, d, m):
        self.X, self.Y = [0, *accumulate(d)], [0, *accumulate(m)]
        self.n = len(d)
        self.idx = Index(self.X, self.Y)
        self.B, self.K = [4], [1]
        while 8*self.B[-1]**2 <= self.n:
            self.B.append(self.B[-1]**2)
            self.K.append(max(2, self.K[-1]**2))

    def attempt(self, j, a, b, outside=None):
        B, K = self.B[j], self.K[j]
        L, R = a+2*B, b-2*B
        if outside is None:
            middle = [(L+1, R-1)]
        else:
            u, v = outside
            assert L < u < v < R
            middle = [(L+1, u), (v, R-1)]
        tr = Trace(a, b)
        if not j:
            r = self.idx.split([(a+1, L), (R, b-1)], a, b)
            tr.emit(r, L)
        else:
            while tr.a-a < B and b-tr.b < B and tr.size < K:
                child = self.attempt(j-1, tr.a, tr.b, (L, R))
                tr.extend(child)
        C[f'level {j} attempts'] += 1
        assert 1 <= tr.size <= 2*K
        assert max(tr.a-a, b-tr.b) >= B or tr.size >= K
        if all(self.idx.ok(middle, tr.last[k], side)
               for side, ks in [(0, (0, 1, 2)), (1, (0, 1, 3))]
               for k in ks if tr.last[k]):
            C['accepted nested corrections'] += bool(tr.nested)
            return tr

        fix = Trace(a, b)
        for r in tr.records():
            p, q = r[:2]
            assert max(p-a, b-q) <= 3*B//2
            if not (self.idx.ok(middle, r, 0) and self.idx.ok(middle, r, 1)):
                true = self.idx.split(middle, p, q)
                assert true[2]*r[3] < r[2]*true[3]
                assert min(true[4]-p, q-true[4]) > B//2
                C['failures'] += 1
                C['delayed failures'] += fix.size > 0
                C['rejected nested traces'] += bool(tr.nested)
                fix.emit(true, outside[0] if outside else L)
                fix.correction = True
                fix.nested = 1
                return fix
            fix.emit(r, L)
        raise AssertionError('summary was not an exact simultaneous test')

    def run(self):
        todo = [(0, self.n)]
        tree = {}
        while todo:
            a, b = todo.pop()
            if b-a <= 1:
                continue
            if b-a < 32:
                r = self.idx.split([(a+1, b-1)], a, b)
                tree[a, b] = r
                todo.extend([(a, r[4]), (r[4], b)])
                continue
            j = len(self.B)-1
            while 8*self.B[j] > b-a:
                j -= 1
            L, p, q = a+2*self.B[j], a, b
            tr = self.attempt(j, a, b)
            for h, r in enumerate(tr.records(), 1):
                assert (p, q) == r[:2]
                tree[p, q] = r
                t = r[4]
                if h == tr.size and tr.correction:
                    todo.extend([(p, t), (t, q)])
                    break
                if t <= L:
                    todo.append((p, t))
                    p = t
                else:
                    todo.append((t, q))
                    q = t
            else:
                assert (p, q) == (tr.a, tr.b)
                todo.append((p, q))
        assert len(tree) == self.n-1
        return tree

    def check(self, tree):
        """Direct, independent certificate on each original uncompressed interval."""
        X, Y = self.X, self.Y
        for (a, b), record in tree.items():
            _, _, p, q, t, kind = record
            assert a < t < b
            i, j = (t, b) if kind else (a, t)
            assert q*(Y[j]-Y[i]) == p*(X[j]-X[i])
            lo, hi = q*Y[a]-p*X[a], q*Y[b]-p*X[b]
            for k in range(a+1, b):
                assert lo <= q*Y[k]-p*X[k] <= hi
            C['original interior vertices'] += b-a-1
            C['original tree splits'] += 1
        C['arrays'] += 1


def suite():
    for n in (3, 31, 32, 69, 127, 128, 159, 261, 575, 2048, 2269):
        for pattern in range(6 if n < 600 else 3):
            d = [1]*n
            if pattern == 0:
                m = [rng.randint(-2, 2) for _ in range(n)]
            elif pattern == 1:
                d = [rng.randrange(1, 100) for _ in range(n)]
                m = [rng.randrange(-10000, 10001) for _ in range(n)]
            elif pattern == 2:
                m = [0]*n
            elif pattern == 3:
                m = list(range(n))
            elif pattern == 4:
                m = list(reversed(range(n)))
            else:
                m = [(-1)**i*(n-i) for i in range(n)]
            P = Peel(d, m)
            P.check(P.run())
    for _ in range(70):
        n = rng.randint(128, 350)
        P = Peel([rng.randrange(1, 9) for i in range(n)],
                 [rng.randrange(-7, 8) for i in range(n)])
        P.check(P.run())


if __name__ == '__main__':
    suite()
    for k in sorted(C):
        print(k, C[k])
