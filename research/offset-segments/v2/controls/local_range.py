"""Physical split construction of Section 8 of the working manuscript.

Run python3 -B controls/local_range.py. Uses the tested peel, geometric joins and
cascade primitives. Each entry search sees frozen contacts only: the list arrows
have been consumed by all later merges. The raw scans and counters verify semantics.
"""
from bisect import bisect_left, bisect_right
from fractions import Fraction as Q
from itertools import accumulate, combinations, product
from random import Random

from linear_peel import Peel
from linear_range import Index, brute
from range_hulls import C, Cascade, Cell, Line, Node, envelope, merge, pad, stitch, trie


def clone(c):
    if not c:
        return None
    t = object.__new__(Cell)
    t.height, t.first, t.last = c.height, c.first, c.last
    t.lo, t.hi = c.lo, c.hi
    C['historical records'] += 1
    return t


def expose(c, mid):
    # Only private copies of the affected root records can be clipped.
    c.lo, c.hi = clone(c.lo), clone(c.hi)
    return c.expose(mid)


def overlay(l, r, base, note):
    if not l or not r:
        return l or r  # Already a private child copy.
    h = l.height
    assert r.height == h
    C['consumed collisions'] += 1
    l, r = clone(l), clone(r)
    if not h:
        x, y = l.first, r.first
        assert x.x == y.x == base
        note(x)
        note(y)
        C['parallel collisions'] += 1
        return l if x.tie > y.tie else r
    mid = base+(1 << (h-1))
    lu, lv = expose(l, mid)
    ru, rv = expose(r, mid)
    u, v = overlay(lu, ru, base, note), overlay(lv, rv, mid, note)
    stitch(u, v, note)
    l.lo, l.hi = u, v
    l.first, l.last = (u or v).first, (v or u).last
    return l


def from_trie(c, key):
    a, b, base = c.first, c.last, 0
    while a is not b:
        C['historical levels'] += 1
        mid = base+(1 << (c.height-1))
        if b.x < mid:
            c = c.lo
        elif a.x >= mid:
            c, base = c.hi, mid
        else:
            x, y = c.lo.last, c.hi.first
            assert a.x <= x.x < mid <= y.x <= b.x
            C['historical straddles'] += 1
            if key(x) > key(y):
                c, b = c.lo, x
            else:
                c, a, base = c.hi, y, mid
        assert c
    return a


def from_bridge(v, key):
    while v.children:
        u, w = v.children
        x, y = v.bridge
        z = max((x, y), key=key)
        v = u if u.has(z) else w
        C['directional levels'] += 1
    return v.line


class LocalCascade(Cascade):
    def __init__(self, root, n, verify, finger=False):
        self.finger = finger
        super().__init__(root, n, verify)

    def build(self, v):
        if not v.children:
            h = Cell(-1, v.line, v.line)
        else:
            left, right = v.children
            a, b = self.build(left), self.build(right)

            def note(z):
                c = left if left.has(z) else right
                assert c.has(z)
                # Finger leaves are already sorted, no ambient n-sized arrays.
                self.bucket[z.ord if self.finger else z.x].append((c, z))
                C['touched records'] += 1

            if v.weight:
                height = v.weight.bit_length()
                h = overlay(pad(a, height), pad(b, height), 0, note)
            else:
                if a.first.x > b.first.x:
                    a, b = b, a
                stitch(a, b, note)
                v.bridge = (a.last, b.first)
                h = Cell(-1, a.first, b.last)
        if v.convert:
            assert h.height == -1
            h = trie(h, v.convert.bit_length())
        if h.height >= 0:
            v.snapshot = h
        return h

    def enter(self, root, a, b, price, key, directional):
        z0 = from_bridge(root, key) if directional else from_trie(root.snapshot, key)
        rank = bisect_right(root.aug, price)
        assert len(root.aug) <= 2*(root.end-root.start)
        stack = [(root, rank, z0)]
        best = None
        while stack:
            v, k, incoming = stack.pop()
            C['visited'] += 1
            t = v.visit(a, b)
            if t < 0:
                continue
            ranks = v.rank[k]
            if v.has(incoming):
                z = incoming
            else:
                z = v.lines[ranks[0]]
                C['exceptions'] += 1
            if self.verify:
                assert k == bisect_right(v.aug, price)
                assert max(self.labels[v.start:v.end], key=key) is z
            if t > 0:
                if best is None or key(z) > key(best):
                    best = z
                continue
            if v.kind == 'C':
                C['mixed chain tests'] += 1
            for i, c in enumerate(v.children, 1):
                j = 2*ranks[i]
                if j < len(c.aug) and c.aug[j] <= price:
                    j += 1
                stack.append((c, j, z))
        assert best
        return best


class Finger:
    def __init__(self, chain, verify):
        lines = [Line(z.a, z.b, z.x, z.y) for z in reversed(chain)]
        self.items, self.chunks = lines, []

        def balanced(i, j):
            if i+1 == j:
                return Node(lines[i])
            h = (i+j)//2
            return merge(balanced(i, h), balanced(h, j), 'C')

        i = 0
        while i < len(lines):
            j = min(len(lines), 2*i+1)
            pre = envelope(lines[:i])
            keys = [Q(x.y-y.y, x.x-y.x) for x, y in zip(pre, pre[1:])]
            cur = LocalCascade(balanced(i, j), j-i, verify, True)
            self.chunks.append((cur, pre, keys))
            C['geometric prefix slots'] += i
            i = j

    def ask(self, a, b, price, key):
        def fits(t):
            if t > len(self.items):
                return False
            z = self.items[t-1]
            return a <= z.a and z.b <= b

        C['finger attempted'] += 1
        if not fits(1):
            return None
        rank, j = 1, 0
        while fits(2*rank):
            rank *= 2
            j += 1
        # No last-rank binary search necessary: the ordinary containment
        # traversal inside the selected chunk finds its own cutoff.
        cur, pre, keys = self.chunks[j]
        z = cur.query(a, b, price)
        C['finger active'] += 1
        if pre:
            C['finger preceding hull'] += 1
            z = max((z, pre[bisect_right(keys, price)]), key=key)
        return z


def chain_tree(chain, m):
    w = [u.x-v.x for u, v in zip(chain, chain[1:])]+[chain[-1].x]
    p = [0, *accumulate(w)]
    assert p[-1] <= m and all(x > 0 for x in w)
    C['heavy drops'] += sum(g > z.x for g, z in zip(w, chain[1:]))

    def weighted(i, j):
        if i == j:
            return None
        target = (p[i]+p[j]+1)//2
        d = 1
        while True:
            C['median probes'] += 1
            if p[min(i+d, j)] >= target:
                k = bisect_left(p, target, i+1, min(i+d, j)+1)-1
                break
            if p[j-d] < target:
                k = bisect_left(p, target, j-d+1, j+1)-1
                break
            d *= 2
        assert i <= k < j
        return merge(merge(weighted(i, k), Node(chain[k]), 'C'),
                     weighted(k+1, j), 'C')

    res = weighted(0, len(chain))
    res.convert = m
    return res


def table(n):
    B = 1 << (((n-1).bit_length()+1)//2)
    t = [[None]*B for _ in range(B)]

    def fill(i, j):
        if i+1 == j:
            return
        h = (i+j)//2
        for u in range(i, h):
            for v in range(h, j):
                t[u][v] = h
        fill(i, h)
        fill(h, j)
    fill(0, B)
    digits = [divmod(i, B) for i in range(n)]  # Equivalently two counters.

    def seam(i, j):
        a, b = digits[i]
        c, d = digits[j]
        ans = a*B+t[b][d] if a == c else B*t[a][c]
        # Independent check; the algorithm uses the table, not XOR.
        e = (i ^ j).bit_length()
        assert ans == ((i >> e) << e)+(1 << (e-1))
        return ans
    return seam


class Physical:
    def __init__(self, leaves, chains, verify):
        self.direct = chains is None
        self.fingers = {}
        n = len(leaves)
        w = 1 << (n-1).bit_length()
        ranks = [Node(z) for z in leaves]+[None]*(w-n)
        if not self.direct:
            for v in ranks[:n]:
                v.convert = 1
        self.levels = [ranks]
        m = 1
        while m < w:
            nxt = []
            for i in range(0, len(ranks), 2):
                q = (i+1)*m
                v = merge(ranks[i], ranks[i+1], weight=0 if self.direct else 2*m)
                if not self.direct and q < n and chains[q]:
                    group = chain_tree(chains[q], 2*m)
                    self.fingers[q] = Finger(chains[q], verify)
                    v = merge(v, group, weight=2*m)
                nxt.append(v)
            self.levels.append(nxt)
            ranks = nxt
            m *= 2
        self.index = LocalCascade(ranks[0], n, verify)

    def query(self, a, b, price):
        p, q = price.as_integer_ratio()

        def key(z):
            return z.key(p, q)

        h = (b-a-1).bit_length()
        i, j = a >> h, (b-1) >> h
        assert i <= j <= i+1
        z = None
        visits = C['visited']
        for idx in range(i, j+1):
            root = self.levels[h][idx]
            t = self.index.enter(root, a, b, price, key, self.direct)
            if z is None or key(t) > key(z):
                z = t
        used = C['visited']-visits
        assert used <= 40*(h+1), (a, b, used, h)
        C['max visits per query log x100'] = max(
            C['max visits per query log x100'], 100*used//(h+1))
        if i != j and not self.direct:
            split = j << h
            if split in self.fingers:
                u = self.fingers[split].ask(a, b, price, key)
                if u and key(u) > key(z):
                    z = u
                    C['necessary seam winners'] += 1
                    if (split & -split) > 2*(b-a):
                        C['oversized seam winners'] += 1
        if self.index.verify:
            assert z.key(p, q) == max(u.key(p, q) for u in self.index.labels
                                       if a <= u.a and u.b <= b)
        return z


def contained(n, splits, value, verify):
    seam = table(n)
    chains = [[] for _ in range(n)]
    leaves = [Line(i, i+1, 1, value(i, i+1)) for i in range(n)]
    todo = [(0, n)]
    while todo:
        i, j = todo.pop()
        if i+1 < j:
            z = Line(i, j, j-i, value(i, j))
            q = seam(i, j-1)
            assert i < q < j
            if chains[q]:
                v = chains[q][-1]
                t = splits[v.a, v.b]
                assert (i, j) in ((v.a, t), (t, v.b))
            chains[q].append(z)
            t = splits[i, j]
            todo.extend(((t, j), (i, t)))
    return Physical(leaves, chains, verify)


class LocalIndex(Index):
    def __init__(self, row, verify):
        self.n = n = len(row)
        self.Y = Y = [0, *accumulate(row)]
        splits = {t: r[4] for t, r in Peel([1]*n, row).run().items()}
        self.low, self.high = [
            Physical([Line(i, i+1, i if s > 0 else n-i, s*y)
                      for i, y in enumerate(Y)], None, verify)
            for s in (-1, 1)]
        self.contained = contained(n, splits, lambda i, j: Y[j]-Y[i], verify)
        C['unit rows'] += 1

rng = Random(103847)


def unit(row, exhaustive=False):
    n = len(row)
    idx = LocalIndex(row, exhaustive)
    if exhaustive:
        points = [(0, 0)]+[(j-i, sum(row[i:j]))
                          for i, j in combinations(range(n+1), 2)]
        prices = {-20, 0, 20}
        for (x, y), (s, t) in combinations(points, 2):
            if x != s:
                prices.add(Q(y-t, x-s))
        pp = sorted(prices)
        pp = pp+[Q(u+v)/2 for u, v in zip(pp, pp[1:])]
        cases = ((l, r, p) for l, r in combinations(range(n+1), 2) for p in pp)
    else:
        def sample():
            a = rng.randrange(n)
            b = rng.randint(a+1, n)
            return a, b, rng.choice((0, row[a], Q(sum(row[a:b]), b-a),
                                      Q(rng.randint(-57, 57), rng.randint(1, 9))))
        cases = [sample() for _ in range(100)]
    for a, b, p in cases:
        assert idx.ask(a, b, p) == brute(row, a, b, p), (row, a, b, p)
        C['unit windows'] += 1


def arbitrary(n, kind):
    q = n//2
    splits, labels, tasks = {}, {}, [(0, n)]
    while tasks:
        i, j = tasks.pop()
        h = j-i
        labels[i, j] = rng.randint(-80, 80) if kind == 'random' else -h*h
        if h == 1:
            continue
        if kind == 'random':
            t = rng.randrange(i+1, j)
        elif kind == 'center':
            t = i+1 if h%2 == 0 else j-1
        elif kind == 'offset':
            t = min(j-1, max(i+1, (j+i)//2+1))
        else:
            t = i+max(1, h//5)
        splits[i, j] = t
        tasks.extend([(i, t), (t, j)])
    idx = contained(n, splits, lambda i, j: labels[i, j], True)
    C['arbitrary trees'] += 1
    cases = []
    for _ in range(80):
        a, b = sorted(rng.sample(range(n+1), 2))
        cases.append((a, b, -rng.randint(0, 2*n)))
    if kind == 'center' and n % 2 == 0:
        for j in range(1, q+1):
            cases.extend(((q-j, q+j, -4*j), (q-j, q+j, -2*j-1)))
    for a, b, p in cases:
        z = idx.query(a, b, p)
        want = max((t for t in labels if a <= t[0] and t[1] <= b),
                   key=lambda t: (labels[t]-p*(t[1]-t[0]), t[0]-t[1], -t[0]))
        assert (z.a, z.b) == want, (a, b, p, want, z.a, z.b)
        C['arbitrary windows'] += 1


def suite():
    for n in range(1, 6):
        for row in product((-1, 0, 1), repeat=n):
            unit(row, True)
    for n in (9, 16, 31, 64, 129, 256, 443, 512):
        for kind in ('random', 'center', 'offset', 'fifth'):
            arbitrary(n, kind)
        for row in ([0]*n, list(range(n)), list(reversed(range(n))),
                    [(-1)**i for i in range(n)],
                    [rng.randrange(-100000, 100001) for _ in range(n)],
                    [rng.randrange(-4, 5) for _ in range(n)]):
            unit(row)
    for k in sorted(C):
        print(k, C[k])
    assert C['consumed collisions'] <= C['trie cells']
    assert C['historical records'] <= 6*C['consumed collisions']
    assert C['augmented keys'] <= 2*C['exception or root keys']
    assert min(C[k] for k in ('oversized seam winners', 'heavy drops',
                               'historical straddles', 'finger preceding hull',
                               'mixed chain tests', 'discarded stale halves')) > 0


if __name__ == '__main__':
    suite()
