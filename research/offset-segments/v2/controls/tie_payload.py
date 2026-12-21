"""Equality payloads on the exact destructive overlay in LINEAR-TIES.
Run with linear_ties.py. No floating point except an infinity sentinel.
"""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q

from range_hulls import Cascade, Cell, Line, Node, bad, merge, pad, trie

C = Counter()
INF = float('inf')


def unite(x, y):
    return (x, y) if x is not None and y is not None else x or y


def labels(x):
    todo = [] if x is None else [x]
    while todo:
        item = todo.pop()
        if isinstance(item, tuple):
            todo.extend(reversed(item))
        else:
            yield item


class Bag:
    __slots__ = ('raw', 'other', 'size', 'minimum', 'extra', 'number', 'lo', 'hi')

    def __init__(self, z, h=INF, extra=0):
        self.raw, self.other = z, None
        self.size, self.minimum, self.extra, self.number = 1, h, extra, 0
        self.lo = self.hi = z.a

    def above(self, h):
        assert h <= self.minimum
        return (self.other, self.number) if h == self.minimum else (self.raw, self.size)


def combine(a, b):
    if not a or not b:
        return a or b
    c = Bag.__new__(Bag)
    c.raw, c.size = unite(a.raw, b.raw), a.size+b.size
    c.minimum = min(a.minimum, b.minimum)
    u, n = a.above(c.minimum)
    v, m = b.above(c.minimum)
    c.other, c.number = unite(u, v), n+m
    c.extra = ((a.extra if a.minimum == c.minimum else 0) +
               (b.extra if b.minimum == c.minimum else 0))
    c.lo, c.hi = min(a.lo, b.lo), max(a.hi, b.hi)
    return c


def value(z, h):
    p, q = h.as_integer_ratio()
    return q*z.y-p*z.x


def at(snap, h):
    bucket, before, after = snap
    for edge in (before, after):
        if edge and h == edge[0]:
            return edge[3]
    return bucket


class Payload:
    """Only the immutable snapshots and bags survive an overwritten link."""
    def __init__(self):
        self.edge, self.bags = {}, {}

    def snap(self, z):
        return self.bags[z], self.edge.get(z.prev), self.edge.get(z)

    def detach(self, u, v, note):
        assert u.next is v and v.prev is u
        note(u)
        note(v)
        return self.edge.pop(u)

    def join(self, l, r, note, deferred=()):
        if l.first.x > r.first.x:
            l, r = r, l
        assert l.last.x < r.first.x
        assert l.last.next is None and r.first.prev is None
        L, R = [], []
        while True:
            u, v = l.last, r.first
            if u.prev and bad(u.prev, u, v):
                L.extend([(None, u, self.bags[u]), self.detach(u.prev, u, note)[:3]])
                l.last = u.prev
                l.last.next = u.prev = None
            elif v.next and bad(u, v, v.next):
                R.extend([(None, v, self.bags[v]), self.detach(v, v.next, note)[:3]])
                r.first = v.next
                r.first.prev = v.next = None
            else:
                break
        note(u)
        note(v)
        h = Q(v.y-u.y, v.x-u.x)
        score = value(u, h)
        active = None
        for old, z, dormant in [*reversed(L), *R, *deferred]:
            if dormant and (old is None or old == h) and value(z, h) == score:
                active = combine(active, dormant)
                C['vertex or edge bag retained'] += 1
        full = combine(combine(self.bags[u], active), self.bags[v])
        self.edge[u] = h, u, active, full
        u.next, v.prev = v, u
        return h, full

    def overlay(self, l, r, base, note):
        if not l or not r:
            return l or r
        h = l.height
        assert r.height == h
        if not h:
            x, y = l.first, r.first
            note(x)
            note(y)
            if x.tie < y.tie:
                l, x, y = r, y, x
            if x.y == y.y:
                self.bags[x] = combine(self.bags[x], self.bags[y])
                C['parallel bag joins'] += 1
            return l
        mid = base+(1 << (h-1))
        deferred = []

        def halves(t):
            if t.first.x < mid <= t.last.x:
                e = self.detach(t.lo.last, t.hi.first, note)
                if e[2]:
                    deferred.append(e[:3])
                    C['nonempty deferred bags'] += 1
            return t.expose(mid)

        lu, lv = halves(l)
        ru, rv = halves(r)
        a = self.overlay(lu, ru, base, note)
        b = self.overlay(lv, rv, mid, note)
        if a and b:
            price, full = self.join(a, b, note, deferred)
            C['deferred reattachments'] += sum(
                h == price and value(z, h) == value(a.last, h) for h, z, P in deferred)
        else:
            assert not deferred
        l.lo, l.hi = a, b
        l.first, l.last = (a or b).first, (b or a).last
        return l


class Tagged(Cascade):
    def __init__(self, root, n, stats=None):
        self.data, self.stats = Payload(), stats or {}
        self.saved, self.bridge = {}, {}
        super().__init__(root, n)
        for z in root.lines:
            self.saved[root, z] = self.data.snap(z)

    def build(self, v):
        D = self.data
        if not v.children:
            z = v.line
            h = Cell(-1, z, z)
            D.bags[z] = Bag(z, *self.stats.get((z.a, z.b), (INF, 0)))
        else:
            left, right = v.children
            a, b = self.build(left), self.build(right)

            def note(z):
                c = left if left.has(z) else right
                assert c.has(z)
                if (c, z) not in self.saved:
                    self.saved[c, z] = D.snap(z)
                    self.bucket[z.x].append((c, z))
                    C['first-touch snapshots'] += 1

            if v.weight:
                height = v.weight.bit_length()
                h = D.overlay(pad(a, height), pad(b, height), 0, note)
            else:
                if a.first.x > b.first.x:
                    a, b = b, a
                self.bridge[v] = D.join(a, b, note)
                h = Cell(-1, a.first, b.last)
        if v.convert:
            h = trie(h, v.convert.bit_length())
        return h

    def cover(self, a, b, h, verify=False):
        p, q = h.as_integer_ratio()
        parts = []

        def walk(v, k, route=None):
            st = v.visit(a, b)
            if st < 0:
                return
            ranks = v.rank[k]
            local = v.lines[ranks[0]] if v.lines else None
            if route and v.has(route[0]) and local is not route[0]:
                z, snap = route
                C['untouched transfers'] += 1
            else:
                z, snap = local, self.saved[v, local]
                C['routed overrides'] += bool(route and route[0] is local)
            bag = at(snap, h)
            if verify:
                pts = self.labels[v.start:v.end]
                exp = max(pts, key=lambda y: y.key(p, q))
                assert z is exp
                ties = [y for y in pts if value(y, h) == value(exp, h)]
                assert bag.size == len(ties) and set(labels(bag.raw)) == set(ties)
                assert set(labels(snap[0].raw)) == {y for y in ties if y.x == z.x}
                C['exact face checks'] += 1
            if st > 0:
                parts.append((v, z, snap[0], bag))
            else:
                for i, child in enumerate(v.children, 1):
                    j = 2*ranks[i]
                    if j < len(child.aug) and child.aug[j] <= h:
                        j += 1
                    walk(child, j, (z, snap))

        walk(self.root, bisect_right(self.root.aug, h))
        return parts

    def query(self, a, b, h, verify=False):
        parts = self.cover(a, b, h, verify)
        p, q = h.as_integer_ratio()
        z = max((t[1] for t in parts), key=lambda y: y.key(p, q))
        same = allties = None
        for v, u, B, D in parts:
            if value(u, h) == value(z, h):
                allties = combine(allties, D)
                if u.x == z.x:
                    same = combine(same, B)
        return z, same, allties


def prefix_tree(Y, sign):
    n = len(Y)-1

    def node(a, b):
        if a > n:
            return None
        if b == a+1:
            return Node(Line(a, b, a if sign > 0 else n-a, sign*Y[a]))
        m = (a+b)//2
        return merge(node(a, m), node(m, b))

    return Tagged(node(0, 1 << n.bit_length()), n)


def cross_lists(Y, splits):
    n = len(Y)-1
    D, by_size, hull, result = Payload(), [[] for i in range(n+1)], {}, {}
    for a, b in splits:
        by_size[b-a].append((a, b))
    for i in range(n):
        x, y = Line(i, i+1, n-i, -Y[i]), Line(i+1, i+2, i+1, Y[i+1])
        D.bags[x], D.bags[y] = Bag(x), Bag(y)
        hull[i, i+1] = Cell(-1, x, x), Cell(-1, y, y)

    for layer in by_size:
        for a, b in layer:
            t, h = splits[a, b]
            L, R = hull.pop((a, t)), hull.pop((t, b))
            low, high = at(D.snap(L[0].last), h), at(D.snap(R[1].last), h)
            result[a, b] = low, high
            D.join(R[0], L[0], lambda z: None)
            D.join(L[1], R[1], lambda z: None)
            hull[a, b] = Cell(-1, R[0].first, L[0].last), Cell(-1, L[1].first, R[1].last)
    return result
