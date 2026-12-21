"""Destructive length tries and changed-winner fractional cascading.

Shared module for linear_range.py. Arithmetic here is exact integer/rational;
see Section 7 of the working manuscript for the abstract cost model.
"""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q

C = Counter()


class Line:
    __slots__ = ('a', 'b', 'x', 'y', 'prev', 'next', 'ord')

    def __init__(self, a, b, x, y):
        self.a, self.b, self.x, self.y = a, b, x, y
        self.prev = self.next = self.ord = None

    @property
    def tie(self):
        return self.y, -self.a

    def key(self, p, q):
        return q*self.y-p*self.x, -self.x, -self.a


class Node:
    """A binary merge. kind C = nested; P = physical union; leaf = one label."""
    def __init__(self, line=None, children=(), kind='P', weight=0):
        self.line, self.children = line, children
        self.kind, self.weight, self.convert = kind, weight, 0
        self.bare = []
        if children:
            l, r = children
            self.a, self.b = min(l.a, r.a), max(l.b, r.b)
            self.u, self.v = max(l.u, r.u), min(l.v, r.v)
        else:
            self.a = self.u = line.a
            self.b = self.v = line.b

    def has(self, z):
        return self.start <= z.ord < self.end

    def visit(self, a, b):
        if a <= self.a and self.b <= b:
            return 1
        if not self.children:
            return -1
        if self.kind == 'C':
            return 0 if a <= self.u and self.v <= b else -1
        return -1 if self.b <= a or b <= self.a else 0


def merge(l, r, kind='P', weight=0):
    if l is None or r is None:
        return l or r
    return Node(children=(l, r), kind=kind, weight=weight)


class Cell:
    """Either a bare list (height -1), or a materialized dyadic trie cell."""
    __slots__ = ('height', 'lo', 'hi', 'first', 'last')

    def __init__(self, h, first, last, lo=None, hi=None):
        self.height, self.lo, self.hi = h, lo, hi
        self.first, self.last = first, last
        if h >= 0:
            C['trie cells'] += 1

    def expose(self, mid):
        """Propagate any ancestor clipping and detach child lists."""
        f, t = self.first, self.last
        assert f.prev is None and t.next is None
        l, r = self.lo, self.hi
        if t.x < mid:
            C['discarded stale halves'] += bool(r)
            l.first, l.last = f, t
            return l, None
        if mid <= f.x:
            C['discarded stale halves'] += bool(l)
            r.first, r.last = f, t
            return None, r
        assert l.last.next is r.first and r.first.prev is l.last
        C['lazy two-sided exposures'] += 1
        l.first, r.last = f, t
        l.last.next = r.first.prev = None
        return l, r


def bad(u, v, w):
    return (w.y-v.y)*(v.x-u.x) >= (v.y-u.y)*(w.x-v.x)


def stitch(l, r, note):
    if not l or not r:
        return
    assert l.last.x < r.first.x
    assert l.last.next is None and r.first.prev is None
    while True:
        u, v = l.last, r.first
        if u.prev and bad(u.prev, u, v):
            l.last = u.prev
            l.last.next = u.prev = None
            note(u)
        elif v.next and bad(u, v, v.next):
            r.first = v.next
            r.first.prev = v.next = None
            note(v)
        else:
            break
        C['popped'] += 1
    note(u)
    note(v)
    u.next, v.prev = v, u


def trie(chain, h):
    """Single increasing scan, visiting only populated cells and missing children."""
    x = chain.first

    def visit(base, level):
        nonlocal x
        if x is None or x.x >= base+(1 << level):
            return None
        if not level:
            assert x.x == base
            res = Cell(0, x, x)
            x = x.next
            return res
        l = visit(base, level-1)
        r = visit(base+(1 << (level-1)), level-1)
        return Cell(level, (l or r).first, (r or l).last, l, r)

    result = visit(0, h)
    assert x is None
    return result


def pad(c, h):
    assert 0 <= c.height <= h
    while c.height < h:
        c = Cell(c.height+1, c.first, c.last, c)
    return c


def overlay(l, r, base, note):
    if not l or not r:
        return l or r
    h = l.height
    assert r.height == h
    C['consumed collisions'] += 1
    if not h:
        x, y = l.first, r.first
        assert x.x == y.x == base
        note(x)
        note(y)
        C['parallel collisions'] += 1
        return l if x.tie > y.tie else r
    mid = base+(1 << (h-1))
    lu, lv = l.expose(mid)
    ru, rv = r.expose(mid)
    a = overlay(lu, ru, base, note)
    b = overlay(lv, rv, mid, note)
    stitch(a, b, note)
    l.lo, l.hi = a, b
    l.first, l.last = (a or b).first, (b or a).last
    return l


def envelope(points):
    """Input sorted by bounded abscissa; duplicate touches are allowed."""
    unique, h = [], []
    for z in points:
        if unique and z.x == unique[-1].x:
            if z.tie > unique[-1].tie:
                unique[-1] = z
        else:
            assert not unique or unique[-1].x < z.x
            unique.append(z)
    for z in unique:
        while len(h) > 1 and bad(h[-2], h[-1], z):
            h.pop()
        h.append(z)
    return h[::-1]


def augment(v):
    for child in v.children:
        augment(child)
    v.lines = envelope(v.bare)
    keys = [Q(a.y-b.y, a.x-b.x) for a, b in zip(v.lines, v.lines[1:])]
    assert all(x < y for x, y in zip(keys, keys[1:]))
    streams = [keys]+[c.aug[1::2] for c in v.children]
    ranks = [0]*len(streams)
    v.rank, v.aug = [tuple(ranks)], []
    while True:
        best = None
        for j, s in enumerate(streams):
            if ranks[j] < len(s) and (best is None or s[ranks[j]] < best):
                best, use = s[ranks[j]], j
        if best is None:
            break
        v.aug.append(best)
        ranks[use] += 1
        v.rank.append(tuple(ranks))
    C['exception or root keys'] += len(keys)
    C['augmented keys'] += len(v.aug)


class Cascade:
    def __init__(self, root, n, verify=False):
        self.root, self.labels, self.verify = root, [], verify
        self.bucket = [[] for _ in range(n+1)]
        self.assign(root)
        h = self.build(root)
        t = h.first
        while t:
            root.bare.append(t)
            t = t.next
        # Stable first counting pass by x, second by destination edge.
        for s in self.bucket:
            for c, z in s:
                c.bare.append(z)
        augment(root)

    def assign(self, v):
        v.start = len(self.labels)
        if v.children:
            for c in v.children:
                self.assign(c)
        else:
            v.line.ord = v.start
            self.labels.append(v.line)
        v.end = len(self.labels)
        C['merge nodes'] += 1

    def build(self, v):
        if not v.children:
            h = Cell(-1, v.line, v.line)
        else:
            left, right = v.children
            a, b = self.build(left), self.build(right)

            def note(z):
                c = left if left.has(z) else right
                assert c.has(z)
                self.bucket[z.x].append((c, z))
                C['touched records'] += 1

            if v.weight:
                ht = v.weight.bit_length()
                h = overlay(pad(a, ht), pad(b, ht), 0, note)
            else:
                if a.first.x > b.first.x:
                    a, b = b, a
                stitch(a, b, note)
                h = Cell(-1, a.first, b.last)
        if v.convert:
            assert h.height == -1
            h = trie(h, v.convert.bit_length())
        return h

    def query(self, l, r, price):
        p, q = price.as_integer_ratio()
        best, count = None, 0

        def key(z):
            return z.key(p, q)

        def visit(v, k, inherited):
            nonlocal best, count
            count += 1
            t = v.visit(l, r)
            if t < 0:
                return
            ranks = v.rank[k]
            if inherited is not None and v.has(inherited):
                z = inherited
                C['routed winners'] += 1
            else:
                z = v.lines[ranks[0]]
                C['exception recoveries'] += inherited is not None
            if self.verify:
                assert max(self.labels[v.start:v.end], key=key) is z
                assert k == bisect_right(v.aug, price)
            if t > 0:
                if best is None or key(z) > key(best):
                    best = z
                return
            for i, c in enumerate(v.children, 1):
                j = ranks[i]*2
                if j < len(c.aug) and c.aug[j] <= price:
                    j += 1
                visit(c, j, z)

        visit(self.root, bisect_right(self.root.aug, price), None)
        C['cascades'] += 1
        C['query visits'] += count
        assert best is not None
        return best
