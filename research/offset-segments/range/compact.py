"""Exact reference for range maximum-sum segments under uniform subtraction.

Use RangeIndex(a).query(left, right, price) -> (value, start, end), with
half-open, zero-based intervals. Supply integers or fractions.Fraction.
No source catalog or table of real breakpoints survives construction.
Audit mode checks the representation against the transient uncompressed lists.
"""
# SPDX-License-Identifier: Apache-2.0
from bisect import bisect_right
from fractions import Fraction
from heapq import merge
from itertools import accumulate

from bits import Bits, Layout, Ragged, differences

P, S, U, LEFT, RIGHT = range(5)
NEG_INF = (False, 0)  # real keys are (True, Fraction)


def _densities(y):
    """Maximum incoming slopes at each internal abscissa."""
    hull = [0]
    for k in range(1, len(y)-1):
        while len(hull) >= 2:
            i, j = hull[-2:]
            if (y[j]-y[i])*(k-j) < (y[k]-y[j])*(j-i):
                break
            hull.pop()
        j = hull[-1]
        yield Fraction(y[k]-y[j], k-j)
        hull.append(k)


def _candidates(pref, l, r):
    """Emit the leaves and internal intervals of the min-Cartesian tree."""
    for i in range(l, r):
        yield (i, i+1)
    y = pref[l:r+1]
    incoming = _densities(y)
    outgoing = list(_densities([-t for t in reversed(y)]))[::-1]
    pending = []
    for j, (a, b) in enumerate(zip(incoming, outgoing), l+1):
        weight = min(a, b)
        start = j-1
        while pending and pending[-1][0] > weight:
            _, start = pending.pop()
            yield (start, j)
        pending.append((weight, start))
    while pending:
        yield (pending.pop()[1], r)


def _intersection(pref, a, b):
    i, j = a
    s, t = b
    return True, Fraction(pref[j]-pref[i]-pref[t]+pref[s], j-i-t+s)


def _catalog(pref, m, intervals):
    best = [None]*(m+1)
    for i, j in intervals:
        k = j-i
        pair = (pref[j]-pref[i], -i)
        if best[k] is None or pair > best[k]:
            best[k] = pair
    answer = []
    for k in range(m, 0, -1):
        if best[k] is not None:
            i = -best[k][1]
            new = (i, i+k)
            while answer:
                price = _intersection(pref, answer[-1][1], new)
                if price > answer[-1][0]:
                    break
                answer.pop()
            answer.append((price if answer else NEG_INF, new))
    return answer


def _local(pref, l, r):
    m = r-l
    return [_catalog(pref, m, ((l, i) for i in range(l+1, r+1))),
            _catalog(pref, m, ((i, r) for i in range(l, r))),
            _catalog(pref, m, _candidates(pref, l, r))]


def _depth(v, w):
    return w.bit_length()-v.bit_length()


def _fields(layout, v, m, augmented):
    """Pack origin path and source slot. See the directory lemma.

    An augmented item is (price, owner, local type, local ordinal, slot).
    Slot = the item's position in the augmented list at its owner.
    """
    t = len(augmented)
    limit = (m.bit_length()-1)//2
    # Allocate all shallow addresses; no dictionary or pointer per item.
    counts = [None, None]
    highs = [None, None]
    for d in range(1, limit+1):
        nblocks = 1+((t-1) >> (2*d))
        for _ in range(1 << d):
            counts.append([0]*nblocks)
            highs.append([])
    fields = []
    for p, (_, w, _, _, slot) in enumerate(augmented):
        d = _depth(v, w)
        path = w-(v << d)
        if d == 0:
            assert p == slot
            fields.append((0, 0))
            continue
        if d <= limit:
            address = (1 << d)+path
            b = p >> (2*d)
            k = counts[address][b]
            counts[address][b] += 1
            highs[address].append(slot >> d)
            low = (k << d) | (slot & ((1 << d)-1))
        else:
            low = slot
        assert 0 <= low < 1 << (3*d)
        fields.append(((path << (3*d)) | low, 4*d))

    def entries(group):
        for size in group:
            yield 1
            for _ in range(size):
                yield 0

    directory = [None, None]
    for i in range(2, len(counts)):
        directory.append((Bits(layout, entries(counts[i])),
                          differences(layout, highs[i])))
    return Ragged(layout, fields), directory


class _Node:
    def __init__(self, layout, n, v, l, r, local, augmented):
        self.v = v
        self.l = l
        self.r = r
        m = r-l
        self.lengths = []
        for cat in local:
            mask = bytearray(m)
            for _, (i, j) in cat:
                mask[m-j+i] = 1
            self.lengths.append(Bits(layout, mask))
        paths = []
        cross = bytearray(m)
        starts = []
        for _, (i, j) in local[U]:
            shift = ((n+i) ^ (n+j-1)).bit_length()
            w = (n+i) >> shift
            d = _depth(v, w)
            paths.append((w-(v << d), d))
            if m > 1 and w == v:
                cross[m-j+i] = 1
                starts.append(i-l)
        self.paths = Ragged(layout, paths)
        self.cross = Bits(layout, cross)
        self.starts = differences(layout, starts)

        self.size = len(augmented)
        source = [kind if w == v else LEFT + ((w >> (_depth(v, w)-1)) & 1)
                  for _, w, kind, _, _ in augmented]
        self.masks = [Bits(layout, (s == k for s in source)) for k in range(5)]
        self.origins, self.directory = _fields(layout, v, m, augmented)
        self.promoted = None

    def sample(self, layout, augmented):
        mask = bytearray(self.size)
        items = []
        for i in range(0, self.size-1, 2):
            a, b = augmented[i:i+2]
            j = i + int(b[1].bit_length() < a[1].bit_length())
            mask[j] = 1
            items.append(augmented[j])
        self.promoted = Bits(layout, mask)
        return items

    def owner(self, p):
        value, width = self.origins.get(p)
        d = width//4
        if not d:
            return self.v, p
        path = value >> (3*d)
        w = (self.v << d) | path
        address = (1 << d)+path
        if address < len(self.directory):
            counts, high = self.directory[address]
            b = p >> (2*d)
            k = counts.select(b)-b + ((value >> d) & ((1 << (2*d))-1))
            j = ((high.select(k)-k) << d) | (value & ((1 << d)-1))
        else:
            j = value & ((1 << (3*d))-1)
        return w, j

    def interval(self, nodes, kind, i):
        length = self.r-self.l-self.lengths[kind].select(i)
        if kind == P:
            return self.l, self.l+length
        if kind == S:
            return self.r-length, self.r
        path, d = self.paths.get(i)
        w = nodes[(self.v << d) | path]
        if w.r-w.l == 1:
            return w.l, w.r
        pos = w.r-w.l-length
        k = w.cross.rank(pos)
        start = w.l+w.starts.select(k)-k
        return start, start+length

    def locate(self, j):
        for kind in (P, S, U):
            if self.masks[kind].bit(j):
                return kind, self.masks[kind].rank(j)
        raise AssertionError("not a local slot")


class RangeIndex:
    def __init__(self, a, audit=None):
        """Set audit={} to check keys, slots, intervals, tails and bridges."""
        self.n = len(a)
        if not self.n:
            raise ValueError("the input must be nonempty")
        n = 1 << (self.n-1).bit_length()
        layout = Layout(n)
        self.pref = list(accumulate(list(a)+[0]*(n-self.n), initial=0))
        self.nodes = [None]*(2*n)
        level = n
        prev = []
        while level:
            m = n//level
            now = []
            for t in range(level):
                v = level+t
                l = t*m
                local = _local(self.pref, l, l+m)
                streams = [[(key, v, kind, i, -1) for i, (key, _) in enumerate(cat)]
                           for kind, cat in enumerate(local)]
                children = prev[2*t:2*t+2]
                for h, items in enumerate(children):
                    child = self.nodes[2*v+h]
                    streams.append(child.sample(layout, items))
                aug = [(key, w, kind, i, p if w == v else slot)
                       for p, (key, w, kind, i, slot) in enumerate(merge(*streams))]
                self.nodes[v] = _Node(layout, n, v, l, l+m, local, aug)
                if audit is not None:
                    self._audit(audit, v, m, local, aug, children)
                now.append(aug)
            prev = now
            level //= 2

    def _key(self, v, p):
        w, j = self.nodes[v].owner(p)
        node = self.nodes[w]
        kind, i = node.locate(j)
        if i == 0:
            return NEG_INF
        return _intersection(self.pref, node.interval(self.nodes, kind, i-1),
                             node.interval(self.nodes, kind, i))

    def _descend(self, v, count, h, key):
        # count = number of entries through the predecessor, including ties.
        promoted = self.nodes[v].masks[LEFT+h].rank(count)
        u = 2*v+h
        child = self.nodes[u]
        k = child.promoted.select(promoted-1)+1 if promoted else 0
        for _ in range(2):
            if k == child.size or self._key(u, k) > key:
                break
            k += 1
        return k

    def _audit(self, stats, v, m, local, aug, children):
        node = self.nodes[v]

        def add(key, delta=1):
            stats[key] = stats.get(key, 0)+delta

        for kind, cat in enumerate(local):
            for i, (_, pair) in enumerate(cat):
                assert node.interval(self.nodes, kind, i) == pair
                add("intervals")
        depths = [0]*m.bit_length()
        for p, (key, w, kind, i, slot) in enumerate(aug):
            assert node.owner(p) == (w, slot)
            assert self.nodes[w].locate(slot) == (kind, i)
            assert self._key(v, p) == key
            d = _depth(v, w)
            depths[d] += 1
            if d:
                add("shallow" if 2*d < m.bit_length() else "deep")
            add("keys")
        total = 0
        for d in reversed(range(m.bit_length())):
            total += depths[d]
            assert total << d <= 6*m
            add("tail_checks")
        prices = [item[0] for item in aug]
        for h, raw in enumerate(children):
            targets = [item[0] for item in raw]
            # Test every boundary and the after-all-duplicates convention.
            for x in merge(prices, targets):
                expect = bisect_right(targets, x)
                assert self._descend(v, bisect_right(prices, x), h, x) == expect
                add("bridge_checks")

    def query(self, l, r, price):
        """Return (adjusted score, earliest start, end) at shortest length."""
        if not 0 <= l < r <= self.n:
            raise ValueError("expected 0 <= l < r <= n")
        key = (True, price)
        lo, hi = 0, self.nodes[1].size
        while lo < hi:
            mid = (lo+hi)//2
            if self._key(1, mid) <= key:
                lo = mid+1
            else:
                hi = mid

        def value(t):
            i, j = t
            return self.pref[j]-self.pref[i]-(j-i)*price

        def order(t):
            return value(t), t[0]-t[1], -t[0]

        def visit(v, k):
            node = self.nodes[v]
            if l <= node.l and node.r <= r:
                return tuple(node.interval(self.nodes, h, node.masks[h].rank(k)-1)
                             for h in (P, S, U))
            mid = (node.l+node.r)//2
            if l < mid:
                a = visit(2*v, self._descend(v, k, 0, key))
                if r <= mid:
                    return a
            b = visit(2*v+1, self._descend(v, k, 1, key))
            if l >= mid:
                return b
            return (max(a[P], (a[P][0], b[P][1]), key=order),
                    max(b[S], (a[S][0], b[S][1]), key=order),
                    max(a[U], b[U], (a[S][0], b[P][1]), key=order))

        answer = visit(1, lo)[U]
        return value(answer), *answer
