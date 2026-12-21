"""Linear-arithmetic offset maximum-sum catalogs; nonempty, 0-based [i,j).

Use integer, Fraction or exact ordered field inputs, not binary floats.
Break score ties by shortest length, then earliest start.
"""
from fractions import Fraction
from itertools import accumulate, groupby


def ratio(a, b):
    return Fraction(a, b) if isinstance(a, int) else a/b


def incoming(values):
    """Greatest nonempty mean ending at each successive position."""
    p = list(accumulate(values, initial=0))
    h = [0]
    for j in range(1, len(p)):
        while len(h) >= 2:
            a, b = h[-2:]
            if (p[b]-p[a])*(j-b) < (p[j]-p[b])*(b-a):
                break
            h.pop()
        i = h[-1]
        yield ratio(p[j]-p[i], j-i)
        h.append(j)


def cuts(values):
    """Edge at index j separates elements j and j+1."""
    left = list(incoming(values))
    right = list(incoming(reversed(values)))
    return [min(left[i], right[-2-i]) for i in range(len(values)-1)]


def nodes(edges):
    """All leaves and internal intervals of one min-Cartesian tree."""
    n = len(edges)+1
    for i in range(n):
        yield i, i+1
    stack = []
    for j, key in enumerate(edges, 1):
        left = j-1
        while stack and stack[-1][0] > key:
            _, left = stack.pop()
            yield left, j
        stack.append((key, left))
    while stack:
        _, left = stack.pop()
        yield left, n


def length(pair):
    return pair[1]-pair[0]


def envelope(p, intervals, *, nonnegative=True):
    """p is the prefix sum vector; intervals are ordered longest first."""
    def value(ij):
        i,j = ij
        return p[j]-p[i], -i
    h = []
    for size, group in groupby(intervals, length):
        i, j = max(group, key=value)
        while h:
            a, u, v = h[-1]
            price = ratio((p[v]-p[u]) - (p[j]-p[i]), (v-u)-size)
            if a is None or price > a:
                break
            h.pop()
        h.append((price if h else None, i, j))
    if nonnegative:
        start = 0
        while start+1 < len(h) and h[start+1][0] <= 0:
            start += 1
        h = h[start:]
        h[0] = 0, *h[0][1:]
    return h


def catalog(values, *, nonnegative=True):
    """Return activation, start and stop triples, ordered by offset.

    For unrestricted offsets, the first activation None means minus infinity.
    """
    n = len(values)
    if not n:
        raise ValueError("nonempty input required")
    p = list(accumulate(values, initial=0))
    best = [None]*(n+1)
    for i,j in nodes(cuts(values)):
        d = j-i
        t = best[d]
        if t is None or (p[j]-p[i], -i) > (p[t+d]-p[t], -t):
            best[d] = i
    ordered = ((best[d], best[d]+d) for d in range(n,0,-1) if best[d] is not None)
    return envelope(p, ordered, nonnegative=nonnegative)


def query(rows, price):
    """Return [start,stop) for an offset in the catalog's domain."""
    lo, hi = 0, len(rows)
    if rows[0][0] is not None and price < rows[0][0]:
        raise ValueError("offset outside catalog domain")
    while lo+1 < hi:
        mid = (lo+hi)//2
        if rows[mid][0] <= price:
            lo = mid
        else:
            hi = mid
    return rows[lo][1:]
