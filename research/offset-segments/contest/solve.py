#!/usr/bin/env python3
"""KOI 2025: Sequence and Queries 46. Standalone Python 3.8+."""
# SPDX-License-Identifier: Apache-2.0
import sys
from bisect import bisect_right
from itertools import accumulate, chain, islice


def buckets(p, single):
    n = len(p) - 1
    best = [None] * (n + 1)
    best[1] = single
    link = [0] * (n + 1)
    # A block of raw sum s and length k becomes positive for integer
    # additive shifts X > floor(-s/k). No floating-point predicates.
    inf = 1_000_000_001
    price = [inf] * (n + 1)
    for j in range(1, n):
        i = j - 1
        z = p[j]
        t = p[i] - z
        while price[i] <= t:
            i = link[i]
            t = (p[i] - z) // (j - i)
        link[j] = i
        price[j] = t

    # Reuse the consumed positions for the right-to-left density stack.
    # An edge is open exactly when X exceeds both directional prices.
    edges, weights = [n], [inf]
    for j in range(n - 1, 0, -1):
        i = j + 1
        z = p[j]
        t = z - p[i]
        while price[i] <= t:
            i = link[i]
            t = (z - p[i]) // (i - j)
        w = price[j] if price[j] > t else t
        link[j] = i
        price[j] = t
        while weights[-1] <= w:
            weights.pop()
            edges.pop()
            k = edges[-1]
            width = k - j
            raw = p[k] - z
            if best[width] is None or raw > best[width]:
                best[width] = raw
        edges.append(j)
        weights.append(w)
    # All unfinished nodes start at zero.
    for k in edges[:-1]:
        if best[k] is None or p[k] > best[k]:
            best[k] = p[k]
    return best


def index(a):
    best = buckets(list(accumulate(a, initial=0)), max(a))
    width, starts = [1], [-(1 << 60)]
    for k in range(2, len(best)):
        y = best[k]
        if y is None:
            continue
        i = width[-1]
        x = (best[i] - y) // (k - i) + 1
        while x <= starts[-1]:
            starts.pop()
            width.pop()
            i = width[-1]
            x = (best[i] - y) // (k - i) + 1
        width.append(k)
        starts.append(x)
    return starts, width, best


def main():
    data = map(int, chain.from_iterable(map(bytes.split, sys.stdin.buffer)))
    n, q = next(data), next(data)
    starts, width, best = index(list(islice(data, n)))
    out = sys.stdout.write
    find = bisect_right
    # Build a linear-size coarse directory, then bisect only the relevant slice.
    bits = (2_000_000_000 // max(1, len(starts) // 16)).bit_length()
    directory = []
    i = 0
    for bound in range(-1_000_000_000, 1_000_000_001+(1 << bits), 1 << bits):
        while i < len(starts) and starts[i] < bound:
            i += 1
        directory.append(i)
    lines = []
    for x in islice(data, q):
        b = (x + 1_000_000_000) >> bits
        k = width[find(starts, x, directory[b], directory[b+1]) - 1]
        lines.append(str(best[k] + x*k))
        if len(lines) == 8192:
            out("\n".join(lines) + "\n")
            lines.clear()
    if lines:
        out("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
