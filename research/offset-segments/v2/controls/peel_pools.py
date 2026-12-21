"""Count fresh right-to-left pooled histories in forced peel steps; no speed claim."""


def reverse_adjacent(a):
    """Stack with first block at end. Merge on strict violation, storing seam and ends."""
    stack = []
    merges = set()
    for i in reversed(range(len(a))):
        stop, mass = i+1, a[i]
        while stack:
            j, k, right = stack[-1]
            assert j == stop
            if mass*(k-j) >= right*(j-i):
                break
            merges.add((i, j, k))
            mass += right
            stop = k
            stack.pop()
        stack.append((i, stop, mass))
    return merges


def forced(a):
    """Slow exact extremum of all proper end means; singleton ties disallowed here."""
    s = sum(a)
    t = 0
    best = None
    for i in range(1, len(a)):
        t += a[i-1]
        for x, y, side in [(t, i, 'L'), (s-t, len(a)-i, 'R')]:
            if best is None or x*best[1] < best[0]*y:
                best = x, y, i, side
                tie = False
            elif x*best[1] == best[0]*y:
                tie = True
    assert not tie
    return best[2:]


def trial(m, q):
    a = [0]*m
    for j in range(1, q+2):
        v = j*j+j-1
        a.extend((v, -v-1))
    a.pop()
    changes = 0
    forced_pool = set()
    for j in reversed(range(1, q+1)):
        b = m+2*j
        assert forced(a[:b+1]) == (b, 'L')
        assert forced(a[:b]) == (b-1, 'R')
        old, new = reverse_adjacent(a[:b+1]), reverse_adjacent(a[:b])
        fresh = {(u, u+1, b-1) for u in range(m)}
        assert fresh <= new - old
        assert not (forced_pool & fresh)
        forced_pool.update(fresh)
        changes += len(new-old)
    assert len(forced_pool) == m*q
    return m*q, changes


if __name__ == '__main__':
    for m, q in [(1,1), (1,8), (8,1), (10,10), (64,64), (128,128), (384,384)]:
        print(m, q, *trial(m,q))
