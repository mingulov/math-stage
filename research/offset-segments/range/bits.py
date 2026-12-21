"""Bit-packed vector model for the range index (Python integers, in memory).

The payload and the small directories are explicitly packed. A Python object
or list is NOT a machine word: this models access and layout, not physical RSS.
All ranks count ones strictly before the argument; select is zero-based.
"""
# SPDX-License-Identifier: Apache-2.0


class Layout:
    """One shared table. A word can hold all positions plus fixed factors."""
    def __init__(self, n, block=None):
        self.word = 8 * (n.bit_length()+2)
        self.b = b = block or max(2, (n.bit_length()-1)//4)
        self.c = b.bit_length()                 # ceil(log2(b+1))
        self.small = (b*b).bit_length()
        self.lookup = [tuple(i for i in range(b) if z >> i & 1)
                       for z in range(1 << b)]


class Tape:
    """Little-endian word stream. Reads are zero-padded at the end."""
    def __init__(self, layout):
        self.w = layout.word
        self.words = []
        self.end = 0

    def append(self, value, width):
        assert 0 <= value < 1 << width
        while width:
            offset = self.end % self.w
            if not offset:
                self.words.append(0)
            k = min(width, self.w-offset)
            self.words[-1] |= (value & ((1 << k)-1)) << offset
            value >>= k
            self.end += k
            width -= k

    def take(self, pos, width):
        ans = done = 0
        while done < width and pos < self.end:
            word, offset = divmod(pos, self.w)
            k = min(width-done, self.w-offset)
            ans |= ((self.words[word] >> offset) & ((1 << k)-1)) << done
            pos += k
            done += k
        return ans


class Bits:
    """Rank by short bit blocks; select by long and short groups of ones."""
    def __init__(self, layout, values):
        self.layout = layout
        self.raw = Tape(layout)
        self.prefix = []
        self.groups = []
        self.aux = Tape(layout)
        self.ones = 0
        positions = []
        b = layout.b
        for i, bit in enumerate(values):
            if i % b == 0:
                self.prefix.append(self.ones)
            self.raw.append(int(bool(bit)), 1)
            if bit:
                self.ones += 1
                positions.append(i)
                if len(positions) == b:
                    self._group(positions)
                    positions = []
        if positions:
            self._group(positions)
        if self.raw.end % b == 0:
            self.prefix.append(self.ones)

    def _group(self, positions):
        b, c, f = self.layout.b, self.layout.c, self.layout.small
        start = positions[0]
        if positions[-1]-start+1 > b*b:
            self.groups.append((start, self.aux.end, None))
            for x in positions:
                self.aux.append(x, self.layout.word)
            return
        meta = Tape(self.layout)
        base = self.aux.end
        self.groups.append((start, base, meta))
        for i in range(0, len(positions), c):
            p = positions[i:i+c]
            meta.append(p[0]-start, f)
            if p[-1]-p[0]+1 > b:
                # The pointer counts entries within this group, not bits.
                meta.append((self.aux.end-base)//f+1, f)
                for x in p:
                    self.aux.append(x-start, f)
            else:
                meta.append(0, f)

    def bit(self, i):
        return self.raw.take(i, 1)

    def rank(self, i):
        b = self.layout.b
        j, k = divmod(i, b)
        return self.prefix[j] + len(self.layout.lookup[self.raw.take(j*b, k)])

    def select(self, i):
        b, c, f = self.layout.b, self.layout.c, self.layout.small
        group, within = divmod(i, b)
        start, base, meta = self.groups[group]
        if meta is None:
            w = self.layout.word
            return self.aux.take(base+within*w, w)
        j, k = divmod(within, c)
        first = start + meta.take(2*j*f, f)
        pointer = meta.take((2*j+1)*f, f)
        if pointer:
            return start + self.aux.take(base+(pointer-1+k)*f, f)
        return first + self.layout.lookup[self.raw.take(first, b)][k]


class Ragged:
    """Variable-width fields. One delimiter per field plus an end marker."""
    def __init__(self, layout, fields):
        self.raw = Tape(layout)

        def delimiters():
            for value, width in fields:
                self.raw.append(value, width)
                yield 1
                for _ in range(width):
                    yield 0
            yield 1

        self.bounds = Bits(layout, delimiters())

    def get(self, i):
        pos = self.bounds.select(i)-i
        width = self.bounds.select(i+1)-(i+1)-pos
        return self.raw.take(pos, width), width


def differences(layout, xs):
    """For nondecreasing x[i], return B with B.select(i)-i = x[i]."""
    def stream():
        prev = 0
        for x in xs:
            assert x >= prev
            for _ in range(x-prev):
                yield 0
            yield 1
            prev = x

    return Bits(layout, stream())
