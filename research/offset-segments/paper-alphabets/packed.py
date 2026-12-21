#!/usr/bin/env python3
"""Bit layout control. Python bigint shifts are not constant-time RAM primitives."""
# SPDX-License-Identifier: Apache-2.0
from collections import Counter
from fractions import Fraction as F
from itertools import product
from check import Tree, Q2, q2, key, width, need, all_prices, enumerate_lines, assemble


class Image:
    """A fixed-size slot per retained block; real numbers live in the known alphabet only."""
    def __init__(self, letters, alphabet, b=None):
        n = len(letters)
        self.n, self.alphabet = n, tuple(alphabet)
        self.s = s = len(alphabet)
        N = self.N = 1 << (n-1).bit_length()
        self.b = b or 1 << (max(1,n.bit_length()-1).bit_length()-1)
        need(self.b <= N and self.b & (self.b-1) == 0)
        # Conceptual word padding is not stored. Pack n raw symbol IDs in base s.
        h = 1
        while s**(2*(h+1)) <= n:
            h += 1
        self.h, self.hw = h, (s**h-1).bit_length()
        self.bits = 0
        ids = [self.alphabet.index(x) for x in letters]
        for j in range(0,n,h):
            chunk = sum(s**u*t for u,t in enumerate(ids[j:j+h]))
            self.put((j//h)*self.hw, self.hw, chunk)
        off = self.word_bits = ((n+h-1)//h)*self.hw
        self.levels = {}
        m, A = self.b, 0
        while m <= N:
            L = 1 << ((m.bit_length()-1+s)//(s+1))
            K = min(m, (L+1)**s+2*L+2*((m+L-1)//L))
            A = 3*K+A
            w,r = m.bit_length(),(6*m).bit_length()
            # whole counts, used augmented positions, K(max) lines for each of 3 kinds,
            # A(max) augmented records: divisor, signed counts biased by m, five ranks.
            row = w+s*(w+1)+5*r
            stride = s*w+r+3*K*(s+2)*w+A*row
            self.levels[m] = off, stride, w,r,K,A,row
            off += (N//m)*stride
            m *= 2
        self.allocated_bits = off
        padded = list(letters)+[self.alphabet[0]]*(N-n)
        root = Tree(padded,0,N)
        # Explicit transient counts for the encoder; none survive the constructor.
        def counts(x):
            return tuple(padded[x[0]:x[1]].count(y) for y in self.alphabet)
        def record_key(u,v):
            d = width(u)-width(v)
            need(d > 0)
            dcount = tuple(a-b for a,b in zip(counts(u),counts(v)))
            return (u[2]-v[2])/d, d, dcount

        def encode(node):
            a,b = node.a,node.b
            m = b-a
            off,_,w,r,K,A,row = self.levels[m]
            base = self.base(a,m)
            for i,t in enumerate(counts(node.whole)):
                self.put(base+i*w,w,t)
            end = base+s*w+r
            streams = []
            for j,(ls,ks) in enumerate(node.cats):
                need(len(ls) <= K)
                for k,x in enumerate(ls):
                    dest = end+(j*K+k)*(s+2)*w
                    for i,t in enumerate((x[0]-a,x[1]-a,*counts(x))):
                        self.put(dest+i*w,w,t)
                streams.append([record_key(x,y) for x,y in zip(ls,ls[1:])])
            end += 3*K*(s+2)*w
            if m > self.b:
                streams.extend(encode(c)[1::2] for c in node.kids)
            # Purely for verification: sorting reference tuples and scanning counts.
            merged = sorted(((u,i) for i,ls in enumerate(streams) for u in ls),
                            key=lambda p:(p[0][0],p[1]))
            need(len(merged) <= A)
            self.put(base+s*w,r,len(merged))
            rank = [0]*5
            for k,((_,d,v),j) in enumerate(merged):
                rank[j] += 1
                pos = end+k*row
                self.put(pos,w,d)
                pos += w
                for c in v:
                    self.put(pos,w+1,c+m)
                    pos += w+1
                for t in rank:
                    self.put(pos,r,t)
                    pos += r
            return [u for u,_ in merged]
        encode(root)
        need(self.bits.bit_length() <= self.allocated_bits)

    def put(self,pos,w,v):
        need(0 <= v < (1 << w))
        self.bits |= v << pos

    def get(self,pos,w):
        return (self.bits >> pos) & ((1 << w)-1)

    def base(self,a,m):
        off,stride,*_ = self.levels[m]
        return off+(a//m)*stride

    def dot(self,vals):
        return sum((y*c for y,c in zip(self.alphabet,vals)),self.alphabet[0]*0)

    def symbol(self,i):
        need(0 <= i < self.n)
        j,u = divmod(i,self.h)
        return self.alphabet[(self.get(j*self.hw,self.hw)//self.s**u)%self.s]

    def query(self,l,h,t):
        need(0 <= l < h <= self.n)
        s = self.s

        def header(a,m):
            _,_,w,r,K,A,row = self.levels[m]
            base = self.base(a,m)
            dest = base+s*w+r
            return base,w,r,K,row,self.get(base+s*w,r),dest,dest+3*K*(s+2)*w
        def passes(m,buf,k):
            base,w,r,K,row,n,dest,rows = buf
            if k >= n:
                return False
            pos = rows+k*row
            d = self.get(pos,w)
            c = [self.get(pos+w+i*(w+1),w+1)-m for i in range(s)]
            return self.dot(c) <= t*d
        def visit(a,m,k):
            if a+m <= lo or hi <= a:
                return []
            buf = header(a,m)
            base,w,r,K,row,n,dest,rows = buf
            pos = rows+k*row-5*r
            ranks = [self.get(pos+i*r,r) for i in range(5)] if k else [0]*5
            if lo <= a and a+m <= hi:
                zs = [(a,a+m,self.dot([self.get(base+i*w,w) for i in range(s)]))]
                for j,idx in enumerate(ranks[:3]):
                    u = dest+(j*K+idx)*(s+2)*w
                    zs.append((a+self.get(u,w),a+self.get(u+w,w),
                               self.dot([self.get(u+(i+2)*w,w) for i in range(s)])))
                return [tuple(zs)]
            need(m > self.b)
            out = []
            for start,v in zip((a,a+m//2),ranks[3:]):
                if lo < start+m//2 and start < hi:
                    child = header(start,m//2)
                    p = 2*v
                    p += passes(m//2,child,p)
                    out += visit(start,m//2,p)
            return out
        def scan(a,b):
            out = []
            for i in range(a,b):
                z = i,i+1,self.symbol(i)
                one = (z,)*4
                out = [assemble(out[0],one,t)] if out else [one]
            return out
        lo,hi = ((l+self.b-1)//self.b)*self.b, (h//self.b)*self.b
        if lo >= hi:
            return scan(l,h)[0]
        buf = header(0,self.N)
        p,q = 0,buf[5]
        while p < q:
            mid = (p+q)//2
            if passes(self.N,buf,mid):
                p=mid+1
            else:
                q=mid
        parts = scan(l,lo)+visit(0,self.N,p)+scan(hi,h)
        out = parts[0]
        for z in parts[1:]:
            out = assemble(out,z,t)
        return out


def main():
    c = Counter()
    for alphabet,words in [((F(0),F(1),F(2)),product(range(3),repeat=4)),
                          ((q2(-2),q2(0),Q2(F(0),F(1))),[(2,0,1,1,2,0,2)]),
                          ((F(-1),F(1)),[tuple((i%5 < 3) for i in range(19))])]:
        for ids in words:
            word = [alphabet[i] for i in ids]
            for b in (1,2,None):
                I = Image(word,alphabet,b)
                need([I.symbol(i) for i in range(I.n)] == word)
                for l in range(I.n):
                    for h in range(l+1,I.n+1):
                        lines = enumerate_lines(word,l,h)
                        prices = (all_prices(lines) if I.n < 8 else [F(-2),F(-1),F(-1,3),F(0),F(1),F(3)])
                        for t in prices:
                            z = I.query(l,h,t)
                            for want,got in zip(([v for v in lines if v[0] == l],
                                                [v for v in lines if v[1] == h],lines),z[1:]):
                                need(got == max(want,key=lambda v:key(v,t)))
                            c['packed-window-prices'] += 1
                c['images'] += 1
    for k in sorted(c):
        print(f'{k}: {c[k]}')


if __name__ == '__main__':
    main()
