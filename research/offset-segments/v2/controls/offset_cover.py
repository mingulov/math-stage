"""Independent finite tests for the OMSS paper. Python 3.10+; assertions required.

No product import, stack hull, native rank/select, or previous test oracle.
Local exposure is found by intersecting price inequalities for literal sums.
The cascade stress test intentionally uses arbitrary catalogs, even impossible
ones, to isolate what the bridge and slot arguments really require.
"""
from functools import lru_cache
from fractions import Fraction as Q
from itertools import product
from random import Random
from collections import Counter, defaultdict
from bisect import bisect_right


def catalog(lines):
    # For equal length fix raw sum, then earliest origin. Compare all
    # surviving lengths to find [first winning price, first loss).
    use={}
    for (a,b),s in lines:
        k=b-a
        use[k]=max(use.get(k,(s,-a)),(s,-a))
    out=[]
    for k in sorted(use,reverse=True):
        s,t=use[k]
        lo=max((Q(v-s,j-k) for j,(v,_) in use.items() if j>k),default=None)
        hi=min((Q(s-v,k-j) for j,(v,_) in use.items() if j<k),default=None)
        if lo is None or hi is None or lo<hi:
            out.append((lo,(-t,k-t)))
    assert out and out[0][0] is None
    return out


def examine(arr):
    n=len(arr)
    N=1<<(n-1).bit_length()
    x=arr+(0,)*(N-n)
    @lru_cache(None)
    def score(i):return sum(x[i[0]:i[1]])
    @lru_cache(None)
    def segments(a,b):
        return [(l,r) for l in range(a,b) for r in range(l+1,b+1)]
    @lru_cache(None)
    def tables(a,b):
        return tuple(catalog([(i,score(i)) for i in segments(a,b)
                              if mode==2 or i[mode]==(a,b)[mode]])
                     for mode in range(3))
    def evalkey(i):
        # Integer cross-product, price denominator strictly positive.
        a,b=i
        return score(i)*den-(b-a)*num,a-b,-a
    def best(*vals):return max(vals,key=evalkey)
    def fold(a,b,l,r):
        if l<=a<b<=r:
            return tuple(next(i for key,i in reversed(t) if key is None or key<=alpha)
                         for t in tables(a,b))
        k=(a+b)//2
        if l>=k:return fold(k,b,l,r)
        if r<=k:return fold(a,k,l,r)
        p,s,u=fold(a,k,l,r)
        P,S,U=fold(k,b,l,r)
        return best(p,(max(a,l),P[1])),best(S,(s[0],min(b,r))),best(u,U,(s[0],P[1]))
    def local(a,b):
        m=b-a
        cuts={j:min(max(Q(score((i,j)),j-i) for i in range(a,j)),
                    max(Q(score((j,i)),i-j) for i in range(j+1,b+1)))
              for j in range(a+1,b)}
        path_sum=0
        # The longest line is active before all finite boundaries.
        for key,(i,j) in tables(a,b)[2]:
            if key is None: assert (i,j)==(a,b)
            else:
                assert all(cuts[t]>key for t in range(i+1,j))
                assert i==a or cuts[i]<=key
                assert j==b or cuts[j]<=key
            lo,hi=a,b
            while hi-lo>1:
                h=(lo+hi)//2
                if i<h<j:break
                if h<=i:lo=h
                else:hi=h
                path_sum+=1
            if hi-lo>1:
                cross=[(x,y) for _,(x,y) in tables(lo,hi)[2] if x<h<y]
                assert (i,j) in cross and [x for x,y in cross]==sorted(x for x,y in cross)
                assert [length for length in (y-x for x,y in cross) if length==j-i]==[j-i]
        assert path_sum<=m
        if m>1:local(a,a+m//2);local(a+m//2,b)
    local(0,N)
    ranges=segments(0,n)
    prices=sorted({Q(0)}|{k for a,b in ranges for t in tables(a,b) for k,_ in t if k is not None})
    prices+= [(a+b)/2 for a,b in zip(prices,prices[1:])]+[prices[0]-1,prices[-1]+1]
    for alpha in prices:
        num,den=alpha.numerator,alpha.denominator
        for a,b in ranges:
            direct=best(*segments(a,b))
            assert fold(0,N,a,b)[2]==direct
    return len(prices)*len(ranges)


def cascade(H,seed,style):
    rng=Random(seed)
    N=1<<H
    above={}
    A={}
    counts=Counter()
    for v in reversed(range(1,2*N)):
        h=H+1-v.bit_length()
        m=1<<h
        # tuples (price, origin address, local ordinal).
        n=3*m if style!=2 else rng.randrange(3*m+1)
        local=[(0 if style==0 else rng.randrange(-8,9),v,i) for i in range(n)]
        rows=sorted(local+above.get(2*v,[])+above.get(2*v+1,[]))
        A[v]=rows
        assert len(rows)<=6*m
        def depth(p):return p[1].bit_length()-v.bit_length()
        chosen=[i if depth(rows[i])<=depth(rows[i+1]) else i+1
                for i in range(0,len(rows)-1,2)]
        above[v]=[rows[i] for i in chosen]
        # Check EVERY potential prefix, even if it ends in a price tie.
        for z in range(len(rows)+1):
            t=bisect_right(chosen,z-1)
            p=chosen[t-1]+1 if t else 0
            assert 0<=z-p<=2
            counts['bridges']+=1
            counts['gap2']+=int(z-p==2)
        slots={key:i for i,key in enumerate(rows)}
        A[-v]=slots
        groups=defaultdict(list)
        for pos,key in enumerate(rows):
            groups[key[1]].append((pos,A[-key[1]][key]))
        edges=0
        total=0
        for w,vals in groups.items():
            d=w.bit_length()-v.bit_length()
            assert w>>d==v
            edges+=len(vals)*d
            assert [j for _,j in vals]==sorted(set(j for _,j in vals))
            if d==0:
                assert all(p==j for p,j in vals)
                continue
            if 2*d>h:
                assert all(j<2**(3*d) for _,j in vals)
                counts['deep']+=len(vals)
                continue
            # Explicit marker positions / unary high part: bare select.
            width=4**d
            c=[0]*((len(rows)+width-1)//width)
            records=[]
            high=[]
            last=0
            for pos,j in vals:
                t=pos//width
                records.append((t,c[t],j%(1<<d)))
                c[t]+=1
                hi=j>>d
                high += [0]*(hi-last)+[1]
                last=hi
            block=[z for t in c for z in [1]+[0]*t]
            total+=len(block)+len(high)
            C=[i for i,b in enumerate(block) if b]
            Y=[i for i,b in enumerate(high) if b]
            for i,(t,u,z) in enumerate(records):
                a=C[t]-t+u
                j=((Y[a]-a)<<d)+z
                assert a==i and j==vals[i][1]
            counts['shallow']+=len(vals)
        assert total<=36*m and edges<=6*m
        counts['positions']+=len(rows)
    return counts


if __name__=='__main__':
    assert __debug__
    small=[a for n in range(1,6) for a in product((-2,0,2),repeat=n)]
    small += [(0,)*7,(1,2,3,4,5,6,7,8,9),(3,-1,1,-1,1,-1,1,-1,2),
              (Q(1,10**40),0,-2,Q(2,7),-2,Q(2,7),1),
              (10**40,1,-10**40,1,1,-1,1)]
    print(f'{len(small)} arrays; {sum(map(examine,small))} exact window/price comparisons.')
    c=sum((cascade(h,19*h+t,t) for h in (0,1,2,3,5,8,10) for t in range(3)),Counter())
    assert c['gap2'] and c['deep'] and c['shallow']
    print(dict(c))
