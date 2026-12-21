"""Semantic oracle: polylog event chunks and all-child-range power fan.
All integer numerators and Fraction keys are exact. No RAM tables are allocated.
Run with python3 -B controls/radix_range.py.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product,combinations,accumulate
from random import Random

C=Counter()

def order(x):
    m,a,b=x
    return b-a,-a

def best(lines,t):
    if t is None:
        return max(lines,key=lambda z:(z[2]-z[1],z[0],-z[1]))
    return max(lines,key=lambda z:(z[0]*t.denominator-(z[2]-z[1])*t.numerator,z[1]-z[2],-z[1]))

def cross(a,b):
    d=(a[2]-a[1])-(b[2]-b[1])
    if d==0:return None
    return Q(a[0]-b[0],d)

def cat(a,b):
    assert a[2]==b[1]
    return a[0]+b[0],a[1],b[2]

def choices(a,b):
    t,p,s,f=a; u,q,r,g=b
    return [[cat(t,u)], [p,cat(t,q)],[r,cat(s,u)],[f,g,cat(s,q)]]

def combine(a,b,t):
    return tuple(best(x,t) for x in choices(a,b))

def write(out,t,state):
    if not out or out[-1][1]!=state:
        out.append((t,state))

def slab(out,a,b,lo,hi):
    """Constant number of affine alternatives on one common price slab."""
    opts=choices(a,b)
    inside=set()
    for lines in opts:
        for g,h in combinations(lines,2):
            z=cross(g,h)
            if z is not None and (lo is None or lo<z) and (hi is None or z<hi):
                inside.add(z)
    for t in [lo,*sorted(inside)]:
        write(out,t,tuple(best(x,t) for x in opts))
    C["interior cuts"]+=len(inside)
    C["slabs"]+=1

def chunks(A,B,k):
    i=j=0
    lo=None
    out=[]
    while True:
        C["table calls"]+=1
        old=i+j
        end=[]
        if i+k<len(A)-1:end.append(A[i+k][0])
        if j+k<len(B)-1:end.append(B[j+k][0])
        until=min(end) if end else None
        while True:
            x=A[i+1][0] if i+1<len(A) else None
            y=B[j+1][0] if j+1<len(B) else None
            hi=x if y is None else y if x is None else min(x,y)
            slab(out,A[i][1],B[j][1],lo,hi)
            if hi is None:
                assert until is None
                return out
            if x==hi:i+=1
            if y==hi:j+=1
            if x==y:C["simultaneous boundaries"]+=1
            lo=hi
            if hi==until:break
        assert i+j>=old+k
        C["nonfinal calls"]+=1

def direct(a,l,r,t):
    lines=[]
    pref=[]
    suff=[]
    F=[0,*accumulate(a)]
    for i in range(l,r):
        for j in range(i+1,r+1):
            z=F[j]-F[i],i,j
            lines.append(z)
            if i==l:pref.append(z)
            if j==r:suff.append(z)
    return (F[r]-F[l],l,r),best(pref,t),best(suff,t),best(lines,t)

def literal(a,l,r):
    """All candidate lengths at microblocks, not using chunked composition."""
    F=[0,*accumulate(a)]
    allx=[(F[j]-F[i],i,j) for i in range(l,r) for j in range(i+1,r+1)]
    keys={z for x,y in combinations(allx,2) if (z:=cross(x,y)) is not None}
    ans=[]
    for t in [None,*sorted(keys)]:
        write(ans,t,direct(a,l,r,t))
    return ans

def lookup(events,t,span,W,radix=4):
    # Sparse trie semantics, exact collision probe; all keys lie in [0,W].
    if t<0:return events[0][1]
    if t>=W:return events[-1][1]
    grid=2*span**2
    label=lambda price:int(price*grid)
    got=label(t)
    keys=[label(u) for u,x in events[1:]]
    assert all(a<b for a,b in zip(keys,keys[1:]))
    assert not keys or 0<=keys[0]<=keys[-1]<=grid*W
    power=1
    while power<=grid*W:power*=radix
    lo=0;hi=len(keys)
    while power>1 and lo<hi:
        power//=radix
        a=got//power
        while lo<hi and keys[lo]//power<a:lo+=1
        while lo<hi and keys[hi-1]//power>a:hi-=1
    assert hi-lo<=1
    if hi!=lo:
        C["exact probes"]+=1
        if events[lo+1][0]>t:C["overshoot repairs"]+=1
        else:lo+=1
    assert events[lo][0] is None or events[lo][0]<=t
    assert lo+1==len(events) or events[lo+1][0]>t
    return events[lo][1]

class Node:
    def __init__(self,a,l,r,degree,k,W):
        self.l=l;self.r=r;self.W=W
        self.D={}
        self.children=[]
        if r-l<=2:
            for i in range(l,r):
                for j in range(i+1,r+1):
                    self.D[i,j]=literal(a,i,j)
            self.events=self.D[l,r]
        else:
            h=(r-l+degree-1)//degree
            self.children=[Node(a,i,min(i+h,r),degree,k,W) for i in range(l,r,h)]
            for i,c in enumerate(self.children):
                out=c.events
                self.D[i,i+1]=out
                for j in range(i+1,len(self.children)):
                    out=chunks(out,self.children[j].events,k)
                    self.D[i,j+1]=out
                    C["all-child joins"]+=1
            self.events=self.D[0,len(self.children)]
        if r-l<=6:
            assert literal(a,l,r)==self.events
            C["literal event lists"]+=1
    def read(self,l,r,t):
        assert self.l<=l<r<=self.r
        if not self.children:return lookup(self.D[l,r],t,r-l,self.W)
        pick=[]
        whole=[]
        for i,c in enumerate(self.children):
            if max(c.l,l)>=min(r,c.r):continue
            if c.l<l or c.r>r:
                pick.append((c.l,c.read(max(l,c.l),min(r,c.r),t)))
            else:whole.append(i)
        if whole:
            i,j=whole[0],whole[-1]+1
            pick.append((self.children[i].l,lookup(self.D[i,j],t,self.r-self.l,self.W)))
        assert 1<=len(pick)<=3
        pick.sort()
        answer=pick[0][1]
        for _,b in pick[1:]:
            answer=combine(answer,b,t)
        return answer

def run(a,degree,k,W,full):
    n=len(a)
    root=Node(a,0,n,degree,k,W)
    keys=[u for u,x in root.events[1:]]
    samples=set([Q(-1),Q(0),Q(W),Q(W+1),Q(W,2),*keys])
    samples.update(u-Q(1,4*n*n) for u in keys)
    cases=[(0,n)]
    if full:cases=[(i,j) for i in range(n) for j in range(i+1,n+1)]
    else:
        for _ in range(4):
            i=rng.randrange(n)
            cases.append((i,rng.randrange(i+1,n+1)))
    for l,r in cases:
        for t in samples:
            v=root.read(l,r,t)
            assert v==direct(a,l,r,t),(a,l,r,t,v)
            C["range prices"]+=1
    C["trees"]+=1

if __name__=='__main__':
    rng=Random(275215)
    for n in range(1,8):
        for a in product(range(2),repeat=n):
            run(a,2+n%3,1,1,True)
    for i in range(60):
        W=[2,3,9,38021][i%4]
        a=[rng.randrange(W+1) for _ in range(rng.randrange(7,20))]
        run(a,2+i%5,1+i%4,W,False)
    for k,v in sorted(C.items()):print(k,v)
