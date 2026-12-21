"""Weighted ties, sparse seam ownership and both extrema orientations.
No packed implementation. Run python3 -B controls/weighted_ties.py.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import accumulate,combinations,product
from random import Random

C=Counter()
rng=Random(189910)
examples={}

def test(items,policy,full=True):
    n=len(items)
    X=[0,*accumulate(d for d,m in items)]
    Y=[0,*accumulate(m for d,m in items)]
    L=list(combinations(range(n+1),2))
    def D(A,I):return A[I[1]]-A[I[0]]
    def mean(a,b):return Q(Y[b]-Y[a],X[b]-X[a])
    def form(I):return D(X,I),D(Y,I)
    def height(t):
        return [t.denominator*y-t.numerator*x for x,y in zip(X,Y)]
    def shield(a,b,F,strict):
        if F[a]>=F[b]:return False
        if strict:
            return (any(F[u]>F[b] and min(F[u:a])>F[a] for u in range(a)) and
                    any(F[v]<F[a] and max(F[b+1:v+1])<F[b] for v in range(b+1,n+1)))
        return (all(F[a]<F[i]<F[b] for i in range(a+1,b)) and
                any(F[u]>=F[b] and min(F[u:a])>=F[a] for u in range(a)) and
                any(F[v]<=F[a] and max(F[b+1:v+1])<=F[b] for v in range(b+1,n+1)))
    pivot={}
    h={}
    def build(a,b):
        I=a,b
        if b==a+1:
            pivot[I]=a
            return
        T=[(m,j,w) for j in range(a+1,b) for w,m in enumerate((mean(a,j),mean(j,b)))]
        t=min(T)[0]
        Qs=[q for q in T if q[0]==t]
        t,j,w=Qs[policy] if policy in (-1,0) else rng.choice(Qs)
        h[I]=t
        build(a,j)
        build(j,b)
        pivot[I]=pivot[j,b] if w==0 else pivot[a,j]
    build(0,n)
    # Retain exactly open winning labels per pivot, using preferred thresholds.
    kept=[]
    stop={}
    for p in range(n):
        chain=sorted((I for I in pivot if pivot[I]==p),key=lambda I:I[0]-I[1])
        for i,I in enumerate(chain):
            if I in h and i and h[I]==h[chain[i-1]]:
                C["empty cells"]+=1
                continue
            kept.append(I)
            if I in h:stop[I]=h[I]
    owner={}
    contacts=set()
    first={}
    def assign(I,t,F):
        assert I in pivot and shield(*I,F,False)
        assert first.setdefault(I,t)==t
    def register(J):
        a,b=J
        t=h[J]
        F=height(t)
        if not shield(a,b,F,True):return
        C["qualified seams"]+=1
        lo,hi=F[a],F[b]
        K=[i for i in range(a,b+1) if F[i] in (lo,hi)]
        A=[i for i in K if F[i]==lo]
        B=[i for i in K if F[i]==hi]
        for side,ls in enumerate((A,B)):
            for i in ls:
                key=(t,i,side)
                assert key not in contacts
                contacts.add(key)
            for p,q in zip(ls,ls[1:]):
                if p+1==q:
                    C["density charges"]+=1
                    assert mean(p,q)==t
                else:
                    C["activation charges"]+=1
                    if side==0:
                        z=max(range(p+1,q),key=F.__getitem__)
                        assign((p,z),t,F)
                    else:
                        z=min(range(p+1,q),key=lambda i:(F[i],-i))
                        assign((z,q),t,F)
        answers=[]
        for z,(p,q) in enumerate(zip(K,K[1:])):
            if F[p]!=lo or F[q]!=hi:continue
            I=p,q
            assert I not in owner
            assign(I,t,F)
            a0=z
            while a0 and F[K[a0-1]]==lo:a0-=1
            group=[(i,j) for i in K[a0:z+1] for j in B if q<=j]
            owner[I]=t,J,group
            C["owner labels"]+=1
            answers+=group
        assert sorted(answers)==sorted((i,j) for i in A for j in B if i<j)
        examples.setdefault('owner',(items,J,t,K))
    for J in h:register(J)
    assert len(contacts)<=8*n
    C["contacts"]+=len(contacts)
    keys={mean(*I) for I in L}
    if full:
        for I,J in combinations(L,2):
            dx=D(X,I)-D(X,J)
            if dx:keys.add(Q(D(Y,I)-D(Y,J),dx))
        keys=sorted(keys)
        prices=[keys[0]-1,*keys,*( (u+v)/2 for u,v in zip(keys,keys[1:]) ),keys[-1]+1]
    else:prices=[*set(h.values()),Q(0)]
    singles=[(i,i+1) for i in range(n)]
    windows=[(l,r,[I for I in L if l<=I[0] and I[1]<=r]) for l,r in L]
    for t in prices:
        F=height(t)
        V={I:D(F,I) for I in L}
        for I,q in first.items():
            if t<q:assert not shield(*I,F,False)
        previous={}
        for l,r,eligible in reversed(windows):
            M=max(map(V.get,eligible))
            all_=[I for I in eligible if V[I]==M]
            mind=min(D(X,I) for I in all_)
            short=[I for I in all_ if D(X,I)==mind]
            irr=[(a,b) for a,b in all_ if all(F[i] not in (F[a],F[b]) for i in range(a+1,b))]
            C["windows"]+=1
            C["all answers"]+=len(all_)
            def report(mode):
                if M<=0:
                    S=[I for I in singles[l:r] if V[I]==M]
                    if mode=='short':
                        f=form(min(S,key=lambda I:D(X,I)))
                        return [I for I in singles[l:r] if form(I)==f]
                    if mode=='irr' or M<0:return S
                    return [(i,j) for i,_ in S for j in range(i+1,r+1) if F[j]==F[i]]
                # Orient only the vertices, not the global score.
                d=1 if mode=='all' else -1
                e=max(range(l,r+1),key=lambda i:(F[i],d*i))
                s=min(range(l,r+1),key=lambda i:(F[i],d*i))
                out=[]
                def wing(a,b):
                    if a>=b or F[b]-F[a]!=M:return
                    if mode=='all':
                        out.extend((i,j) for i in range(a,b) if F[i]==F[a]
                                   for j in range(i+1,b+1) if F[j]==F[b])
                    elif mode=='irr' or X[b]-X[a]==mind:out.append((a,b))
                if s<e:
                    wing(s,e)
                    return out
                assert e<s
                wing(min(range(l,e+1),key=lambda i:(F[i],d*i)),e)
                def right():
                    wing(s,max(range(s,r+1),key=lambda i:(F[i],d*i)))
                    return out
                U=[I for I in kept if e<=pivot[I]<s]
                assert max(map(V.get,U))<=M
                if mode=='short':
                    out.extend(I for I in U if form(I)==form(short[0]))
                    return right()
                raw=[I for I in U if V[I]==M]
                active=[I for I in raw if I not in stop or t<stop[I]]
                assert len(raw)<=2*len(active)
                if mode=='all':C["raw minus active"]+=len(raw)-len(active)
                for I in active:
                    assert e<=I[0] and I[1]<=s and I in irr
                    if mode=='all' and I in owner and owner[I][0]==t:
                        _,J,group=owner[I]
                        assert e<=J[0] and J[1]<=s
                        C["used owners"]+=1
                        C["owner answers"]+=len(group)
                        out.extend(group)
                    else:out.append(I)
                return right()
            for mode,ans in [('all',all_),('short',short),('irr',irr)]:
                got=report(mode)
                assert got==ans,(mode,items,t,l,r,F,got,ans)
                # Compare the suffix-derived start rank against lexicographic order.
                previous[l,r,mode]=(M,mind,len(got))
                for j,(a,b) in enumerate(got):
                    val,dur,count=previous[a,r,mode]
                    assert val==M and (mode!='short' or dur==mind)
                    assert len(got)-count+sum(x==a and y<b for x,y in got)==j
                    C["ranks"]+=1
            C["prices by window with reducible tie"]+=int(len(all_)>len(irr))
    C["trees"]+=1

if __name__=="__main__":
    for n in range(1,5):
        for a in product([(1,-1),(2,0),(1,1),(3,2)],repeat=n):
            for policy in (-1,0):test(a,policy)
    for n in range(5,9):
        for _ in range(14):
            test([(rng.randrange(1,5),rng.randrange(-2,3)) for _ in range(n)],1)
    for _ in range(90):
        n=rng.randrange(7,13)
        test([(rng.randrange(1,5),rng.randrange(-1,2)) for _ in range(n)],1,False)
    for a in [[-9,0,1,-1,0,1,0,-9],[-9,4,-4,2,0,-2,4,-9],
              [-9,0,0,1,0,0,-1,0,1,0,0,-9]]:
        for policy in (0,-1):test([(1,v) for v in a],policy,False)
    print(examples)
    for k,v in sorted(C.items()):print(k,v)
