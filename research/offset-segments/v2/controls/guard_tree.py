"""Independent exact validator: shield tree and pivot-LP reduction.
Use python3 -B controls/guard_tree.py. No external package or RAM table.
All interval endpoints are zero-based, half-open.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import accumulate,product,combinations
from random import Random

C=Counter()
rng=Random(2365660)
examples={}

def test(items,policy,large=False):
    n=len(items)
    X=[0,*accumulate(d for d,m in items)]
    Y=[0,*accumulate(m for d,m in items)]
    L=[(i,j) for i in range(n) for j in range(i+1,n+1)]
    def delta(A,I):return A[I[1]]-A[I[0]]
    def mean(I):return Q(delta(Y,I),delta(X,I))
    pivot={}
    seam={}
    bestchild={}
    birth={}
    def build(l,r):
        q=(l,r)
        if r==l+1:
            pivot[q]=l
            return
        opts=[]
        for j in range(l+1,r):
            opts.append((mean((l,j)),j,0))
            opts.append((mean((j,r)),j,1))
        h=min(x[0] for x in opts)
        choices=sorted(x for x in opts if x[0]==h)
        _,j,side=choices[policy] if policy in (0,-1) else rng.choice(choices)
        C["ties at seams"]+=int(len(choices)>1)
        seam[q]=j
        birth[q]=h
        build(l,j)
        build(j,r)
        child=(j,r) if side==0 else (l,j)
        bestchild[q]=child
        pivot[q]=pivot[child]
        if child in birth:assert birth[child]>=h
    build(0,n)
    order=sorted(pivot,key=lambda t:(pivot[t],t[1]-t[0]))
    pos={t:j for j,t in enumerate(order)}
    assert len(order)==2*n-1
    start=[sum(pivot[t]<i for t in order) for i in range(n+1)]
    def lca(l,r):
        a,b=0,n
        while b>a+1:
            j=seam[a,b]
            if r<=j:b=j
            elif j<=l:a=j
            else:break
        return (a,b)
    windows=[]
    for l,r in L:
        v=lca(l,r)
        skip=(pos[v],start[pivot[v]+1])
        for idx,t in enumerate(order):
            if l<=pivot[t]<r:
                assert (skip[0]<=idx<skip[1])==(t[0]<=l and r<=t[1])
        windows.append((l,r,[I for I in L if l<=I[0] and I[1]<=r],skip))
    if not large:
        keys={mean(I) for I in L}
        for I,J in combinations(L,2):
            d=delta(X,I)-delta(X,J)
            if d:
                keys.add(Q(delta(Y,I)-delta(Y,J),d))
        keys=sorted(keys)
        prices=[keys[0]-1,*keys,*( (u+v)/2 for u,v in zip(keys,keys[1:]) ),keys[-1]+1]
    else:
        prices=[Q(0),Q(-1,2),Q(3,4),rng.choice(list(birth.values()))]
    for t in prices:
        p,q=t.as_integer_ratio()
        F=[q*y-p*x for x,y in zip(X,Y)]
        vals={I:(delta(F,I),-delta(X,I),-I[0]) for I in L}
        def win(S):return max(S,key=vals.get)
        def P(a,b):return max(range(a+1,b+1),key=F.__getitem__)
        def S(a,b):return min(range(a,b),key=lambda i:(F[i],-i))
        for I in L:
            a,b=I
            if F[a]>=F[b] or any(not F[a]<F[i]<F[b] for i in range(a+1,b)):continue
            left=any(F[u]>=F[b] and min(F[u:a])>=F[a] for u in range(a))
            right=any(F[v]<=F[a] and max(F[b+1:v+1])<=F[b] for v in range(b+1,n+1))
            if left and right:
                assert I in pivot,(items,t,I,order)
                C["guarded intervals"]+=1
        for l,r,legal,skip in windows:
            e=max(range(l,r+1),key=F.__getitem__)
            s=min(range(l,r+1),key=lambda i:(F[i],-i))
            expected=win(legal)
            if s<e:
                assert (s,e)==expected
                C["direct extremal pairs"]+=1
            else:
                assert e<s
                ans=[]
                if e>l:ans.append((S(l,e),e))
                if s<r:ans.append((s,P(s,r)))
                if expected not in ans:
                    C["hidden answers"]+=1
                    assert e<=expected[0]<expected[1]<=s and expected in pivot
                    if expected[1]-expected[0]>1:
                        C["hidden nonsingletons"]+=1
                        examples.setdefault("hidden",(items,(l,r),t,e,s,expected))
                i,j=start[e],start[s]
                candidates=order[i:j]
                selected=win(candidates)
                assert selected in legal,(items,l,r,t,order,selected)
                assert e<=selected[0]<selected[1]<=s
                assert selected==win([I for I in legal if e<=I[0] and I[1]<=s])
                C["pivot LP probes"]+=1
                illegal=[I for I in candidates if I not in legal]
                C["infeasible competitors"]+=len(illegal)
                C["double-spanning"]+=sum(a<l and r<b for a,b in illegal)
                C["positive infeasible"]+=sum(vals[I][0]>0 for I in illegal)
                ans.append(selected)
                assert win(ans)==expected,(items,l,r,t,ans,expected)
            C["window prices"]+=1
        C["prices"]+=1
    C["trees"]+=1

if __name__=="__main__":
    for n in range(1,6):
        for row in product((-1,0,1),repeat=n):
            for policy in (0,-1):test(list(zip([1]*n,row)),policy)
    for _ in range(75):
        n=rng.randrange(4,9)
        test([(rng.randrange(1,7),rng.randrange(-8,9)) for i in range(n)],1)
    for _ in range(24):
        n=rng.randrange(10,19)
        test([(rng.randrange(1,1000),rng.randrange(-41,42)) for i in range(n)],1,True)
    for name,vals in examples.items():print(name,vals)
    for k,v in sorted(C.items()):print(k,v)
