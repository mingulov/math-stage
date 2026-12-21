"""Independent finite challenge of complete peaks, truncated epochs and signed admission.
Run python3 epoch_gate.py. Small integers; all crossing prices handled exactly.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

stats = Counter()

def check(items, mask, direction):
    n = len(items)
    X, Y, colors, ends = [0], [0], [], []
    for i, (w, m) in enumerate(items):
        colors.append(len(ends))
        if mask >> i & 1 or i == n - 1:
            ends.append(i + 1)
        X.append(X[-1] + w)
        Y.append(Y[-1] + m)
    # A line carries mass, duration, preferred tie label, left and right.
    # Reversed order must keep the original earlier end's priority.
    lines = {(a,b): (Y[b]-Y[a], X[b]-X[a], -a if direction==1 else b, a,b)
             for a in range(n) for b in range(a+1,n+1)}
    def value(f):
        m,w,priority,_,_ = f
        return (q*m-p*w, -w, priority)

    keys = {Fraction(f[0],f[1]) for f in lines.values()}
    for f in lines.values():
        for h in lines.values():
            if f[1] > h[1]:
                keys.add(Fraction(f[0]-h[0],f[1]-h[1]))
    # Use an exact point strictly before all events; canonical responses
    # at a key are the right-hand cell, also tested at a strict interior point.
    keys = sorted(keys)
    cells = [keys[0]-1]
    for j,k in enumerate(keys):
        cells.extend([k,(k+keys[j+1])/2 if j+1<len(keys) else k+1])
    peaks=set()
    for alpha in cells:
        p,q = alpha.as_integer_ratio()
        F = [q*y-p*x for x,y in zip(X,Y)]
        low = 0
        for j in range(1,n+2):
            if j==n+1 or F[j]<=F[low]:
                if j>low+1:
                    top=max(range(low,j), key=F.__getitem__)
                    peaks.add((low,top))
                low=j
    assert len(peaks)<=2*n-1
    assert not any(a<c<b<d for a,b in peaks for c,d in peaks)
    cross={(a,b) for a,b in peaks if colors[a]!=colors[b-1]}
    arcs={(colors[a],colors[b-1]) for a,b in cross}
    assert len(arcs)<=max(0,2*len(ends)-3)
    # Round trip through the two tape orders, independently of optimality.
    target=sorted(cross,key=lambda ij:(colors[ij[1]-1],-lines[ij][1]))
    source=sorted(cross,key=lambda ij:(colors[ij[0]],-lines[ij][1]))
    starts=[a for a,b in source]
    bounds=[0]+ends
    revends=[bounds[colors[b-1]]+ends[colors[b-1]]-b for a,b in target]
    assert starts==sorted(starts) and revends==sorted(revends)
    for i,j in arcs:
        P=[u for u in source if (colors[u[0]],colors[u[1]-1])==(i,j)]
        Q=[u for u in target if (colors[u[0]],colors[u[1]-1])==(i,j)]
        assert P==Q and source[source.index(P[0]):][:len(P)]==P
        assert target[target.index(P[0]):][:len(P)]==P
    groups=[[] for _ in ends]
    for (a,b),f in lines.items():
        if colors[a]==colors[b-1] or (a,b) in cross:
            groups[colors[b-1]].append(f)
    # Exact oracle of *all* legal lines.  Track color admissions at each
    # insertion cutoff by brute force, not by dynamic convex hulls.
    previous=[None]*len(ends)
    starts_count=Counter()
    seen=set()
    for step,alpha in enumerate(cells):
        p,q=alpha.as_integer_ratio()
        S=[q*y-p*x for x,y in zip(X,Y)]
        best=None
        now=[]
        allcut=[]
        for j,k in enumerate(ends):
            best=max(groups[j]+([best] if best else []),key=value)
            now.append(best if colors[best[4]-1]==j else None)
            allcut.append(best)
            a=min(range(k),key=lambda i:(S[i],-i))
            t=ends[colors[a]]
            ans=best
            if t<k:
                b=max(range(t+1,k+1),key=S.__getitem__)
                ans=max(best,lines[a,b],key=value)
            oracle=max((f for f in lines.values() if f[4]<=k),key=value)
            assert ans==oracle
            stats['needed_cut']+=ans!=best
            stats['cutoffs']+=1
        def recover(state,c):
            return next(x for x in reversed(state[:c+1]) if x is not None)
        assert all(recover(now,j)==f for j,f in enumerate(allcut))
        batch=0
        for j,(old,new) in enumerate(zip(previous,now)):
            if old==new: continue
            if new is not None:
                assert new not in seen
                seen.add(new)
            for f,opposite in ((old,now),(new,previous)):
                if f is None: continue
                starts_count[j]+=1
                if step==0: continue
                h=recover(opposite,j)
                assert f[1]!=h[1] and q*(f[0]-h[0])==p*(f[1]-h[1])
                wrong=recover(opposite,len(ends)-1)
                stats['wrong_cutoff_fails']+=(f[1]==wrong[1] or
                                               q*(f[0]-wrong[0])!=p*(f[1]-wrong[1]))
                batch+=1
        assert all(starts_count[j]%2==(f is not None) for j,f in enumerate(now))
        stats['finite_events']+=batch
        stats['simultaneous_batches']+=batch>=2
        stats['prices']+=1
        previous=now
    stats['instances']+=1
    stats['complete_peaks']+=len(peaks)
    stats['crossings']+=len(cross)

if __name__=='__main__':
    # Includes unequal widths at every node and all reflecting priorities.
    for n in range(1,5):
        for w in product((1,2),repeat=n):
            for m in product((-1,0,1),repeat=n):
                for cuts in range(1<<(n-1)):
                    for orientation in (-1,1):
                        check(list(zip(w,m)),cuts,orientation)
    rng=Random(99217)
    for _ in range(112):
        n=rng.randrange(5,10)
        seq=[(rng.randrange(1,7),rng.randrange(-6,7)) for j in range(n)]
        check(seq,rng.randrange(1<<(n-1)),rng.choice([-1,1]))
    print(dict(stats))
