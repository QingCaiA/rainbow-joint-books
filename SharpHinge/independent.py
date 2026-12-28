"""Finite stress tests only. Uses Python standard library, no Lean output."""
import itertools as it, math, json, random, heapq
from collections import Counter
def check_graph():
    es=[tuple(map(int,s)) for s in "01 12 28 06 16 26 68 78 37 38 47 48 57 58".split()]
    assert len(set(tuple(sorted(e)) for e in es))==14
    return [sum(x in pair for pair in es) for x in range(9)]
def profile(c,v):
    a,b,z,w,l=v
    return [c[a,b],c[a,z],c[b,z],c[a,w],c[b,w],c[a,l],c[w,l]]
def check_frame():
    # Two groups of 2 X points and 2 R points each. All orders of X and all 2^8 support choices.
    xs=range(4);ys=range(4,8);vs=range(8)
    g=lambda i:i//2%2
    same=[(i,j) for i in xs for j in ys if g(i)==g(j)]
    p=lambda i: i if i<4 else 10+g(i)
    cases=gems=pages=matched=0
    for order in it.permutations(xs):
        base={(i,j):p(min((i,j),key=order.index)) for i in xs for j in xs}
        base.update({(i,j):p(min(i,j)) for i in ys for j in ys})
        for mask in range(1<<len(same)):
            c=base.copy()
            for i,j in it.product(xs,ys):
                aux=(i,j) in same and mask>>same.index((i,j))&1
                c[i,j]=c[j,i]=20+j if aux else p(i)
            cases+=1
            useful={}
            for a,b in it.permutations(vs,2):
                opts={z:{c[a,z],c[b,z]} for z in vs if z not in (a,b)
                    and len({c[a,b],c[a,z],c[b,z]})==3}
                useful[a,b]=opts
                pages+=len(opts)
                if c[a,b] not in (p(a),p(b)):
                    matched+=len(opts)
                    assert all(c[a,z]==p(a) or c[b,z]==p(b) for z in opts)
                for x,y,z in it.combinations(opts.values(),3):
                    assert len(x|y|z)<6
            for (a,b),opts in useful.items():
                for z,w in it.permutations(opts,2):
                    if opts[z]&opts[w]:continue
                    for l in useful[a,w]:
                        if l in (z,b):continue
                        if len(set(profile(c,(a,b,z,w,l))))==7:
                            gems+=1
                            assert p(z) in opts[z]
    assert gems>0 and matched>0
    return dict(patterns=cases,ordered_pages=pages,gate_tests=matched,ordered_gems=gems)
def trials():
    rng=random.Random(281281)
    checks=cells=0
    for r in range(1,6):
        t=h=r**2;K=r**4;u=r**3;s=r**5
        for k in sorted({(r-1)**4+1,K}):
            for n in [40*s,40*s+r+1]:
                m=n-s-2*K-u
                E=math.comb(n,2)
                for _ in range(5):
                    a=sorted([0,E]+[rng.randrange(E+1) if rng.randrange(3) else 0 for i in range(k-1)])
                    w=[y-x for x,y in zip(a,a[1:])]
                    left=w.copy();used=Counter()
                    heap=[(-v,i) for i,v in enumerate(w)]
                    heapq.heapify(heap)
                    def pay(amount):
                        minus,j=heapq.heappop(heap)
                        while left[j]!=-minus:minus,j=heapq.heappop(heap)
                        assert left[j]>=amount
                        left[j]-=amount
                        heapq.heappush(heap,(-left[j],j))
                        used[j]+=amount
                        return j
                    pay(math.comb(u,2))
                    for i in range(t):pay(math.comb(2*h,2)+4*h*h*(t-1-i)+2*h*u)
                    for i in range(m):pay(m-1-i+s+2*K)
                    for i in range(s):pay(s-1-i+2*K-h+u)
                    for i in range(m):pay(u)
                    assert sum(left)==K*u
                    for i in range(K):
                        assert sum(v>0 for v in left)<=K-i
                        j=next((j for j,v in enumerate(left) if 0<v<u),None)
                        rem=u
                        if j is not None:
                            used[j]+=left[j];rem-=left[j];left[j]=0
                        pay(rem);cells+=u
                    assert all(not v for v in left)
                    assert all(used[i]==w[i] for i in range(k))
                    checks+=1
    return dict(histograms=checks,rectangle_cells=cells)
if __name__=='__main__':
    print(json.dumps(dict(degrees=check_graph(),frame=check_frame(),quotas=trials()),indent=2))
