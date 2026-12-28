"""Construct the implicit colouring, using zero-based labels and vertices.
Run python -B construct.py input.json output.json [--count].
The input is an object with n and quotas. The sufficient test is n >= 40*r**5,
r = ceil(k**(1/4)). The full n-by-n matrix is never stored.
"""
from collections import Counter
import argparse,heapq,json,math
from pathlib import Path

def build(n,w):
    if type(n)!=int or not isinstance(w,list) or not w or not all(type(x)==int and x>=0 for x in w):
        raise ValueError("n must be an integer and quotas a nonempty list of nonnegative integers")
    k=len(w)
    r=1+math.isqrt(math.isqrt(k-1))
    if n<40*r**5:
        raise ValueError(f"the proved sufficient condition for this construction is n >= {40*r**5}")
    if sum(w)!=math.comb(n,2):
        raise ValueError("sum of quotas does not equal n choose 2")
    t=h=r**2; K=r**4; u=r**3; s=r**5; m=n-s-2*K-u
    rem=w.copy()
    heap=[(-cost,j) for j,cost in enumerate(rem)]
    heapq.heapify(heap)
    def debit(amount):
        cost,j=heapq.heappop(heap)
        if -cost<amount: raise ArithmeticError('payment failed')
        rem[j]-=amount
        heapq.heappush(heap,(-rem[j],j))
        return j
    J=debit(math.comb(u,2))
    Q=[debit(math.comb(2*h,2)+4*h*h*(t-i-1)+2*h*u) for i in range(t)]
    A=[debit(m-i-1+s+2*K) for i in range(m)]
    P=[debit(s-i-1+2*K-h+u) for i in range(s)]
    B=[debit(u) for i in range(m)]
    if sum(rem)!=K*u:raise ArithmeticError('wrong rectangle total')
    small=[j for j,v in enumerate(rem) if 0<v<u]
    rows=[]
    for _ in range(K):
        # A positive amount below u never becomes large again.
        if small:
            first=small.pop(); length=rem[first]
            if not (0<length<u):raise ArithmeticError('small label invariant')
            rem[first]=0
        else:
            first=None;length=0
        # Stale entries for the exhausted small labels can be dropped.
        while heap and rem[heap[0][1]]!=-heap[0][0]:heapq.heappop(heap)
        if not heap or -heap[0][0]<u:raise ArithmeticError('no full label for row')
        second=debit(u-length)
        if 0<rem[second]<u:small.append(second)
        if first is None:first=second
        rows.append([first,second,length])
    if any(rem):raise ArithmeticError('positive balance')
    return dict(n=n,quotas=w,r=r,m=m,A=A,B=B,P=P,Q=Q,J=J,rows=rows)

def reader(cert):
    """Return a lookup function for an unordered pair of distinct vertices."""
    n=cert['n'];w=cert['quotas'];r=cert['r'];m=cert['m']
    A,B,P,Q,J,rows=(cert[x] for x in ('A','B','P','Q','J','rows'))
    K,u,h,s=r**4,r**3,r**2,r**5
    endX=m+s;endR=endX+2*K
    if (r<1 or not ((r-1)**4<len(w)<=K) or endR+u!=n or n<40*s
        or (len(A),len(B),len(P),len(Q),len(rows))!=(m,m,s,h,K)):
        raise ValueError("invalid dimensions")
    def valid(i):return type(i)==int and 0<=i<len(w)
    if not valid(J) or not all(all(map(valid,v)) for v in [A,B,P,Q]):
        raise ValueError("invalid label")
    for i,j,l in rows:
        if not (valid(i) and valid(j) and type(l)==int and 0<=l<=u):
            raise ValueError("invalid row")
    def colour(a,b):
        if a>b:a,b=b,a
        if not 0<=a<b<n:raise IndexError('not a host edge')
        if a<m:return B[a] if b>=endR else A[a]
        if a<endX:
            x=a-m
            if endX<=b<endR and (b-endX)//(2*h)==x//u:
                row,side=divmod(b-endX,2)
                first,second,l=rows[row]
                use_first=x%u<l
                if use_first and side==0:return first
                if not use_first and side==1:return second
            return P[x]
        if a<endR:return Q[(a-endX)//(2*h)]
        return J
    return colour

def recount(cert):
    c=reader(cert)
    n=cert['n']
    counts=Counter(c(a,b) for a in range(n) for b in range(a+1,n))
    actual=[counts[i] for i in range(len(cert['quotas']))]
    if actual!=cert['quotas']:raise ArithmeticError("histogram mismatch")
    return actual

def main():
    app=argparse.ArgumentParser(description=__doc__)
    app.add_argument("source",type=Path)
    app.add_argument("output",type=Path)
    app.add_argument("--count",action="store_true",help="exhaustively count the n choose 2 edges")
    args=app.parse_args()
    data=json.loads(args.source.read_text(encoding="utf-8-sig"))
    cert=build(data['n'],data['quotas'])
    reader(cert)
    if args.count:print(json.dumps(recount(cert)))
    if args.source.resolve()==args.output.resolve():raise ValueError("choose a different output file")
    with args.output.open('x',encoding='utf8',newline='\n') as f:
        f.write(json.dumps(cert,separators=(',',':'))+'\n')
if __name__=='__main__':main()
