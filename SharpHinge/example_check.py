"""Check the example by counting unordered edges and testing its local constraints."""
import json,itertools,sys
from pathlib import Path
from construct import reader,recount
def verify(cert,source):
    c=reader(cert)
    n,m,r=cert["n"],cert["m"],cert["r"]
    assert n==source["n"] and cert["quotas"]==source["quotas"]
    histogram=recount(cert)
    z=range(m,n-r**3)
    d={(x,y):c(x,y) for x in z for y in z if x!=y}
    p={x:c(x,n-1) for x in z}
    opts={}
    max_pages=0
    for a,b in itertools.permutations(z,2):
        pages={v:{d[a,v],d[b,v]} for v in z if v!=a and v!=b and len({d[a,b],d[a,v],d[b,v]})==3}
        opts[a,b]=pages
        if d[a,b] not in (p[a],p[b]):
            assert all(d[a,v]==p[a] or d[b,v]==p[b] for v in pages)
        links=list(pages.values())
        if links:max_pages=max(max_pages,1)
        for i,X in enumerate(links):
            for j in range(i):
                Y=links[j]
                if X&Y:continue
                max_pages=2
                assert not any(not (Z&(X|Y)) for Z in links[:j])
    gems=0
    witness=None
    for (a,b),pages in opts.items(): # a=6, b=2
        for tip,w in itertools.permutations(pages,2): # tip=8, w=1
            if pages[tip]&pages[w]:continue
            used=pages[tip]|pages[w]|{d[a,b]}
            for v,inks in opts[a,w].items(): # v=0
                if v==tip or v==b or inks&used:continue
                gems+=1
                assert p[tip] in pages[tip]
                if witness is None:witness=[v,w,b,a,tip]
    assert gems
    v,w,b,a,tip=witness
    nodes={0:v,1:w,2:b,6:a,8:tip,7:n-1}
    def colour(e):return c(nodes[int(e[0])],nodes[int(e[1])])
    left={e:colour(e) for e in '01 12 28 06 16 26 68'.split()}
    def find(used,start,path):
        if len(path)==3:return path
        for i in range(start,m):
            inks={c(i,tip),c(i,n-1)}
            if len(inks)!=2 or used&inks:continue
            ans=find(used|inks,i+1,path+[i])
            if ans:return ans
    pages=find(set(left.values()),0,[])
    assert pages
    book=[n-1,tip,*pages]
    nodes.update({3+i:x for i,x in enumerate(pages)})
    right={e:colour(e) for e in '78 37 38 47 48 57 58'.split()}
    assert len(set(nodes.values()))==9
    assert len(set(left.values()))==len(set(right.values()))==7
    assert set(left.values())&set(right.values())=={right['78']}
    assert tip==book[1] and c(*book[:2]) in (c(a,tip),c(b,tip))
    return dict(n=n,k=len(histogram),edges=sum(histogram),histogram=histogram,
                Z_size=len(z),max_compatible_pages_within_Z=max_pages,
                rainbow_gems_in_Z=gems,gem_example_in_order_01268=witness,
                book_example_in_order_78345=book, spine_colour=c(*book[:2]),
                target_to_host=[nodes[i] for i in range(9)],colours={**left,**right},
                repeat='68' if c(a,tip)==c(*book[:2]) else '28',
                split_rows=sum(0<row[2]<r**3 for row in cert['rows']))
if __name__=='__main__':
    if not __debug__:sys.exit("run without -O")
    here=Path(__file__).resolve().parent
    def get(name):return json.loads((here/name).read_text(encoding='utf-8-sig'))
    print(json.dumps(verify(get('example.json'),get('quotas.json')),indent=2))
