"""Independent checks of the model. Integer positions, closed endpoints and all unordered distinct pairs."""
from itertools import combinations,product
from collections import deque
def relation(vertices, f):
    return {frozenset((u,v)) for u,v in combinations(vertices,2) if f(u,v)}
def check(vertices, want, labels, a,b):
    assert 0<=a<=b and all(isinstance(labels[v],int) and labels[v]>0 for v in vertices)
    return relation(vertices,lambda u,v:a<=abs(labels[u]-labels[v])<=b)^want
def cycle(n):
    return {frozenset((i,(i+1)%n)) for i in range(n)}
def direct(labels,a,b,edges):
    return check(list(range(len(labels))),edges,labels,a,b)
def tent(n,i):
    if not i: return 1
    if 2*i<n: return 6*i-1
    if 2*i<=n+1: return 3*n
    return 6*(n-i)+2
def tests():
    v4=[1,2,3,4]
    K=relation(range(4),lambda i,j:True)
    assert not direct(v4,1,3,K)
    assert direct(v4,1,2,K)=={frozenset((0,3))}
    assert not direct([1,4,8,13,10,6],3,5,cycle(6))
    assert not direct([1,9,17,5,13],5,15,cycle(5))
    assert not direct([1,6,11,16],5,15,K)
    assert not direct([1,9,17,5,13,33,38,43,48],5,15,cycle(5)|{frozenset(v+5 for v in e) for e in K})
    print('K4 [1,3] OK, [1,2] xor={(0,3)}. C6 [3,5] OK. K4+C5 [5,15] OK, outer pair adjacent.')
    assert not direct([1,1,1,1],0,0,K)
    assert direct([1,4,8,13,10,6],0,5,cycle(6))
    assert not direct([],1,3,set()) and not direct([1],1,3,set())
    assert not direct([1,1],1,3,set()) and not direct([1,1],0,0,{frozenset((0,1))})
    print('a=0 repeated labels, empty, singleton, two isolated vertices and endpoints OK')
    checked=0
    for n in (6,7,8,9):
        whole=list(range(-4,n))
        edges=cycle(n)|relation(range(-4,0),lambda i,j:True)
        for mask in range((1<<(n+4))-1):
            vs=[x for x in whole if mask>>(x+4)&1]
            target={e for e in edges if e.issubset(vs)}
            absent=next((i for i in range(n) if i not in vs),None)
            if absent is not None:
                labels={i:(i+5 if i<0 else 5+3*((i-absent)%n)) for i in vs}
                a,b=1,3
            else:
                assert sum(i<0 for i in vs)<=3
                labels={i:(1+4*s if i<0 else 17+tent(n,i)) for s,i in enumerate(vs)}
                a,b=4,8
            assert not check(vs,target,labels,a,b),(n,mask)
            checked+=1
    print('All proper vertex subsets of K4+C_n, n=6..9, exact edge-set comparisons:',checked)
    for n in (4,5,6,7,8,9,10,11,12,17,18,31,32):
        labels=[tent(n,i) for i in range(n)]
        assert sorted(labels)==[1]+[3*i+2 for i in range(1,n-1)]+[3*n]
        assert not direct(labels,4,8,cycle(n)),(n,labels)
    print('Tent representation [4,8], 13 even/odd controls, both extreme labels checked')
    wrong=[1,2,3,4,7,10,13]
    assert direct(wrong,1,3,K|{frozenset((4,5)),frozenset((5,6))})=={frozenset((3,4))}
    print('Moving path start 8 to 7 adds exactly the cross edge (3,4)')
    # Tests on the tree itself. Rebuild the spine, count leaves, and use BFS instead of the formula.
    samples=[([],1,3),([1,1],1,1),([1,1],0,0),([11,15,15,20],4,8),([1,4,8,13,10,6],3,5)]
    for n in (6,7,8,9):
        samples.append(([1,5,9]+[17+tent(n,i) for i in range(n)],4,8))
        samples.append(([1,2,3,4]+[8+3*i for i in range(n-1)],1,3))
    for labels,a,b in samples:
        lo=min(labels,default=1); span=max(labels,default=lo)-lo
        g={i:set() for i in range(span+1)}
        def join(i,j):
            g.setdefault(i,set()).add(j);g.setdefault(j,set()).add(i)
        for i in range(span):join(i,i+1)
        for i,y in enumerate(labels):join(-1-i,y-lo)
        assert {x for x in g if len(g[x])==1}=={-1-i for i in range(len(labels))}
        assert sum(map(len,g.values()))==2*(len(g)-1)
        for i,x in enumerate(labels):
            q=deque([-1-i]);d={-1-i:0}
            while q:
                z=q.popleft()
                for w in g[z]:
                    if w not in d:d[w]=1+d[z];q.append(w)
            assert len(d)==len(g)
            for j in range(i):
                assert d[-1-j]==2+abs(x-labels[j])
                assert (a+2<=d[-1-j]<=b+2)==(a<=abs(x-labels[j])<=b)
    print('BFS / actual degrees on spine trees:',len(samples),'OK. One-edge tree has two degree-1 leaves at distance 1.')
    assert all(sum(d==1 for d in seq)!=1 for seq in ([],[0],[1,1],[1,2,1]))
if __name__=='__main__':tests()
