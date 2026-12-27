"""Eliminate arbitrary integer gaps by directed cycle inequalities, independently of the short-chain proof."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations,permutations,product
def add_bound(low,high,s,c,strict):
    # Every directed circuit implies 0 <= s*r+c, with a strict inequality if any arc was strict.
    if not s:
        if c<0 or (c==0 and strict):return None
    elif s>0:
        low=max(low,(F(-c,s),strict))
    else:
        ub=(F(-c,s),strict)
        if high is None or ub[0]<high[0] or (ub[0]==high[0] and ub[1]): high=ub
    if high is not None and (low[0]>high[0] or (low[0]==high[0] and (low[1] or high[1]))):return None
    return low,high
def interval(n,types):
    edges=[[] for _ in range(n)]
    for (i,j),t in types.items():
        # A directed arc from i to j bounds x[j]-x[i] from above by s*r+c.
        if t==0:
            edges[i].append((j,0,1,True)); edges[j].append((i,0,0,True))
        elif t==1:
            edges[i].append((j,1,0,False)); edges[j].append((i,0,-1,False))
        else:edges[j].append((i,-1,0,True))
    bounds=((F(1),False),None)
    def walk(root,now,used,s,c,strict):
        nonlocal bounds
        for v,b,a,h in edges[now]:
            if v==root:
                bounds=add_bound(*bounds,s+b,c+a,strict or h)
            elif v>root and not (used>>v)&1:
                walk(root,v,used|1<<v,s+b,c+a,strict or h)
            if bounds is None:return
    for i in range(n):
        walk(i,i,1<<i,0,0,False)
        if bounds is None:return None
    return bounds,edges
def realize(n,edges,r):
    a=(n+1)*r.denominator; b=(n+1)*r.numerator
    x=[0]*n
    for _ in range(n-1):
        for i in range(n):
            for j,s,c,h in edges[i]:x[j]=min(x[j],x[i]+s*b+c*a-int(h))
    assert all(x[j]-x[i]<=s*b+c*a-int(h) for i in range(n) for j,s,c,h in edges[i])
    return a,b,[y-min(x)+1 for y in x]
def in_range(r,lo,hi):
    return (r>lo[0] or (r==lo[0] and not lo[1])) and (hi is None or r<hi[0] or (r==hi[0] and not hi[1]))
def run(name,n,adj,center,neighbor1,neighbor2):
    # Center is label-minimal. Order neighbors by reversing the cycle or the path.
    # Distinct vertices have a third vertex distinguishing them, so weak orders cannot add cases.
    pairs=list(combinations(range(n),2))
    assert all(any(k!=i and k!=j and adj(i,k)!=adj(j,k) for k in range(n)) for i,j in pairs)
    nested=[(p,q) for p in pairs for q in pairs if q[0]<=p[0] and p[1]<=q[1] and p!=q]
    cnt=Counter(); ok=[]
    for tail in permutations([v for v in range(n) if v!=center]):
        if tail.index(neighbor1)>tail.index(neighbor2):continue
        o=(center,)+tail
        cnt['order']+=1
        yes={p:1 for p in pairs if adj(o[p[0]],o[p[1]])}
        no=[p for p in pairs if p not in yes]
        for mode in product((0,2),repeat=len(no)):
            cnt['branches']+=1
            t={**yes,**dict(zip(no,mode))}
            if any(t[p]>t[q] for p,q in nested):
                cnt['order_contradiction']+=1; continue
            result=interval(n,t)
            if result is None:
                cnt['sum_contradiction']+=1; continue
            (lo,hi),edges=result
            cnt['feasible']+=1
            if hi is None or hi[0]>3 or (hi[0]==3 and not hi[1]):cnt['possible_ratio_ge_3']+=1
            at=[lo[0],(lo[0]+hi[0])/2 if hi else lo[0]+1,F(3)]
            if hi:at.append(hi[0])
            witnesses=[]
            for r in sorted(set(at)):
                if not in_range(r,lo,hi):continue
                a,b,x=realize(n,edges,r)
                assert all(x[i]<x[j] and ((a<=x[j]-x[i]<=b)==adj(o[i],o[j])) for i,j in pairs)
                witnesses.append((str(r),a,b,x))
            assert witnesses
            ok.append((o,''.join('N' if z==0 else 'F' for z in mode),lo,hi,witnesses))
    print(name,dict(cnt),'branches_not_excluded_at_or_above_3=',cnt['possible_ratio_ge_3'])
    for row in ok:print('  feasible',row)
    assert cnt['order'] and cnt['feasible'] and cnt['branches']==cnt['order_contradiction']+cnt['sum_contradiction']+cnt['feasible']
    return cnt,ok
if __name__=='__main__':
    cc,co=run('C6',6,lambda i,j:abs(i-j) in (1,5),0,1,5)
    pp,po=run('induced P5 with minimum center',5,lambda i,j:abs(i-j)==1,2,1,3)
    ff,fo=run('C5 (control)',5,lambda i,j:abs(i-j) in (1,4),0,1,4)
    assert cc['branches']==60*512 and pp['branches']==12*64 and ff['branches']==12*32
    assert cc['possible_ratio_ge_3']==pp['possible_ratio_ge_3']==0 and ff['possible_ratio_ge_3']>0
