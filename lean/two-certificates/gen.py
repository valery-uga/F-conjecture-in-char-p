from pathlib import Path
here=Path(__file__).resolve().parents[1]
p=here.parent/'p2'/'check.py'
exec(p.read_text().split('degree =')[0],dicts:={'__file__':str(p)})
G,rows,h,B,P=[dicts[k] for k in ['G','rows','h','B','P']]
def act(g,x):
    return sum(1<<j for j in range(32) if x>>g[j]&1)
def reach(a,b):
    s={tuple(range(32))}
    for k in range(80):
        t=s|{tuple(p[i] for i in r) for r in (a,b) for p in s}
        if len(s)==len(t):return len(s), k
        s=t
# Indices in the enumeration of p2/check.py.
u,v=2006,1828
l,k=reach(G[u],G[v])
print(u,v,l,k,flush=True)
assert l==5376

def net(arr):
    n = len(arr)
    if n<=1:return []
    if n==2:return [(1, {0} if arr[0] else set())]
    inv=[0]*n
    for i,v0 in enumerate(arr):inv[v0]=i
    col=[None]*n
    for i in range(n):
        if col[i]!=None:continue
        j=i
        while col[j] is None:
            col[j]=0
            col[j^1]=1
            j=inv[arr[j^1]^1]
    A=[[-1]*(n//2) for _ in [0,1]]
    for j in range(n): A[col[j]][j//2]=arr[j]//2
    a,b=map(net,A)
    return [(1,{j for j in range(0,n,2) if col[inv[j]]})]+[(2*d,{2*i for i in L}|{2*i+1 for i in R}) for (d,L),(_,R) in zip(a,b)] + [(1,{j for j in range(0,n,2) if col[j]})]
def route(Y,g):
    index={x:i for i,x in enumerate(Y)}
    arr=[index[act(g,x)] for x in Y]
    arr.extend(range(len(Y),1<<(len(Y)-1).bit_length()))
    switches=net(arr)
    test=list(range(len(arr)))
    ret=[]
    for k,S in switches:
        if not S:continue
        for j in S:test[j],test[j+k]=test[j+k],test[j]
        ret.append(f'({k},{hex(sum(1<<(10*i) for i in S))})')
    assert test==arr
    return '['+',\n  '.join(ret)+']'
def vec(x):return '!['+', '.join(map(str,x))+']'
def perm(name,g):
    y=list(g)+[32]
    return f'def {name} : Equiv.Perm V := ⟨{vec(y)},\n  {vec([y.index(i) for i in range(33)])}, by decide +kernel, by decide +kernel⟩\n'
def pack(v):return hex(sum(x<<(10*i) for i,x in enumerate(v)))
def row(Y):return '!['+',\n  '.join(pack((y>>k)&1 for y in Y) for k in range(33))+']'
family=[[x]+sorted(A-{x}) for r,s,x,A in rows]
def define(i):
    Y=family[i]
    return f"""def R{i} : Family := ⟨{len(Y)},{rows[i][0]},
  {row(Y)},
  {route(Y,G[u])},
  {route(Y,G[v])}⟩
theorem ok{i} : R{i}.ok P Q := by decide +kernel
"""
header="""import TwoShuffle
import Mathlib.Data.Fin.VecNotation
set_option maxRecDepth 10000
set_option maxHeartbeats 50000000
namespace FP.Two
"""
if __name__=='__main__':
    import sys
    nums=list(map(int,sys.argv[1:])) or range(13)
    Path('TwoOrbits.lean').write_text(header+perm('P',G[u])+perm('Q',G[v])+'\n'.join(map(define,nums))+'\nend FP.Two\n')

