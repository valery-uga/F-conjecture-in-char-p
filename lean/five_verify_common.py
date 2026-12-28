"""Compute untrusted switch settings shared by the packed row checks."""
from pathlib import Path
root = Path(__file__).resolve().parent
products = next(int(l.split()[-1],16) for l in (root/"FiveWords.lean").read_text().splitlines()
                if l.startswith("def productsWord "))
codes={0:0}
for t,g in enumerate([1,2,1,4,10]):
    for h,addr in list(codes.items()):
        k=(products>>(5*(24*h+g)))&31
        codes.setdefault(k,addr+(1<<t))
assert len(codes)==24

def switches(source,bits,d):
    n=1<<d
    bits.extend([0]*(n-len(bits)))
    source.extend([480070]*(n-len(source)))
    rank={v:i for i,v in enumerate(sorted(set(source)))}
    # The low 19 bits of the first word compact distinct input rows.
    controls=[0]*480071
    for v,i in rank.items():
        k=v
        for j in range(19):
            if (v-i)>>j & 1:
                k-=1<<j
                controls[k] |= 1<<j
        assert k==i
    order=sorted(range(n),key=source.__getitem__)
    for i,a in enumerate(order):
        k=rank[source[a]]
        delta=i-k
        for j in reversed(range(d)):
            if delta>>j & 1:
                k+=1<<j
                bits[k] |= 1<<j
        assert k==i

    # Beneš decomposition of the desired permutation. Opposite input
    # neighbors and opposite destination neighbors must use different halves.
    def route(p,depth,base):
        if len(p)==1: return
        inv=[0]*len(p)
        for i,x in enumerate(p): inv[x]=i
        color=[None]*len(p)
        for i in range(len(p)):
            if color[i] is not None: continue
            color[i]=0
            pending=[i]
            while pending:
                j=pending.pop()
                for k in [j^1,inv[p[j]^1]]:
                    if color[k] is None:
                        color[k]=color[j]^1
                        pending.append(k)
                    assert color[k]!=color[j]
        for i in range(0,len(p),2):
            if color[i]: bits[base+(i<<depth)] |= 1<<(d+depth)
            if color[inv[i]]: bits[base+(i<<depth)] |= 1<<(3*d-2-depth)
        for b in range(2):
            q=[p[i+(color[i]^b)]//2 for i in range(0,len(p),2)]
            route(q,depth+1,base+(b<<depth))
    route(order,0,0)
    # Sanity check the switch settings outside Lean as well.
    work=list(range(len(controls)))
    for k in range(19):
        for i,z in enumerate(controls):
            if (z>>k)&1: work[i]=work[i+(1<<k)]
    work=work[:n]
    for k in reversed(range(d)):
        for i in reversed(range(n)):
            if bits[i]>>k & 1: work[i]=work[i-(1<<k)]
    for k in range(2*d-1):
        span=1<<min(k,2*d-2-k)
        for i,v in enumerate(bits):
            if v>>(d+k)&1:
                work[i],work[i+span]=work[i+span],work[i]
    assert source==work
    return controls,bits
