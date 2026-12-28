from gen import dicts, family, rows, h
size=dicts["size"]

def find(mask):
    m=size(mask)
    lo=m
    where=None
    if 33-m<m:
        lo=33-m
        where=(13,0,True)
    for i,(r,s,_,A) in enumerate(rows):
        if r>=lo:break
        if r+min(abs(m-s),1+abs(32-m-s))>=lo:continue
        for a,y in enumerate(family[i]):
            d=size(mask^y)
            if r+d < lo: lo,where=r+d,(i,a,False)
            if r+33-d < lo: lo,where=r+33-d,(i,a,True)
    return lo,where

def patches(i,j):
    u,_,_,_=rows[i]
    v,_,y,_=rows[j]
    R=u+v
    both={}
    for a,x in enumerate(family[i]):
        f=[x&y, x&~y, y&~x, x|y]
        val=[size(w) for w in f]
        val[3]=33-val[3]
        cut=u+2*v<33
        if val[0]+val[3] <= R and val[1]+val[2] <= R and not cut: continue
        goal=R+max(h(x^y),v) if cut else 33
        opt=list(map(find,f))
        choices=[None]*4
        for parts,target in [([0,3],R),([1,2],R),(range(4),goal)]:
            for b in sorted(parts,key=lambda b:opt[b][0]-val[b]):
                if sum(val[k] for k in parts)<=target: break
                if opt[b][0]<val[b]:
                    val[b],p=opt[b]
                    if p is None:p=(13,0,False)
                    choices[b]=p
            assert sum(val[k] for k in parts)<=target
        for b,p in enumerate(choices):
            if p:
                if b==3: p=(*p[:2],not p[2])
                both[b,p]=both.get((b,p),0)|(1<<(10*a))
    return both
