"""Equal weights on the 33-mark quadratic curve. Run with assertions."""
from functools import lru_cache
from itertools import product, combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions.")
size = getattr(int, 'bit_count', lambda x: bin(x).count('1'))

def mul(x,y):
    z = 0
    for _ in range(3):
        if y & 1: z ^= x
        x, y = (2*x ^ (11 if x&4 else 0)), y//2
    return z

def L(x):
    return mul(x,x)^x

def transform(j,u,t,a,c,e):
    b,d = j//4, 2*(j%4)
    for _ in range(e):
        b,d = mul(b,b),mul(d,d)
    return 4*(a^mul(u,b)) + (c^(L(mul(b,t))^d)//2)

G = [tuple(transform(j,*p) for j in range(32))
     for p in product(range(1,8),range(8),range(8),range(4),range(3))]
assert len(set(G)) == 5376
assert all(sorted(g)==list(range(32)) for g in G)

def orbit(x):
    I = [j for j in range(32) if x>>j&1]
    return {sum(1<<g[j] for j in I) for g in G}

rows = []
for line in Path(__file__).with_name('centers.txt').read_text().splitlines():
    x,r,s,n = map(int,line.split())
    A = orbit(x)
    assert size(x)==s and len(A)==n and x in A
    rows.append((r,s,x,A))
assert len(rows)==13 and rows==sorted(rows,key=lambda row: row[0])

@lru_cache(None)
def h(x):
    m = size(x)
    v = min(m,33-m)
    for r,s,_,A in rows:
        if v<=r: break
        if r+min(abs(m-s),1+abs(32-m-s))>=v: continue
        for y in A:
            d = size(x^y)
            v = min(v,r+d,r+33-d)
    return v

B = {sum(1<<(4*a+(z^L(mul(a,t))//2)) for a in range(8))
     for z,t in product(range(4),range(8))}
P = [15<<(4*a) for a in range(8)]
assert len(B)==32 and B==rows[0][3]
assert all(sum((x>>i)&(x>>j)&1 for x in list(B)+P+P)==2
           for i,j in combinations(range(32),2))
assert all(h(x)==6 for x in B) and all(h(x)==4 for x in P)
assert h((1<<32)-1)==1 and all(h(1<<i)==1 for i in range(32))
degree = sum(map(h,B))+2*sum(map(h,P))-8*32-2
assert degree == -2
print('Degree',degree)

pairs = first = second = tests = ties = 0
for i,(r,_,x,_) in enumerate(rows):
    assert h(x)==r
    for t,_,_,A in rows[i:]:
        for y in A:
            pairs += 1
            w = size(x^y)
            if r+t+w<33:
                first += 1
                assert h(x&y)+h(x|y)<=r+t
            if r+t<w:
                second += 1
                assert h(x&~y)+h(y&~x)<=r+t
            if r+2*t<33:
                tests += 1
                v = r+t+h(x^y)-h(x&y)-h(x&~y)-h(y&~x)-h(x|y)
                assert v>=0
                ties += v==0
print('Pairs, two orientations, tests, ties',pairs,first,second,tests,ties)
assert (pairs,first,second,tests,ties)==(201152,3983,1637,14416,4886)
