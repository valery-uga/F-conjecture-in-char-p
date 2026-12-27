"""The sign calculation, with coefficients in the polynomial basis of GF(8).
Everything after the block computation uses formal variables over Z.
"""
from itertools import combinations, product
from collections import Counter

if not __debug__:
    raise RuntimeError('Keep assertions enabled')

# Successive powers of a zero of u^3+u+1
powers = [1,2,4,3,6,7,5]
F = range(8)


def mul(x,y):
    if not x or not y:
        return 0
    return powers[(powers.index(x)+powers.index(y))%7]


def frob(x,e):
    for _ in range(e):
        x=mul(x,x)
    return x


def transform(P,m,e):
    t,c=P
    return mul(m,frob(t,e)),frob(c,e)


def label(P,x):
    t,c=P
    a=mul(t,x)
    return x,c^a^mul(a,a)


H=sorted({x^mul(x,x) for x in F})
assert H==[0,2,4,6]
blocks={P:frozenset(label(P,x) for x in F) for P in product(F,H)}
assert len(set(blocks.values()))==32
for P,Q in combinations(blocks,2):
    assert len(blocks[P]&blocks[Q])==(0 if P[0]==Q[0] else 2)


def other(P,x,y):
    a,b=label(P,x),label(P,y)
    [Q]=[Q for Q,B in blocks.items() if Q!=P and a in B and b in B]
    assert Q[0]!=P[0]
    return Q


def terms(P,x,a,b,c):
    left,right=[],[]
    for y,z in ((a,b),(b,c),(c,a)):
        j,k,l=other(P,x,y),other(P,x,z),other(P,y,z)
        assert len({j[0],k[0],l[0]})==3
        left.append((j,l))
        right.append((k,l))
    return left,right


def code(P):
    return ''.join(str(x) for x in P)


def run():
    G=list(product(powers,range(3)))
    left,right=[],[]
    cases=[((1,0),1,0,2,4),((1,2),2,1,4,5)]
    for P,x,a,b,c in cases:
        L,R=terms(P,x,a,b,c)
        left+=L
        right+=R
        for (Y,W),(Z,U) in zip(L,R):
            assert U==W
            print('left',code(Y),code(W),'right',code(Z),code(W))
    recipe=[(3,4,0),(6,4,1),(1,1,2),(2,7,0),(5,4,2),(4,6,0)]
    assert sorted(j for j,m,e in recipe)==list(range(1,7))
    for i,((Y,Z),(j,m,e)) in enumerate(zip(left,recipe)):
        q=(transform(Y,m,e),transform(Z,m,e))
        assert q==(right[j-1][::-1] if i==5 else right[j-1])
    print('Matched all six orbits, reversing exactly one.')

    # Independent multiplication. Recompute all 42 identities from the
    # transformed anchor and label tuples, then sort individual brackets.
    signs=1
    exponents=Counter()
    for m,e in G:
        for P,*points in cases:
            labels=[mul(frob(x,e),powers[(-powers.index(m))%7]) for x in points]
            L,R=terms(transform(P,m,e),*labels)
            for sign,row in [(1,L),(-1,R)]:
                for U,V in row:
                    if U>V:
                        U,V=V,U
                        signs=-signs
                    assert U[0]!=V[0]
                    exponents[U,V]+=sign
    assert signs==-1 and not any(exponents.values())
    print('42 identities,',len(exponents),'brackets, exponents zero, sign',signs)


if __name__=='__main__':
    run()
