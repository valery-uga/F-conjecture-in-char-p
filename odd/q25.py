"""Finite incidence and local inequality checks for the 52-mark curve.

Ordinary Python 3.9 or newer with assertions on.  Field elements are a+b*u
encoded by a+5*b, 0 <= a,b < 5, u^2=2.  A set of labels is a bit mask.
"""
from collections import Counter
from itertools import combinations, product

def add(x,y):
    return (x%5+y%5)%5+5*((x//5+y//5)%5)

def mul(x,y):
    a,b=x%5,x//5
    c,d=y%5,y//5
    return (a*c+2*b*d)%5+5*((a*d+b*c)%5)

def power(x,n):
    z=1
    for _ in range(n):z=mul(z,x)
    return z

def pc(x):
    return bin(x).count('1')

def signs():
    line=[(1,i) for i in range(25)]+[(0,1)]
    nonresidue=next(x for x in range(1,25) if power(x,12)==4)
    labels=[(mul(t,a),mul(t,b)) for a,b in line for t in (1,nonresidue)]
    blocks=[]
    for r,s in line:
        t=[power(add(mul(r,a),mul(s,b)),12) for a,b in labels]
        assert Counter(t)=={0:2,1:25,4:25}
        B=tuple(sum(1<<j for j,x in enumerate(t) if x==i) for i in (1,4))
        blocks.append(B)
    assert len(set(x for pair in blocks for x in pair))==52
    return blocks

V=(1<<52)-1
def intersections(A):
    return {x&y for P,Q in combinations(A,2) for x,y in product(P,Q)}

def all_pairs(A):
    for P,Q in combinations(A,2):
        yield from product(P,Q)

def check_incidence():
    blocks=signs()
    large=[tuple(V^x for x in pair) for pair in blocks]
    smallsets=intersections(blocks)
    bigsets=intersections(large)
    assert len(smallsets)==len(bigsets)==1300
    assert all(pc(x)==12 for x in smallsets)
    assert all(pc(x)==14 for x in bigsets)
    print("small and large intersections",len(smallsets),len(bigsets))
    # Check all signed pairs in distinct directions, without a symmetry reduction.
    histogram=Counter()
    for i,j in combinations(range(26),2):
        for z,w in product(blocks[i]+large[i],blocks[j]+large[j]):
            assert pc(z^w)==26
            if pc(z)==pc(w)==27:continue   # interchange both sides
            R,S=z&w,V^(z|w)
            assert any(not (x&~R) for x in smallsets)
            assert any(not (x&~S) for x in smallsets)
            def gaps(X):
                T=[x for x in X if x&z and x&~z and x&w and x&~w]
                return [x for x in T if not x&R],[x for x in T if not x&S]
            L,H=gaps(smallsets)
            if pc(z)!=pc(w):
                assert not L and not H
                histogram["mixed"]+=1
                continue
            assert len(L)==12 and not H and S in bigsets
            J,K=gaps(bigsets)
            assert not J and len(K)==49
            for T in (z&~w,w&~z):
                assert all(pc(x&T)==5 for x in L)
                assert all(pc((x|y)&T)>=7 for x,y in combinations(L,2))
                assert all(x&y&T for x in L for y in K)
            histogram["small"]+=1
    assert histogram=={"small":1300,"mixed":2600}
    print("all center pairs after simultaneous complementation",dict(histogram))

def crosses(X,Z):return bool(X&Z and X&~Z)
def contains(Y,X):return int(not (X&~Y))
def p(X,Z,I):
    return int(crosses(X,Z) and (not (X&Z&I) or not (X&~Z&~I)))
def nonempty(a):return int(bool(a))

def check_local():
    # Each of the eight allowed cells represents presence or absence in one atom.
    # R, P_A, P_B, P_D, Q_A, Q_C, Q_D, S.
    R,a,B,c,b,C,d,S=[1<<i for i in range(8)]
    P,Q=a|B|c,b|C|d
    Z,W=R|P,R|Q
    A,D=R|a|b,S|c|d
    margins=Counter()
    for X in range(1,256):
        f=sum(contains(Y,X) for Y in [A,B,C,D])-contains(B|C,X)-p(X,Z,A|B)-p(X,W,A|C)
        margins[f]+=1
        assert f>=-1
        if not (X&~R) or not (X&~S):assert f==1
        if f<0:
            assert crosses(X,Z) and crosses(X,W)
            assert not (X&R) or not (X&S)
            if X&S:assert not (X&P&~c) or not (X&Q&~d)
            if X&R:assert not (X&P&~a) or not (X&Q&~b)
    print("two-center local margins",dict(sorted(margins.items())))
    # Check nested centers for a crossing atom in both. B misses the gap.
    # A,B,C,D in each of Z, W-Z, W^c.
    A,B,C,D=[sum(1<<(j+4*i) for i in range(3)) for j in range(4)]
    Z,W=15,255
    count=0
    for X in range(1,4096):
        if X&B&(W^Z) or not crosses(X,Z) or not crosses(X,W):continue
        f=p(X,Z,A)+p(X,W,A|B|C)-p(X,Z,A|B)-p(X,W,A|C)
        assert f>=max(0,contains(B|C,X)-contains(B,X)-contains(C,X))
        count+=1
    print("nested crossing patterns",count)

if __name__=="__main__":
    assert __debug__
    check_local()
    check_incidence()
    M=3*(1+1300*(4000+3))
    degree=52*(13*M-1)+26*12*2*M-52*25*M
    assert degree==-52
    print("scale",M,"degree",degree)
