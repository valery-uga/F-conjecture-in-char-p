"""Verify every incidence used for the 36-mark curve in characteristic 17.
Standard Python 3.9+, assertions on, no packages or data files.
"""
from collections import Counter
from itertools import combinations, product
if not __debug__:raise RuntimeError("Enable assertions")
def pc(x):
    return bin(x).count("1")
def bits(x):
    while x:
        yield x&-x
        x &= x-1
V=(1<<36)-1
def signs():
    line=[(1,i) for i in range(17)]+[(0,1)]
    labels=[(t*a%17,t*b%17) for a,b in line for t in (1,3)]
    blocks=[]
    for r,s in line:
        v=[pow(r*a+s*b,8,17) for a,b in labels]
        assert Counter(v)=={0:2,1:17,16:17}
        B=tuple(sum(1<<j for j,x in enumerate(v) if x==i) for i in (1,16))
        blocks.append(B)
    assert len(set(x for pair in blocks for x in pair))==36
    return blocks

def intersections(A):
    return {x&y for P,Q in combinations(A,2) for x,y in product(P,Q)}

def check_incidence():
    blocks=signs()
    large=[tuple(V^x for x in pair) for pair in blocks]
    E=intersections(blocks)
    K=intersections(large)
    assert len(E)==len(K)==612
    assert all(pc(t)==8 for t in E) and all(pc(t)==10 for t in K)
    T=set()
    for pair in blocks:
        for z in pair:
            sub=[e for e in E if not e&~z]
            assert len(sub)==34
            good=[z^a for a in map(sum,combinations(bits(z),4))
                  if Counter(pc(a&e) for e in sub)=={0:2,1:10,2:12,3:10}]
            assert len(good)==136
            T.update(good)
    assert len(T)==4896 and all(pc(t)==13 for t in T)
    print("family sizes E, K, T",len(E),len(K),len(T),flush=True)

    def miss(X):
        L,H=[],[]
        for t in X:
            if t&R and t&S:continue
            if t&z and t&~z and t&w and t&~w:
                if not t&R:L.append(t)
                if not t&S:H.append(t)
        return L,H
    count=Counter()
    cases=Counter()
    for i,j in combinations(range(18),2):
        for z,w in product(blocks[i]+large[i],blocks[j]+large[j]):
            assert pc(z^w)==18
            if pc(z)==pc(w)==19:continue
            R,S=z&w,V^(z|w)
            assert any(not e&~R for e in E) and any(not e&~S for e in E)
            L,H=miss(E)
            if pc(z)!=pc(w):
                assert not L and not H
                count["mixed"]+=1
                continue
            count["small"]+=1
            assert len(L)==12 and not H and S in K
            J,O=miss(K)
            assert not J and len(O)==33
            Y,Z=miss(T)
            assert len(Y)==16 and not Z
            for B,W in [(z&~w,w),(w&~z,z)]:
                assert all(pc(t&B)==5 for t in Y)
                assert all(x&y&B for x in L for y in O)
                traces={t&B for t in L}
                assert len(traces)==12 and all(pc(t)==3 for t in traces)
                assert all(pc(a|b|c)>=5 for a,b,c in combinations(traces,3))
                doubles=[a|b for a,b in combinations(traces,2) if pc(a|b)==4]
                assert len(doubles)==len(set(doubles))==24
                # When the maximum two traces are covered, test the alternative
                # entry at D^c with center W for every possible four-set.
                tbl=Counter()
                for D0 in doubles:
                    U=B^D0
                    def data(X):
                        inside=sum(not t&~(S|D0) for t in X)
                        paid=sum(bool(t&W and t&~W and not t&~W&~U) for t in X)
                        return inside,paid
                    tbl[data(E)+data(T)]+=1
                assert tbl=={(1,1,0,1):8,(1,2,0,0):16}
                cases.update(tbl)
    assert count=={"small":612,"mixed":1224}
    print("all center pairs up to simultaneous complementation",dict(count))
    print("alternative flag entries",dict(cases))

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
    M=3*(1+612*(100000000+3)+4896*10000)
    degree=36*(9*M-1)+18*8*2*M-36*17*M
    assert degree==-36
    print("scale",M,"degree",degree)
