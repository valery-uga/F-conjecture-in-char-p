"""The rooted cubic over F_7. Python >= 3.9, standard library only."""
from itertools import combinations

V = (1 << 16) - 1
pop = [bin(i).count("1") for i in range(V+1)]
# Forms (x,y) represent xT+yS. Multiplication by 3 reverses the sign.
forms = [(a*x % 7, a*y % 7)
         for x,y in [(1,-i) for i in range(7)] + [(0,1)] for a in (1,3)]
indices = {((k*x) % 7, (k*y) % 7): i
           for i,(x,y) in enumerate(forms) for k in (1,2,4)}
assert len(indices) == 48
blocks, pairs = [], []
for t,s in [(i,1) for i in range(7)] + [(1,0)]:
    values = [pow(t*x+s*y, 3, 7) for x,y in forms]
    zero, pos, neg = [sum(1<<i for i,v in enumerate(values) if v==b)
                      for b in (0,1,6)]
    assert (pop[zero],pop[pos],pop[neg]) == (2,7,7)
    pairs.append(zero)
    blocks.extend((pos,neg))
assert len(set(blocks)) == 16 and len(set(pairs)) == 8
assert {pop[H & K] for H,K in combinations(blocks,2)} == {0,3}
unions = {H | K for H,K in combinations(blocks,2) if H & K}

def coefficient(E):
    m = pop[E]
    sizes = [pop[E & H] for H in blocks]
    a, b = max(sizes), m-min(sizes)
    c = max(pop[E & U] for U in unions)
    return max(0,5*m-43,3*m+2*c-41,5*a-28,3*a+2*b-30,
               m+3*a+c-32,a+c-12,b-6)

g = [coefficient(E) for E in range(V+1)]
assert all(g[E]==0 for E in range(V+1) if pop[E]<=2)
assert g[V]==37 and all(g[H]==7 for H in blocks)
degree = 3*g[V]-sum(g[H] for H in blocks)-3*sum(g[P] for P in pairs)
assert degree == -1
print("Full set", g[V], "block", g[blocks[0]], "degree", degree)

def action(transform):
    perm = [indices[(u%7,v%7)] for u,v in (transform(x,y) for x,y in forms)]
    assert sorted(perm) == list(range(16))
    image = [0]*(V+1)
    for E in range(1,V+1):
        bit = E & -E
        image[E] = image[E-bit] | (1 << perm[bit.bit_length()-1])
        assert g[image[E]] == g[E]
    assert {image[H] for H in blocks} == set(blocks)
    return image

actions = [action(f) for f in (lambda x,y:(x,y+x),
                                 lambda x,y:(y,x),
                                 lambda x,y:(3*x,y))]
def orbits():
    seen = set()
    for U in range(1,V+1):
        if U in seen or pop[U]<3:
            continue
        seen.add(U)
        queue = [U]
        for E in queue:
            for p in actions:
                if p[E] not in seen:
                    seen.add(p[E])
                    queue.append(p[E])
        yield U, len(queue)
def verify():
    total = zeros = checked = count = 0
    lo, hi = 100, -100
    for U, size in orbits():
        count += 1
        # A contains the first bit of U. R = B+C excludes that bit.
        tail = U & (U-1)
        R = tail
        while R:
            A = U ^ R
            first = g[U] + g[A] - g[R]
            # B contains the first bit of R, and C is any nonempty subset
            # of the other bits of R. Each unordered triple occurs once.
            rest = R & (R-1)
            C = rest
            while C:
                B = R ^ C
                value = first + g[B] + g[C] - g[U ^ B] - g[U ^ C]
                assert value >= 0, (A,B,C,value)
                if value == 0:
                    zeros += size
                if value < lo:
                    lo = value
                if value > hi:
                    hi = value
                checked += 1
                total += size
                C = (C-1) & rest
            R = (R-1) & tail
    assert 6*total == 4**16 - 3*3**16 + 3*2**16 - 1
    assert (lo,hi) == (0,18)
    print("Union orbits", count, "direct tests", checked)
    print("Partitions", total, "zeros", zeros, "range", lo, "to", hi)

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    verify()
