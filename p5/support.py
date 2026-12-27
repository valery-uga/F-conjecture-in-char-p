"""Independent geometry and degree check for the 40-mark curve (Python 3.8+)."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions.")

omega = range(26)
deleted = [0, 2, 4, 6, 8, 10, 12, 27, 36, 41, 43, 50]
c = 1081
V = set(range(52)) - set(deleted)
E = range(25)


def sign(z, j):
    if z == j:
        return 0
    if 25 in (z, j):
        return 1
    # Quadratic character via the norm in the basis 1,u with u^2=2.
    a, b = z % 5 - j % 5, z // 5 - j // 5
    norm = (a * a - 2 * b * b) % 5
    assert norm
    return 1 if norm in (1, 4) else -1


def add(x, y):
    return (x + y) % 5 + 5 * ((x // 5 + y // 5) % 5)


def mul(x, y):
    a, b, u, v = x % 5, x // 5, y % 5, y // 5
    return (a*u + 2*b*v) % 5 + 5*((a*v + b*u) % 5)


def group():
    # All nonzero linear forms, given by index and scalar character.
    forms = [(1, mul(4, j)) for j in E] + [(0, 1)]
    codes = {(mul(k, t), mul(k, u)): 2*j + int(sign(k, 0) < 0)
             for j, (t, u) in enumerate(forms) for k in range(1, 25)}
    assert len(codes) == 624
    for a, b in [(0, 1)] + [(1, b) for b in E]:
        for d, e in product(E, repeat=2):
            if mul(a, e) == mul(b, d):
                continue
            # The images of all non-conjugated positive labels.
            image = [codes[add(mul(t, a), mul(u, d)), add(mul(t, b), mul(u, e))]
                     for t, u in forms]
            for conjugate, flip in product(range(2), repeat=2):
                g = {}
                for x in sorted(V):
                    j = x // 2
                    if conjugate and j != 25:
                        j = j % 5 + 5 * ((- (j // 5)) % 5)
                    y = image[j] ^ (x % 2) ^ flip
                    if y not in V:
                        break
                    g[x] = y
                else:
                    assert set(g.values()) == V
                    yield g


def check(path):
    single = {x for x in V if (x ^ 1) not in V}
    assert len(V) == 40 and len(single) == 12
    blocks = [[frozenset(x for x in V if (-1)**(x % 2) * sign(z, x // 2) == b)
               for b in (-1, 1)] for z in omega]
    crossings = 0
    for z, w in combinations(omega, 2):
        for X in blocks[z]:
            for Y in blocks[w]:
                assert (X & Y) and (X - Y) and (Y - X) and (V - (X | Y))
                crossings += 1
    blocks = {X for row in blocks for X in row}
    assert len(blocks) == 52 and crossings == 1300
    assert all(sum(x in X for X in blocks) == 25 for x in V)
    G = list(group())
    assert len(G) == 24
    for g in G:
        assert {g[x] for x in single} == single
        assert all(frozenset(g[x] for x in X) in blocks for X in blocks)

    # Radii >= 14029 imply that only exact matches of centers can give
    # a value <= 14053 on a block, since every mismatch costs >= 1081.
    weights = {X: len(X) + len(single & X) for X in blocks}
    h = {X: min(w, 52 - w) * c for X, w in weights.items()}
    assert min(h.values()) > 14053
    rows = total = 0
    with open(path) as fp:
        assert list(map(int, fp.readline().split())) == [12, *deleted, c]
        for line in fp:
            mask, r, n = map(int, line.split())
            assert 0 < mask < 2**40 - 1 and r >= 14029
            rows += 1
            total += n
            if r > 14053:
                continue
            X = {x for i, x in enumerate(sorted(V)) if mask >> i & 1}
            orbit = {frozenset(g[x] for x in X) for g in G}
            assert len(orbit) == n
            for Y in orbit:
                for Z in (Y, frozenset(V - Y)):
                    if Z in h:
                        h[Z] = min(h[Z], r)
    assert rows == 480070 and total == 11472372
    values = Counter((weights[X], h[X]) for X in blocks)
    assert values == {(20, 14053): 12, (25, 14029): 4,
                      (25, 14053): 24, (30, 14053): 12}
    degree = sum(h.values()) - 676*c
    assert degree == -96
    print("crossings", crossings, "group", len(G), "degree", degree)


if __name__ == "__main__":
    check(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).with_name("centers40.txt"))
