"""Check the exact estimates for the logarithmic construction. Use python3 -B."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, prod

if not __debug__:
    raise SystemExit("Run without -O so the assertions are checked.")


def graph(parts):
    # A path P_i or cycle C_i is recorded by the letter and its vertex count.
    edges, start = [], 0
    for kind, n in parts:
        edges.extend((j, j+1) for j in range(start, start+n-1))
        if kind == 'C':
            edges.append((start+n-1, start))
        start += n
    return edges


def shape(edges):
    # Components of a simple graph of maximum degree two, ignoring isolates.
    adj = {}
    for a, b in edges:
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    out = []
    while adj:
        todo, degrees = {next(iter(adj))}, []
        while todo:
            a = todo.pop()
            if a in adj:
                neighbors = adj.pop(a)
                degrees.append(len(neighbors))
                todo.update(neighbors)
        out.append(('P' if min(degrees) == 1 else 'C', len(degrees)))
    return tuple(sorted(out))


rows = {
    (('P', 5),): ((38, 44, 10, 0), F(18449, 8000)),
    (('C', 3), ('P', 2)): ((40, 32, 8, 0), F(2447, 1000)),
    (('P', 2), ('P', 4)): ((40, 56, 16, 0), F(9597, 4000)),
    (('P', 3), ('P', 3)): ((39, 55, 19, 1), F(72413, 32000)),
}
types = [('C', i) for i in range(3, 6)] + [('P', i) for i in range(2, 7)]
targets = set(rows) | {(('P', 2),)*4}
count = 0
for k in range(1, 6):
    for parts in combinations_with_replacement(types, k):
        edges = graph(parts)
        if len(edges) == 5:
            assert shape(edges) == parts
            assert any(shape(subset) in targets for subset in combinations(edges, 4))
            count += 1
assert count == 11
print(count, "five-edge graphs checked")


def moments(edges):
    n = 1 + max(max(e) for e in edges)

    def cost(w):
        return 2*sum(any(w[i] == w[j] == b for i, j in edges) for b in (1, -1))

    f = {w: cost(w) for w in product((1, -1), repeat=n)}

    def walsh(s):
        return F(sum(a*prod(w[i] for i in s) for w, a in f.items()), 2**n)

    raw = [sum(abs(walsh(s)) for s in combinations(range(n), j)) for j in range(7)]
    assert raw[1::2] == [0, 0, 0]
    return raw[::2]


beta, t, L, rho = map(F, ['.0105', '.0405', '.4', '.196'])
theta = L*t-beta
assert theta == F('.0057')
high, near = 2+rho/2, (3+rho)/2
assert high == F('2.098') and near == F('1.598')
lo3, hi3, lo4, hi4, lo5 = map(F, ['.486', '.514', '.234', '.266', '.105'])
moment4 = 16*(hi4-F(1, 4))/4
assert moment4 == F('.064')
for parts, (row, lower) in rows.items():
    c, a, b, e = moments(graph(parts))
    assert (16*c, 16*a, 16*b, 16*e) == row
    assert c-a*beta-b*moment4-e == lower > high+4*t
    print('Walsh*16', row, 'lower bound', lower)

assert 4*(1-beta)-6*hi4 > F('2.36') > high+4*t
assert 2-2*t > near and 2-hi4-3*t > near
assert 2*lo3-hi4-2*t > near-1
assert (1-beta-t)**2 == F('.900601')


def cap(k):
    res = F('2.1')*k*(1+beta+2*(hi3-hi4)+(k-1)*hi4)
    assert res == F('.5586')*k*k+F('2.60505')*k
    return res


assert cap(8) < ((1-beta-t)*8)**2
assert cap(7) < ((1-beta-t)*7+F('.114'))**2
assert F('.114') < 4*t
assert 3*(1-beta)-hi3-hi4 == F('2.1885') > high+2*t
assert lo5 > 2*t
go, gc = 4*L*t, theta+2*L*t
assert go == F('.0648') and gc == F('.0381')
assert 3*go < rho and go+2*gc == F('.141') < rho-2*beta
assert 3*go/2+2*t < lo4
assert 5*L == 2 and 2-3*L == F('.8')
assert go+2*gc < 2*F('.084')-2*beta == F('.147') and t+F('.084') < lo4
assert 1-beta-(near-1) > t and lo3 > 3*t
print("Graph and correction bounds passed.")

# All bounds below are uniform once q reaches the indicated threshold.
q = 140_000_000
assert sum(F(25**i, factorial(i)) for i in range(60)) > 420*q
assert (2*25/beta**2+1)/q < F('.00325')
assert 11800**2 < q and 40**5 < q
err = F('.0002')
for j, tol, v, lower in [(3, '.014', '.76', '2.24'), (4, '.016', '.50', '4.43'),
                         (5, '.020', '.50', '6.92')]:
    a = F(4, 2**j)
    quartic = comb(j, 4)
    bound = a*(F(j+comb(j, 2)*(j-2)+quartic*(1+j-4), q)+F(2*quartic, 11800))
    assert bound < err
    assert a+err < 1 and (a+err)*(2-a-err) < F(v)
    x = F(tol)-err
    ratio = x**2/(beta**2*(F(v)+2*x/3))
    assert ratio >= F(lower) >= j-1+F(1, 5)
    print("j =", j, "deviation", x, "exponent ratio", ratio)

# log(2)>1/2 and m>=8 log(q) give q^2 2^(1-m) < 2/q^2.
assert 2/beta**2 > 8 and F(2, q**2) < F(1, 10**6)
total = F('.00325')+F(1, 420)+F(8+16+32, 420**2*40)+F(1, 10**6)
assert total < theta/(1+theta)
print("Upper bound", total, "is below", theta/(1+theta))
