"""Linear obstruction for the 27 finite labels, valid with or without an exterior.

Use Python 3.9 or newer. The field and unramified lifts use the same
relation u^3 = u - 1. Digits of a base-three integer give coefficients
of 1, u and u^2.
"""
from math import comb

if not __debug__:
    raise RuntimeError('Enable assertions.')


def lift(x):
    return x % 3, x // 3 % 3, x // 9


def code(digits):
    a, b, c = digits
    return a % 3 + 3*(b % 3) + 9*(c % 3)


def difference(a, b):
    return tuple((x-y) % 9 for x, y in zip(a, b))


def product(a, b):
    x, y, z = a
    s, t, u = b
    d, e = y*u + z*t, z*u
    return ((x*s-d) % 9, (x*t+y*s+d-e) % 9, (x*u+y*t+z*s+e) % 9)


def power(a, n):
    b = (1, 0, 0)
    for _ in range(n):
        b = product(b, a)
    return b


def error(z, i, sign):
    a, b = lift(z), lift(i)
    p = product(difference(a,b), power(difference(power(a,3), power(b,3)), 4))
    r = difference(p, lift(sign))
    assert all(x % 3 == 0 for x in r)
    return code(x//3 for x in r)


field = range(27)
mul = [[code(product(lift(a),lift(b))) for b in field] for a in field]
sub = [[code(difference(lift(a),lift(b))) for b in field] for a in field]
pw = [[code(power(lift(a),n)) for n in range(27)] for a in field]
inv = [pw[a][25] for a in field]
assert all(mul[a][inv[a]] == 1 for a in range(1,27))


def square_coefficients(i):
    # Square of the polynomial (t-i)^13 - t^13 over F_27.
    f = [mul[comb(13,j)%3][pw[sub[0][i]][13-j]] for j in range(13)]
    a = [0]*25
    for j in range(13):
        for k in range(13):
            a[j+k] = sub[a[j+k]][sub[0][mul[f[j]][f[k]]]]
    return a


def system():
    coeff = [square_coefficients(i) for i in field]
    for z in field:
        for sign in (1,2):
            H = [i for i in field if pw[sub[z][i]][13] == sign]
            assert len(H) == 13
            for i in H:
                row = [0]*524
                row[13*i:13*i+13] = pw[z][:13]
                # Free constants and the two variable directions on H.
                j = 351 + 3*(2*z+sign-1)
                a = inv[sub[z][i]]
                row[j:j+3] = [1,a,pw[a][3]]
                # Polynomial parts of t^(-k) times f_i(t)^2.
                for k in range(1,12):
                    h = 0
                    for m in range(24,k-1,-1):
                        h = sub[mul[h][z]][sub[0][coeff[i][m]]]
                    row[512+k] = h
                row.append(error(z,i,sign))
                yield row


def check():
    pivots = {}
    for n,row in enumerate(system(),1):
        while any(row):
            j = next(k for k,v in enumerate(row) if v)
            val = row[j]
            if j not in pivots:
                times = mul[inv[val]]
                pivots[j] = [times[x] for x in row]
                break
            times = mul[val]
            row = [sub[x][times[y]] for x,y in zip(row,pivots[j])]
    assert n == 702
    for end, expected in ((513,488),(524,499),(525,500)):
        rank = sum(j < end for j in pivots)
        assert rank == expected
        print(n,'rows,',end,'columns, rank',rank)
    assert 524 in pivots
    print('The common error column is independent.')


if __name__ == '__main__':
    check()
