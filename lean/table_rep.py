"""Untrusted hints for TableRepHeight11 and TableRepHeight13.
Lean checks the costs against the signed centers and every height against
the digit from the original text tables. Only the checked literals are
needed when building the proofs.
"""
import argparse
from pathlib import Path

root = Path(__file__).resolve().parent


def values(p):
    n = 2 * (p + 1)
    full = (1 << n) - 1
    planes = [int(x, 16) for x in (root / f'table_count{p}.txt').read_text().splitlines()[:n]]
    digits = ''.join((root.parent / 'odd' / f'q{p}.txt').read_text().split())
    centers = []
    for z in range(p + 1):
        for sign in range(2):
            a = 0
            for j in range(p + 1):
                if z == j:
                    continue
                val = 1 if z == p else -1 if j == p else j-z
                s = sign ^ (pow(val, p//2, p) != 1)
                a |= 1 << (2*j + s)
            centers.extend([a, a ^ full])
    heights, costs = [], []
    count = getattr(int, 'bit_count', lambda x: bin(x).count('1'))
    for i, c in enumerate(digits):
        x = sum(((a >> i) & 1) << j for j, a in enumerate(planes))
        b = min(count(x), n - count(x), p//2 + 1 + min(count(x ^ y) for y in centers))
        h = (36 if p == 11 else 18)*b - int(c, 16)
        assert 0 <= h < 512 and 0 <= b < 16
        costs.append(b)
        heights.append(h)
    return costs, heights


def show(name, xs, bits):
    words = [hex(sum(((x >> j) & 1) << i for i, x in enumerate(xs))) for j in range(bits)]
    return f"def {name} : List Nat := [\n  " + ",\n  ".join(words) + "]\n"


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--check', action='store_true')
    args = ap.parse_args()
    for p in (11, 13):
        cost, h = values(p)
        result = "namespace FP.Table.RepHeight\n"
        result += show(f"r{p}", cost, 4) + show(f"repr{p}", h, 9 if p == 11 else 8)
        result += "end FP.Table.RepHeight\n"
        target = root / f'TableRepData{p}.lean'
        if args.check:
            if target.read_text() != result:
                raise SystemExit('Mismatched hints for order ' + str(p))
        else:
            target.write_text(result)
        print(p, len(h), max(h))

