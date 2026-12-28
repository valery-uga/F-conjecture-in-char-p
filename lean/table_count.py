"""Regenerate the two untrusted integer certificates for TableCount.lean.

Run with --check to compare without rewriting either text file. Generation
uses a C++17 compiler and the checked-out odd/q*.cpp sources to propose a
representative list. The Lean build only reads the text certificates and
verifies them independently. Neither Python nor C++ is part of that build.
"""

import argparse
from collections import Counter
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def masks(p):
    """Run the orbit expansion without entering the F-inequality loops."""
    source = (HERE.parent / "odd" / f"q{p}.cpp").read_text()
    source = source.split("int main()")[0] + """
int main(){
  symmetry();
  coefficients();
  for(int x:reps) cout<<x<<'\\n';
}"""
    with tempfile.TemporaryDirectory(prefix="table_count") as d:
        exe = Path(d) / "table_count"
        subprocess.run(
            ["c++", "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
            input=source.encode(),
            check=True,
        )
        return list(map(int, subprocess.check_output([exe]).splitlines()[1:]))


def pack(seq, width):
    return sum(x << (width * i) for i, x in enumerate(seq))


def permutations(p):
    def nonsquare(x):
        return pow(x, (p - 1) // 2, p) != 1

    def affine(a, b):
        return tuple(
            2 * ((a * i + b) % p if i < p else p) + (e ^ (i == p and nonsquare(a)))
            for i in range(p + 1) for e in (0, 1)
        )

    n = 2 * (p + 1)
    inv = tuple(
        2 * (p if i == 0 else 0 if i == p else pow(i, -1, p))
        + (e ^ nonsquare(-1 if i in (p, 0) else i))
        for i in range(p + 1) for e in (0, 1)
    )
    flip = tuple(i ^ 1 for i in range(n))
    identity = tuple(range(n))
    base = [affine(1, 1), affine(2, 0), inv, flip]

    def step(x, g):
        return tuple(g[i] for i in x)

    # The parent and depth witness reachability by the four generators.
    queue = [identity]
    found = {identity: (0, identity, 0)}
    for x in queue:
        for j, g in enumerate(base):
            y = step(x, g)
            if y not in found:
                found[y] = (found[x][0] + 1, x, j)
                queue.append(y)

    queue.sort(key=lambda x: pack(x, 5), reverse=True)
    assert queue[0] == identity
    num = {x: i for i, x in enumerate(queue)}
    aux = []
    for x in queue:
        depth, parent, j = found[x]
        successors = [num[step(x, g)] for g in base]
        aux.append(pack(successors + [num[parent], j, depth], 16))
    aff = [affine(a, b) for a in range(1, p) for b in range(p)]
    return queue, [
        pack((pack(x, 5) for x in queue), 140),
        pack(aux, 112),
        pack((pack(x, 5) for x in base), 140),
        pack((pack(x, 5) for x in aff), 140),
        pack((num[x] for x in aff), 16),
    ]


def certificate(p, page_size):
    rows = masks(p)
    group, data = permutations(p)
    n = 2 * (p + 1)
    assert len(group) % page_size == 0
    planes = [pack((x >> i & 1 for x in rows), 1) for i in range(n)]
    out = planes + data

    # A bit in any plane refers to one representative. The two equality
    # masks for each permutation also account for complementation.
    full = (1 << len(rows)) - 1
    counts = []
    for j in reversed(range(len(group))):
        diff = same = 0
        for k, i in enumerate(group[j]):
            change = planes[k] ^ planes[i]
            diff |= change
            same |= full ^ change
        for carry in (full ^ diff, full ^ same):
            i = 0
            while carry:
                if len(counts) == i:
                    counts.append(0)
                counts[i], carry = counts[i] ^ carry, counts[i] & carry
                i += 1
        if j % page_size == 0:
            out.extend(counts)

    freq = Counter(
        sum(((x >> j) & 1) << i for i, x in enumerate(counts))
        for j in range(len(rows))
    )
    assert sum(2 * len(group) // s * f for s, f in freq.items()) == 1 << n
    print(f"q={p}   {len(group)} permutations   {len(rows)} representatives", flush=True)
    return "".join(f"{x:x}\n" for x in out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for p, step in [(11, 240), (13, 273)]:
        path = HERE / f"table_count{p}.txt"
        content = certificate(p, step)
        if args.check:
            if path.read_text() != content:
                raise SystemExit(f"Certificate mismatch in {path}")
        else:
            path.write_text(content)
