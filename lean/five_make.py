"""Rebuild FiveWords.lean from the p5 sources, with no change to those sources."""
from pathlib import Path
from runpy import run_path
import sys
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
P5 = HERE.parent / "p5"
support = run_path(str(P5 / "support.py"))
labels = sorted(support["V"])
group = sorted(tuple(labels.index(g[x]) for x in labels) for g in support["group"]())
assert len(group) == len(set(group)) == 24
assert group[0] == tuple(range(40))
mul = [[group.index(tuple(g[h[x]] for x in range(40))) for h in group] for g in group]
inv = [row.index(0) for row in mul]
rows = [list(map(int, line.split())) for line in
        (P5/"centers40.txt").read_text().splitlines()[1:25]]

def pack(a, bits):
    result = 0
    for i, x in enumerate(a):
        assert 0 <= x < 1 << bits
        result |= x << (bits*i)
    return result

def apply(g, x):
    return pack([(x >> y) & 1 for y in g], 1)

orbit = [apply(g,x) for x,r,n in rows for g in group]
masks, price, witness = [], [], []
for l in range(52):
    s = (-1)**(l%2)
    z = l//2
    b = pack([int((-1)**(x%2)*support["sign"](z,x//2)==s) for x in labels],1)
    masks.append(b)
    candidates = [(rows[j//24][1],j) for j,x in enumerate(orbit) if x==b]
    candidates.extend((rows[j//24][1],j+576) for j,x in enumerate(orbit)
                      if x==b ^ ((1<<40)-1))
    p,k = min(candidates)
    price.append(p)
    witness.append(k)

def data(f,name,values,bits):
    print(f"def {name} : ℕ := {hex(pack(values,bits))}",file=f)

with (HERE/"FiveWords.lean").open("w") as f:
    print("""import FiveTable
/-! Numeric inputs from five_make.py. Family masks and radii are read in FiveTable. -/
namespace FP.Five
""",file=f)
    data(f,"labelsWord",labels,6)
    data(f,"actionsWord",[x for row in group for x in row],6)
    data(f,"productsWord",[x for row in mul for x in row],5)
    data(f,"inversesWord",inv,5)
    data(f,"singlesWord",[int(x^1 not in labels) for x in labels],1)
    data(f,"blocksWord",masks,40)
    data(f,"targetsWord",price,14)
    data(f,"witnessWord",witness,11)
    data(f,"orbitWord",orbit,40)
    print("end FP.Five",file=f)
print("Generated 24 permutations and",len(masks),"block witnesses")
