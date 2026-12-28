"""Regenerate the sparse input packets for FiveVerifyProved.lean.

With no arguments generate all 16 oriented masks for families 0,26,28.
A list of family indices restricts the generation to those families.
"""
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from five_verify_common import codes,switches

root = Path(__file__).resolve().parent

def generate(exe,i,g,b):
    ans = subprocess.check_output([exe,str(i),str(g),str(b)],cwd=root,text=True).splitlines()
    x=int(ans[0])
    rows=sorted(tuple(map(int,v.split())) for v in ans[1:])
    source,bits=[],[]
    for _,w,_ in rows:
        k=w&0x7fffffff
        if k==0x7fffffff:k=480070*24
        source.append(k//24)
        bits.append((codes[k%24]+32*(w>>31))<<50)
    assert len(rows)<=131072
    controls,path=switches(source,bits,17)
    with (root/f"five_row_{x}.bin").open("wb") as f:
        for i,v in enumerate(controls):
            if v:
                f.write(i.to_bytes(3,"little"))
                f.write(v.to_bytes(3,"little"))
        f.write((2**24-1).to_bytes(3,"little"))
        for v in path:
            f.write(v.to_bytes(7,"little"))
        for i,_,entry in rows:
            f.write(i.to_bytes(3,"little"))
            f.write(entry.to_bytes(7,"little"))
    print("Oriented mask",x,"uses",len(rows),"witness lanes",flush=True)

source=(root/"five_witness.cpp").read_text().split("void check()")[0]
with TemporaryDirectory() as tmp:
    exe=str(Path(tmp)/"five_row")
    subprocess.run(["c++","-std=c++17","-O3","-UNDEBUG","-Wall","-x","c++","-","-o",exe],
       input=source+(root/"five_verify_row.cpp").read_text(),text=True,check=True)
    fields=next(int(l.split()[-1],16) for l in (root/"FiveWords.lean").read_text().splitlines()
                if l.startswith("def actionsWord "))
    def transform(v,g):
        return sum(((v >> ((fields>>(6*(40*g+k)))&63))&1)<<k for k in range(40))
    rows=(root.parent/"p5"/"centers40.txt").read_text().splitlines()[1:]
    for i in (list(map(int,sys.argv[1:])) or [0,26,28]):
        v=int(rows[i].split()[0])
        seen=set()
        for g in range(24):
            w=transform(v,g)
            if w in seen: continue
            seen.update([w,w^((1<<40)-1)])
            for b in [0,1]:
                generate(exe,i,g,b)
