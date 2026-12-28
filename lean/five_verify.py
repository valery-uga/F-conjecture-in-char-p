"""Generate packed controls for one rectangle of the pair proof.

With no arguments, rebuild five_verify.txt for FiveVerifySquare.lean.
With arguments U V M N, rebuild the M-by-N rectangle starting at U,V.
The controls used in FiveVerifyRectangle.lean have M=N=36 and
U in {0,36}, V in {0,36,72,108,144,180}, U<=V.

This program generates data only. FiveVerify*.lean proves in the kernel
that arbitrary settings select actual centers, and verifies the prices
using the original file. All positions count from zero.
"""
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from five_verify_common import codes,switches

root = Path(__file__).resolve().parent
wide = len(sys.argv) > 1
a,h,rows,cols = map(int,sys.argv[1:]) if wide else (0,0,24,24)
if not (0 <= a < a+rows <= 480070 and 0 <= h < h+cols <= 480070 and rows*cols*96 <= 131072):
    raise ValueError("Rectangle outside the table or too large for a packet")
args=list(map(str,[a,h,rows,cols]))
source = (root/"five_witness.cpp").read_text().split("void check()")[0]
with TemporaryDirectory() as tmp:
    exe = str(Path(tmp)/"five_verify")
    subprocess.run(["c++","-std=c++17","-Wall","-O3","-UNDEBUG","-x","c++","-","-o",exe],
                   input=source+(root/"five_verify.cpp").read_text(), text=True,check=True)
    result = subprocess.check_output([exe,*args],cwd=root,text=True).splitlines()
d=17 if wide else 16
n=1<<d
y=list(map(int,result[:48*cols]))
ans=[tuple(map(int,line.split())) for line in result[48*cols:]]
assert len(ans)==rows*48*cols <= n//2
if wide:
    permutation=[48*j+g for g in range(48) for j in range(cols)]
    y=[y[k] for k in permutation]
    ans=[ans[i*48*cols+k] for i in range(rows) for k in permutation]
# For wide packets the five low signed-permutation controls select
# successive actions 1,2,1,4,10 instead of choosing from 24 full images.
source,bits=[],[]
for i in range(rows):
    for f in (0,1):
        for a in ans[i*48*cols:(i+1)*48*cols]:
            k=a[f]&0x7fffffff
            if k==0x7fffffff: k=480070*24
            source.append(k//24)
            bits.append(((codes[k%24] if wide else k%24)+32*(a[f]>>31))<<(3*d-1))
controls,bits = switches(source,bits,d)
if wide:
    with (root/("five_verify_"+"_".join(args)+".bin")).open("wb") as f:
        for i,v in enumerate(controls):
            if v:
                f.write(i.to_bytes(3,"little"))
                f.write(v.to_bytes(3,"little"))
        f.write((2**24-1).to_bytes(3,"little"))
        for v in bits+y:
            f.write(v.to_bytes(7,"little"))
else:
    with (root/"five_verify.txt").open("w") as f:
        for word in [controls,bits,y]:
            print(len(word),file=f)
            for i,v in enumerate(word):
                assert 0 <= v < 2**56
                if v: print(i,v,file=f)
print("Routing",len(set(source)),"source rows to",len(ans)*2,"price witnesses")
