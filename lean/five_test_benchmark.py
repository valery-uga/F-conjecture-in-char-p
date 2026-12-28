"""Measure the marginal kernel cost of a 480,046-lane exact distance test.

Run after building FiveTestPacked.lean.  Uses the same strict compiler as
the rest of the project, no native_decide.  This is a throughput benchmark
for lower bounds only. Queries for which a price witness is needed would
add a separate cost.
"""
from pathlib import Path
import os
import resource
import subprocess
import time

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
os.environ.setdefault("LEAN_PATH",str(ROOT/".lake/build/lib/lean"))
def run(n):
    theorem = ["import FiveTestPacked", "open FP.Five FP.Five.Test"]
    for j in range(n):
        # 40-bit queries chosen independently of the input masks.
        x = ((j + 1) * 646300619219) % (1 << 40)
        theorem.append(f"example : allFar rows.2 480046 {x} 6534 := by decide +kernel")
    start = time.perf_counter()
    def cpu():
        r = resource.getrusage(resource.RUSAGE_CHILDREN)
        return r.ru_utime + r.ru_stime
    old = cpu()
    subprocess.run(["sh","lean-local.sh","-DwarningAsError=true","--stdin"],
                   text=True,input="\n".join(theorem)+"\n",check=True)
    elapsed = time.perf_counter()-start
    c = cpu() - old
    print(f"{n} scans, {n*480046:,} distances in {elapsed:.3f} s, {c:.3f} CPU s",flush=True)
    return c
baseline = run(0)
sample = run(48)
if sample > baseline:
    print(f"{48*480046/(sample-baseline):,.0f} distances per marginal CPU second")
