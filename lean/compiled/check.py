"""Build the compiler-assisted checks on top of the kernel-only project.

Called by check.py --compiled with LEAN_PATH pointing at fresh modules.
The only native code loaded into Lean comes from the pinned Lean compiler
applied to the indicated Lean sources in this build directory.
"""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
os.chdir(root)
out = Path(os.environ["LEAN_PATH"]).resolve()
(out / "compiled").mkdir(exist_ok=True)
prefix = Path(subprocess.check_output(["sh", "lean-local.sh", "--print-prefix"], text=True).strip())
suffix = ".dylib" if sys.platform == "darwin" else ".so"

def run(cmd, **kwargs):
    subprocess.run(list(map(str, cmd)), check=True, **kwargs)

def prepare():
    # Generate indices only. The verified Lean checker recomputes prices.
    if not Path("compiled/five_hints.bin").exists():
        code = Path("five_witness.cpp").read_text().split("void check()")[0]
        code += Path("compiled/five_hints.cpp").read_text()
        exe = out / "compiled/five_hints"
        run(["c++", "-std=c++17", "-O3", "-UNDEBUG", "-x", "c++", "-", "-o", exe],
            input=code, text=True)
        run([exe])
    if not Path("compiled/five_hints.txt").exists():
        encode = out / "compiled/five_text"
        run(["c++", "-std=c++17", "-O3", "-UNDEBUG", "compiled/five_text.cpp", "-o", encode])
        run([encode])

def build():
    src = {p.stem: p.read_bytes() for p in Path("compiled").glob("*.lean")}
    dep = {m: set(re.findall(r"^import +compiled\.(\w+) *$", data.decode(), re.M))
           for m, data in src.items()}
    # Load generated code for the few large exhaustive evaluations.
    loaders = {"ThreeRun": ["ThreeCheck"],
               "FiveSweepRun": ["FiveSweepCore"],
               "FivePairRun": ["FivePopFast", "FivePairFast"]}
    libs = {lib for chain in loaders.values() for lib in chain}
    done = set()
    while set(src) != done:
        ready = sorted(m for m in set(src) - done if dep[m] <= done)
        if not ready:
            raise RuntimeError("Unresolved imports " + str(set(src)-done))
        for m in ready:
            path = Path("compiled") / (m + ".lean")
            if src[m] != path.read_bytes():
                raise RuntimeError(f"Edited during build {m}")
            target = out / "compiled" / m
            print("Building", path, flush=True)
            cmd = ["sh", "lean-local.sh", "-DwarningAsError=true",
                   "-o", target.with_suffix(".olean")]
            if m in libs:
                cmd.extend(["-c", target.with_suffix(".c")])
            if m in loaders:
                library = target.with_suffix(suffix)
                cfiles = [target.with_name(lib).with_suffix(".c") for lib in loaders[m]]
                run([prefix / "bin/leanc", "-DLEAN_EXPORTING", "-O3", "-shared",
                     *cfiles, "-o", library])
                cmd.append(f"--plugin={library}=initialize_compiled_{loaders[m][-1]}")
            run(cmd + [path])
            done.add(m)
            print("PASS", path, flush=True)
    if src != {p.stem: p.read_bytes() for p in Path("compiled").glob("*.lean")}:
        raise RuntimeError("Compiler-assisted sources changed during build")
    for m in sorted(src):
        print(hashlib.sha256(src[m]).hexdigest(), "compiled/" + m + ".lean")

if __name__ == "__main__":
    prepare()
    build()

