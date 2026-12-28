"""Build in a fresh directory and audit every proof module."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import argparse
import hashlib
import os
import sys
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
os.chdir(root)
cli = argparse.ArgumentParser(description=__doc__)
mode = cli.add_mutually_exclusive_group()
mode.add_argument("--bound", action="store_true",
                 help="Build just the logarithmic bound and its proof dependencies")
mode.add_argument("--nonlifting", action="store_true",
                  help="Check the nonlifting supplement and its proof dependencies")
mode.add_argument("--compiled", action="store_true",
                 help="Also run the compiler-assisted finite checks after the kernel audit")
args = cli.parse_args()
focused = args.bound or args.nonlifting
# Keep the certificate tables and the C++ digit strings at the pinned revision.
external = {
    "p5/centers40.txt": "408e7a92d38b673dbd3d8aea1621acde8162a431ef4299a346f55db718423dfb",
    "p3/weights.txt": "d4d862fea1f528fc1745e4b1ae421b7eeaffa9f4cd4149d9f144624fcf40068d",
    "p2/centers.txt": "9456be615317c8b06c7ee22f40e1474f2367f5585c79e8bf15eec1652763ef49",
    "odd/q11.txt": "dfac3ccd02f022420d45cc2427d6bfeacf0f56d0d996edf2fec1b0654a16ad1c",
    "odd/q13.txt": "df5d2ae99726d26862a3187cb8b4efc86289bdda0fcb03a3458b2f45e5049c5c",
    "odd/q11.cpp": "6c2ac22da8616e8934d957b4e090049dbcf4755add551a4670f2685625833687",
    "odd/q13.cpp": "498ba510ef48edff43302b839e06f064594f514adce56450c9081ebed020fc36",
}

witnesses = {
    "table_count11.txt": "f5d02283d43e40b713a7c834179d925cee9eb5559bc84bc5ef4dad0af6f746e3",
    "table_count13.txt": "b5fe12053d857145e5f64fc274c70f0bee63458189d534184cfee93b9cf0d7d1",
}

def verify_inputs():
    if args.bound:
        return
    for name, digest in witnesses.items():
        if hashlib.sha256((root / name).read_bytes()).hexdigest() != digest:
            raise RuntimeError("Different orbit witness: " + name)
    for name, digest in external.items():
        src = root.parent / name
        if hashlib.sha256(src.read_bytes()).hexdigest() != digest:
            raise RuntimeError("Different input data: " + name)

def prepare_hints():
    """Reproduce large files omitted from the source archive, if missing.

    These files provide data for kernel-checked equalities and inequalities.
    The generators and their outputs supply no axioms.
    """
    cache = root / ".lake"
    cache.mkdir(exist_ok=True)
    def run_cpp(name, *args, stdout=None):
        exe = cache / name
        subprocess.run(["c++", "-O3", "-std=c++17", name + ".cpp", "-o", exe], check=True)
        subprocess.run([exe, *args], check=True, stdout=stdout)
    if not (cache / "three-routes.bin").is_file() or any(
            not (cache / f"three-routes-{i}.bin").is_file() for i in range(351)):
        run_cpp("three_test_routes")
    if not (cache / "three-pairs.txt").is_file() or any(
            not (cache / f"three-pairs-{i}.bin").is_file() for i in range(7)):
        tmp = cache / "three-pairs.tmp"
        with tmp.open("wb") as target:
            run_cpp("three_split", "--pairs", stdout=target)
        tmp.replace(cache / "three-pairs.txt")
        run_cpp("three_test_pairs")
    for p in (11, 13):
        if not (root / f"table_squares{p}.bin").is_file():
            subprocess.run([sys.executable, "table_squares.py", str(p)], check=True)


verify_inputs()
if not focused:
    prepare_hints()
sources = {p.stem: p.read_bytes() for p in root.glob("*.lean")}
imports = {m: re.findall(r"^import +(\w+) *$", src.decode(), re.M) for m, src in sources.items()}
modules = set(sources) - {"Audit"}
if set(imports["Audit"]) != modules:
    raise RuntimeError("Audit.lean must import every proof module")
listed = re.search(r"let files := #\[([^\]]*)\]", sources["Audit"].decode())
if set(re.findall(r"\x60(\w+)", listed[1])) != modules:
    raise RuntimeError("Audit.lean must inspect every proof module")

if focused:
    entry = "LogBound"
    if args.nonlifting:
        entry = "Verify"
        supplement = root.parent / "nonlifting" / "Verify.lean"
        sources[entry] = supplement.read_bytes()
        imports[entry] = re.findall(r"^import +(\w+) *$", sources[entry].decode(), re.M)
    needed = set()
    pending = [entry]
    while pending:
        m = pending.pop()
        if m not in needed:
            needed.add(m)
            pending.extend(imports[m])
    audit = sources["Audit"].decode()
    template = audit[audit.index("import Lean.Util.CollectAxioms"):]
    audit = f"import {entry}\n" + template.replace(
        listed[1], ", ".join(chr(96) + m for m in sorted(needed)))
    if args.bound:
        audit += "\n#check FP.Sample.logarithmic_bound\n#print axioms FP.Sample.logarithmic_bound\n"
    sources = {m: sources[m] for m in needed}

# Keep expensive reductions from competing with one another. Do this
# in the scheduler, without adding artificial import dependencies.
def large(m):
    return m.startswith(("SevenBatch", "FiveVerifyCase", "FiveVerifyRow",
                         "FiveTripleRows", "ThreeSquareSheet", "ThreeSquareMixed",
                         "ThreeTest", "TableCrit", "TableSquares", "TableRep",
                         "TableResidualData", "TableResidualOne", "ThreePairReduce"))

def lean(*args):
    return subprocess.run(["sh", "lean-local.sh", *args], text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

def source_path(m):
    if args.nonlifting and m == "Verify":
        return supplement
    return root / (m + ".lean")

def build(m):
    src = source_path(m)
    if sources[m] != src.read_bytes():
        raise RuntimeError("Edited while running: " + m)
    flags = ["-R", str(src.parent)] if src.parent != root else []
    if m == "SevenBatch01":
        # This kernel reduction exceeds the default 4700 MiB limit.
        flags.extend(["-M", "6400"])
    result = lean("-DwarningAsError=true", "-o", str(work / (m + ".olean")),
                  *flags, os.path.relpath(src, root))
    if result.returncode:
        raise RuntimeError(m + ".lean\n" + result.stdout)
    return result.stdout

with tempfile.TemporaryDirectory(prefix="fp-lean-") as temp:
    work = Path(temp)
    os.environ["LEAN_PATH"] = temp
    print(lean("--version").stdout.strip(), flush=True)
    done = set()
    jobs = int(os.environ.get("FP_JOBS", 2))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        active = {}
        while done != set(sources):
            for m in sorted(set(sources) - done - set(active), key=lambda m: (not m.startswith("Seven"),m)):
                if len(active) >= jobs:
                    break
                if large(m) and any(large(task) for task in active):
                    continue
                if set(imports[m]).issubset(done):
                    active[m] = pool.submit(build, m)
            if not active:
                raise RuntimeError("Unresolved dependencies or import cycle")
            wait(active.values(), return_when=FIRST_COMPLETED)
            for m in list(active):
                if active[m].done():
                    log = active.pop(m).result()
                    print("PASS", m + ".lean", flush=True)
                    if log:
                        print(log.strip(), flush=True)
                    done.add(m)
    if focused:
        path = work / (entry + "Audit.lean")
        path.write_text(audit)
        result = lean("-DwarningAsError=true", str(path))
        if result.returncode:
            raise RuntimeError(result.stdout)
        print(result.stdout.strip())
    elif set(sources) != {p.stem for p in root.glob("*.lean")}:
        raise RuntimeError("Set of sources changed during build")
    for m in sorted(sources):
        if sources[m] != source_path(m).read_bytes():
            raise RuntimeError("Source changed during build: " + m)
    if args.compiled:
        subprocess.run([sys.executable, "compiled/check.py"], check=True)
    verify_inputs()
    print("Source SHA-256")
    for m in sorted(sources):
        print(hashlib.sha256(sources[m]).hexdigest(), m + ".lean")

