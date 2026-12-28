"""Rebuild all 28 FiveVerify input files in a temporary tree and compare bytes.

Run this script from any directory with Python 3 and a C++17 compiler.
No Lean build artifacts or generated controls in the source tree are changed.
The final counts come from an independent profile, not a Lean theorem.
"""

import filecmp
from pathlib import Path
from shutil import copyfile
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent


def packets(directory):
    return {p.name for pattern in ("five_row_*.bin", "five_verify_*.bin", "five_verify.txt")
            for p in directory.glob(pattern)}


def verify(tmp):
    work = tmp / "lean"
    work.mkdir()
    for name in ("FiveWords.lean", "five_witness.cpp", "five_verify.cpp",
                 "five_verify_row.cpp", "five_verify_common.py",
                 "five_verify.py", "five_verify_row.py"):
        copyfile(root / name, work / name)
    data = Path("p5/centers40.txt")
    (tmp / data).parent.mkdir(parents=True)
    copyfile(root.parent / data, tmp / data)

    def generate(script, *args):
        run([executable, "-B", script, *map(str, args)], cwd=work, check=True)

    generate("five_verify.py")
    for i in (0, 36):
        for j in range(i, 216, 36):
            generate("five_verify.py", i, j, 36, 36)
    generate("five_verify_row.py")
    files = packets(work)
    if len(files) != 28 or files != packets(root):
        raise ValueError(f"Generated {len(files)} files, differences {files ^ packets(root)}")
    for name in sorted(files):
        if not filecmp.cmp(root / name, work / name, shallow=False):
            raise ValueError(f"Changed packet {name}")
    print(f"Reproduced {len(files)} input files byte for byte.", flush=True)

    source = ((root / "five_witness.cpp").read_text().split("void check()")[0]
              + (root / "five_test_profile.cpp").read_text().split("void profile()")[0]
              + (root / "five_verify_count.cpp").read_text())
    exe = str(tmp / "count")
    run(["c++", "-std=c++17", "-O3", "-UNDEBUG", "-x", "c++", "-", "-o", exe],
        input=source, text=True, check=True)
    run([exe], cwd=work, check=True)


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        verify(Path(directory))
