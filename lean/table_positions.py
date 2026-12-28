"""Report the zero-based orbit ranks needed in FP.Paper.PrimeTests.

Instrument a temporary copy of the original orbit expansion. The output is
an independent way to inspect the inputs, and is never imported as a proof.
"""
from pathlib import Path
import os
import subprocess
import tempfile

root = Path(__file__).resolve().parent.parent / "odd"
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

with tempfile.TemporaryDirectory() as temp:
    for q, leader, rank in [(11,1398101,3365), (13,22369621,31726)]:
        source = (root / f"q{q}.cpp").read_text()
        push = "reps.push_back(i);"
        done = "assert(reps.size()==digits.size());"
        assert source.count(push) == source.count(done) == 1
        source = source.replace(push, """if(pc(i)<=2 || find(H.begin(),H.end(),i)!=H.end())
            cout << i << " " << reps.size() << " " << v << endl;
        reps.push_back(i);""")
        source = source.replace(done,done + " exit(0);")
        cpp = Path(temp) / f"q{q}.cpp"
        exe = cpp.with_suffix("")
        cpp.write_text(source)
        subprocess.run([os.getenv("CXX","c++"), "-std=c++17", "-O3", str(cpp),
                        "-o", str(exe)], check=True)
        rows = subprocess.check_output([str(exe)], text=True).splitlines()
        assert rows == ["0 0 0", "1 1 0", "3 2 0", "5 3 0", f"{leader} {rank} 1"]
        print(f"q={q}: mask, index, correction")
        print(*rows, sep="\n")

