"""Produce or independently compare the dense q=11 or 13 bitplanes.

Only the integer data are loaded by Lean. Lean verifies all invariances,
its comparisons against the orbit representatives, and the inequalities.
"""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def produce(p):
    source = (HERE.parent / "odd" / f"q{p}.cpp").read_text()
    source = source.split("int main()")[0] + r"""
int main(){
    symmetry();
    coefficients();
    cout.flush();
    vector<unsigned char> plane(N/8);
    for (int j=0;j<((n==24)?9:8);++j) {
      fill(plane.begin(),plane.end(),0);
      for(int i=0;i<N;++i){
          assert(h(i)>=0&&h(i)<(n==24?512:256));
          plane[i/8] |= ((h(i)>>j)&1) << (i%8);
      }
      fwrite(plane.data(),1,plane.size(),stdout);
    }
}"""
    with tempfile.TemporaryDirectory(prefix="table_squares") as d:
        exe = Path(d) / "table_squares"
        subprocess.run(
            ["c++", "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
            input=source.encode(),
            check=True,
        )
        header, data = subprocess.check_output([exe]).split(b"\n", 1)
        assert header.startswith(b"Orbits")
        assert len(data) == ((9 if p==11 else 8) << (2*(p+1)-3))
        return data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument('prime', type=int, choices=(11,13), nargs='?', default=11)
    args = parser.parse_args()
    path = HERE / f"table_squares{args.prime}.bin"
    content = produce(args.prime)
    if args.check:
        if path.read_bytes() != content:
            raise SystemExit(f"Certificate mismatch in {path}")
    else:
        path.write_bytes(content)

