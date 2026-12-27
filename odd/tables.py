"""Match the two attached tables with the digits actually used in the C++ proofs."""
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable assertions")
root = Path(__file__).resolve().parent
for q, n, top in [(11, 3412, 12), (13, 31882, 6)]:
    table = ''.join((root / f'q{q}.txt').read_text().split())
    code = (root / f'q{q}.cpp').read_text()
    raw = code.split('const string digits=', 1)[1].split(';', 1)[0]
    digits = ''.join(re.findall(r'"([0-9a-f]+)"', raw))
    assert len(table) == n and digits == table
    assert min(table) == '0' and max(map(lambda x: int(x, 16), table)) == top
    print(f'Order {q}: {n} matching digits, maximum {top}')
