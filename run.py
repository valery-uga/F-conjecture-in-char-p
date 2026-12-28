#!/usr/bin/env python3
"""Run the independent checks for fp2.tex and Supplements A and B from any working directory."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
TESTS = {
    'p2': [('check.py',), ('sign.py',)],
    'p3': [('verify.cpp', 'weights.txt'), ('nonlift.py',)],
    'p5': [('support.py', 'centers40.txt'), ('verify.cpp', 'centers40.txt')],
    'p7': [('check.py',)],
    'odd': [('tables.py',), ('q25.py',), ('q17.py',), ('q11.cpp',), ('q13.cpp',)],
    'asymptotics': [('check.py',)],
}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('groups', nargs='*', metavar='GROUP',
                        help='one or more of ' + ', '.join(TESTS) + ' (default all)')
    parser.add_argument('--python-only', action='store_true',
                        help='skip the four C++ enumerations')
    args = parser.parse_args()
    for group in args.groups:
        if group not in TESTS:
            parser.error('Unknown group ' + group)
    if sys.version_info < (3, 9) or not __debug__:
        parser.error('Use Python 3.9 or later with assertions enabled')
    with TemporaryDirectory(prefix='fp-') as build:
        for group in args.groups or TESTS:
            directory = ROOT / group
            for source, *data in TESTS[group]:
                cpp = source.endswith('.cpp')
                if cpp and args.python_only:
                    continue
                print(f'[{group}/{source}]', flush=True)
                if cpp:
                    compiler = shlex.split(os.environ.get('CXX') or 'c++')
                    exe = str(Path(build) / (group + '-' + Path(source).stem))
                    subprocess.run(compiler + ['-std=c++17', '-O3', '-UNDEBUG',
                                              source, '-o', exe], cwd=directory, check=True)
                    cmd = [exe]
                else:
                    cmd = [sys.executable, '-B', source]
                subprocess.run(cmd + data, cwd=directory, check=True)
    print('All requested verifications passed.')

if __name__ == '__main__':
    main()
