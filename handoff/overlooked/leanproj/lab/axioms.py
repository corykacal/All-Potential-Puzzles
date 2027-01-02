"""Build the Lean files and print the axioms under every main theorem.

index/lean.csv names the main theorems of each file. This program runs `lake build`, then loads each
built file and lets Lean list the axioms. It stops with an error if a named theorem does not exist
or if anything beyond propext, Quot.sound and Classical.choice appears. An unfinished proof would
show sorryAx.

    python -B lab/axioms.py                          all files, one line for each theorem
    python -B lab/axioms.py PuzzleLimits CircuitBox  these files only, after the whole build
    python -B lab/axioms.py --no-build --jobs 4      what was built before
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import os
import re
import shutil
import subprocess

import check_station as station

ROOT = station.ROOT
DEFINITION = re.compile(r'^(?:def|structure|inductive|abbrev)\s+', re.M)

# `#print axioms` cannot name a private theorem of another file. Its internal name can be built.
PRIVATE = '''run_cmd do
  let used ← Lean.collectAxioms (.num `_private.{module} 0 ++ `{name})
  Lean.logInfo m!"'{name}' depends on axioms: {{used.toList}}"
'''


def rows():
    """Lean file to the names of its main theorems."""
    with (ROOT / 'index/lean.csv').open(encoding='utf-8', newline='') as handle:
        return {row['file']: row['main'].split() for row in csv.DictReader(handle)}


def resolve(module, mains):
    """Full names of the theorems a row means, and the names that no theorem has.

    A row may leave out the namespace. `Module.name` wins. Otherwise every theorem
    with this ending is meant. A row of an unfinished file may name definitions."""
    declared, full, missing = station.theorems(DEFINITION.sub('theorem ', station.read(module))), [], []
    for main in mains:
        exact = f'{module}.{main}'
        found = [exact] if exact in declared else [
            name for name in declared if name == main or name.endswith('.' + main)]
        full += found
        if not found:
            missing.append(main)
    return list(dict.fromkeys(full)), missing


def audit(lean, module, mains):
    """Lines to print and the problems of one file."""
    if not station.path(module).is_file():
        return [], [f'{module}: no such Lean file']
    names, missing = resolve(module, mains)
    problems = [f'{module}: no theorem {name}' for name in missing]
    if not names:
        return [], problems or [f'{module}: lean.csv names no theorem']
    private = [name for name in names if re.search(
        rf'\bprivate theorem {re.escape(name.removeprefix(module + "."))}\b', station.read(module))]
    source = ('import Lean\n' if private else '') + f'import {module}\n' + ''.join(
        PRIVATE.format(module=module, name=name) if name in private else f'#print axioms {name}\n'
        for name in names)
    run = subprocess.run([lean, '-j1', '--stdin'], cwd=ROOT, input=source.encode(),
                         env=os.environ | {'LEAN_PATH': str(ROOT / '.lake/build/lib')},
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output, lines = run.stdout.decode('utf-8', 'replace'), []
    if run.returncode:
        problems.append(f'{module}: Lean stopped with exit code {run.returncode}\n{output.strip()}')
    for name in names:
        used = station.reported(name, output)
        if used is None:
            problems.append(f'{module}: no report for {name}')
            continue
        lines.append(f'{module}: {name} uses {", ".join(sorted(used)) or "no axioms"}')
        if used - station.STANDARD:
            problems.append(f'{module}: {name} uses {", ".join(sorted(used - station.STANDARD))}')
    return lines, problems


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('files', nargs='*', help='names of Lean files, all by default')
    parser.add_argument('--jobs', type=int, default=2, metavar='N', help='Lean processes to run together')
    parser.add_argument('--no-build', action='store_true', help='skip lake build')
    args = parser.parse_args()
    lean, lake = shutil.which('lean'), shutil.which('lake')
    if not lean or not lake:
        parser.error('lean and lake are not on the path. See guides/check_the_proofs.md')
    table = rows()
    if unknown := sorted(set(args.files) - set(table)):
        parser.error(f'No row in index/lean.csv for {unknown}')
    if not args.no_build and subprocess.run([lake, 'build'], cwd=ROOT).returncode:
        raise SystemExit('lake build failed')
    files = args.files or list(table)
    count, failures = 0, []
    with ThreadPoolExecutor(args.jobs) as pool:
        for lines, problems in pool.map(lambda file: audit(lean, file, table[file]), files):
            for line in lines:
                print(line, flush=True)
            count += len(lines)
            failures += problems
    if failures:
        raise SystemExit('FAILED\n' + '\n'.join(failures))
    print(f'{count} theorems in {len(files)} files. Nothing beyond {", ".join(sorted(station.STANDARD))}.')


if __name__ == '__main__':
    main()
