"""Check the station and paired-gate lemmas with Lean 4.12 in memory.

Each module goes to Lean unchanged, with #print axioms appended. Only
the standard logical axioms are accepted for the listed conclusions.
"""
import argparse
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LOCAL = ROOT / '.puzzle_check' / 'bin' / 'lean.exe'
CLAIMS = {
    'Docking': ('criterion', 'countProduct', 'countSum'),
    'StationMemory': ('matchingMinimum', 'guessMinimum', 'deterministicMinimum'),
    'DockRank': ('rectangle', 'marked_bound', 'sharp', 'five_three', 'selected_only'),
    'GateTransport': ('matching', 'census', 'histogram'),
    'SliderRecovery': ('survive', 'samples', 'recovery', 'sharp'),
}
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}


def check(lean, module, claims):
    source = (ROOT / 'proofs' / (module + '.lean')).read_bytes()
    names = [f'{module}.{claim}' for claim in claims]
    queries = ''.join(f'\n#print axioms {name}\n' for name in names)
    run = subprocess.run([lean, '-j1', '--stdin'], cwd=ROOT, input=source + queries.encode(),
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = run.stdout.decode('utf-8')
    print(output, end='')
    if run.returncode:
        raise SystemExit(run.returncode)
    for name in names:
        prefix = rf"'{re.escape(name)}' "
        match = re.search(prefix + r'(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])',
                          output)
        if not match:
            raise SystemExit(f'Missing dependency report for {name}')
        unexpected = {a.strip() for a in (match[1] or '').split(',') if a.strip()} - STANDARD
        if unexpected:
            raise SystemExit(f'Unexpected axioms for {name} {sorted(unexpected)}')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean', default=str(LOCAL) if LOCAL.is_file() else shutil.which('lean'))
    args = p.parse_args()
    if not args.lean:
        p.error('Specify Lean 4.12 with --lean')
    for module, claims in CLAIMS.items():
        check(args.lean, module, claims)
    print(sum(map(len, CLAIMS.values())), 'conclusions checked')
