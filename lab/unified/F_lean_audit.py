"""Recompile the staged Lean files and list axioms of every CLAIMS entry (Lean 4.12.0, one thread).
usage: F_lean_audit.py <lean binary> <Puzzle Model root>"""
import ast, re, subprocess, sys, pathlib
lean, root = sys.argv[1], pathlib.Path(sys.argv[2])
tree = ast.parse((root/'lab/check_station.py').read_text(encoding='utf-8'))
C = next(ast.literal_eval(n.value) for n in tree.body if isinstance(n, ast.Assign) and getattr(n.targets[0],'id','')=='CLAIMS')
pre = {'PanelRanks':['UniversalPanel'], 'ShellLift':['SectionLinks'], 'StableRows':['ProjectionTrim']}
std = {'propext','Classical.choice','Quot.sound'}
for f in sorted((root/'proofs').glob('*.lean')):
    m = f.stem
    need = pre.get(m, [])
    if any(not (root/'proofs'/f'{p}.lean').exists() for p in need): print(m,'SKIP prerequisite not staged'); continue
    if m not in C: print(m, 'SKIP not in CLAIMS'); continue
    src = '\n'.join((root/'proofs'/f'{p}.lean').read_text(encoding='utf-8') for p in need+[m])
    src += ''.join(f'\n#print axioms {m}.{c}' for c in C[m]) + '\n'
    r = subprocess.run([lean,'-j1','--stdin'], input=src.encode(), stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    o = r.stdout.decode()
    used = set(a.strip() for g in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', o) for a in g.split(','))
    n = len(re.findall(r'depends? on (?:any )?axioms', o))
    print(f'{m}: exit {r.returncode}, {n}/{len(C[m])} claims reported, axioms {sorted(used)}, nonstandard {sorted(used-std)}, errors {len(re.findall("error:",o))}, sorry {"sorry" in o}', flush=True)
