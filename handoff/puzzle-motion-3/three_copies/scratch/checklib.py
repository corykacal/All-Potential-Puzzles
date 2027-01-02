import sys, runpy, subprocess
from pathlib import Path
root=Path(sys.argv[1]); listing=Path(sys.argv[2]).read_text(encoding='utf-8').splitlines()
new=['research/universal/three_copies.md','proofs/ThreeCopies.lean','lab/three_copies.py','lab/test_three_copies.py']
files=sorted({p for p in listing if (root/p).is_file()}|set(new))
missing=[p for p in listing if not (root/p).is_file()]
print('listed',len(listing),'present',len(files),'missing',len(missing),missing[:5])
class Out: pass
def run(cmd,**k):
    assert cmd[:2]==['git','ls-files'],cmd
    o=Out(); o.stdout='\n'.join(files)+'\n'; o.returncode=0; return o
subprocess.run=run
sys.path.insert(0,str(root/'lab'))
sys.argv=['index.py']+sys.argv[3:]
runpy.run_path(str(root/'lab/index.py'),run_name='__main__')
