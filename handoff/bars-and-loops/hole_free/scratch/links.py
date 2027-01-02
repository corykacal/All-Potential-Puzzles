import re
from pathlib import Path
R=Path('/home/user/swarm/hole_free/scratch/copy')
def slug(h): return re.sub(r'[^\w\- ]','',h.strip().lower()).replace(' ','-')
for n in ('hole_free','hole_free_bars','hole_free_small','knot_cube'):
    f=R/'research/universal'/(n+'.md');t=f.read_text()
    for u in re.findall(r'\]\(([^)]+)\)',t):
        if u.startswith('http'): continue
        path,_,a=u.partition('#');g=(f.parent/path).resolve() if path else f
        ok=g.exists() and (not a or a in {slug(h) for h in re.findall(r'(?m)^#+ (.*)$',g.read_text())})
        print('ok ' if ok else 'BAD',n,u)
