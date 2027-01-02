import sys,time
sys.path.insert(0,'/tmp/w/work_G/lab')
import raw_types as R, raw_types_puzzles as P
for p in P.sample():
    try:
        g=R.Graph(p); goals=[i for i in range(g.n) if g.goal[i]]; b=R.spread(g.into,goals)
        if b[0] is None or p.known not in (None,b[0]) or '-a' in sys.argv: print(p.name,g.n,b[0],p.known, max(filter(lambda v:v is not None,b)))
    except Exception as e: print(p.name,'ERR',repr(e))
