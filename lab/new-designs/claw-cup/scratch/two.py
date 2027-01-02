import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"..")))
import solve; from solve import *
# classes depend only on how many teeth a piece must cover: 36, 90, 160, 232 degrees stand for 0-1, 1-2, 2-3, 3-4
seen=set(); res=[]
for k in itertools.product((0,1),repeat=5):
    c=min(min(k[i:]+k[:i],k[::-1][i:]+k[::-1][:i]) for i in range(5))
    if c in seen: continue
    seen.add(c)
    for a in (24,60,108,156):
        for b in (24,60,108,156):
            bd=Board(c,(a,),(b,)); st,n,dist=bd.hardest()
            if n: 
                r=explore(st,bd.moves,won); res.append((n,r["states"],r["branching"],r["goals"],r["shortest_solutions"],c,a*1.5,b*1.5))
for r in sorted(res,reverse=True)[:12]: print(r)
print(len(res))
