import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"..")))
from sketch_it import *
b=solve.Box()
def sw(f): fs=fang_solid(f); return join([turned(fs,a) for a in np.arange(0,80,1)])
for f in [k+str(x)+str(y) for k in "Ls" for y in range(3) for x in range(5) if not (k=="L" and (y==0 or x==2))]:
    m_=sw(f); e,c,arc=solve.fang(f); w=[];bad=[]
    for n in solve.PIECES:
        for k,(m,h,M,t) in enumerate(b.P[n]):
            touch=(m&(e|arc)) or (m&c and not h&c)
            v=max(clash(m_,s) for s,_ in seated(n,M,t))
            cells=[(x,y,z) for x in range(5) for y in range(3) for z in range(2) if m&solve.bit(x,y,z)]
            if touch and v<12: w.append((n,k,cells,round(v,1)))
            if not touch and v>.3: bad.append((n,k,cells,round(v,1)))
    print(f,len(w),w[:3],len(bad),bad[:3])
