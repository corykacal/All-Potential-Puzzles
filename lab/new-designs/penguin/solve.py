"""The belly of the penguin. One move = one block, slid as far and round as many corners as you like.
Prints the numbers quoted in note.md. Usage: python3 solve.py"""
import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")))
from sketch import explore, careless
SHAPE=[".####.","######","######",".####.","..##.."]
W,H=6,5; BAD={(x,y) for y in range(H) for x in range(W) if SHAPE[y][x]=="."}
SIZE={"G":(2,2),"h":(2,1),"v":(1,2),"o":(1,1)}
def cells(t,p): w,h=SIZE[t]; return {(p[0]+i,p[1]+j) for i in range(w) for j in range(h)}
OK={t:{(x,y) for x in range(W) for y in range(H) if x+SIZE[t][0]<=W and y+SIZE[t][1]<=H and not cells(t,(x,y))&BAD} for t in SIZE}
CELL={(t,p):frozenset(cells(t,p)) for t in SIZE for p in OK[t]}
def read(rows):
    at={}
    for y,r in enumerate(rows):
        for x,c in enumerate(r):
            if c not in "._": at.setdefault(c,[]).append((x,y))
    s=[]
    for c,v in at.items():
        x=min(a for a,_ in v); y=min(b for _,b in v); w=max(a for a,_ in v)-x+1; h=max(b for _,b in v)-y+1
        s.append(({(2,2):"G",(2,1):"h",(1,2):"v",(1,1):"o"}[w,h],(x,y)))
    return tuple(sorted(s))
def moves(s):
    full=set().union(*(CELL[b] for b in s)); out=[]
    for i,(t,p) in enumerate(s):
        rest=full-CELL[t,p]; seen={p}; st=[p]
        while st:
            x,y=st.pop()
            for q in((x+1,y),(x-1,y),(x,y+1),(x,y-1)):
                if q not in seen and q in OK[t] and not CELL[t,q]&rest: seen.add(q); st.append(q); out.append(((t,p,q),tuple(sorted(s[:i]+((t,q),)+s[i+1:]))))
    return out
def goal(s): return ("G",(2,3)) in s
def show(s):
    g=[list(r.replace("#","_")) for r in SHAPE]; n=0
    for t,p in s:
        ch="G" if t=="G" else chr(97+n); n+=t!="G"
        for x,y in CELL[t,p]: g[y][x]=ch
    return ["".join(r) for r in g]
LEVELS={"warm up":["..GG..".replace("..GG..","._GG_."),"aaGGbb","c____d","c____d".replace("c____d",".____."),"..__.."],
 "main":["._GG_.","aaGGbb","___fcc",".ddf_.","..ee.."],"hard":["._GG_.","aaGGbb","cc_dd_","._fee.","..f_.."],"tight":["._GG_.","aaGGcd","_ebbcd",".efg_.","..fg.."]}
LEVELS["warm up"]=["._GG_.","aaGGbb","__ccdd",".____.","..__.."]
def report(name,s,body=None):
    x=explore(s,moves,goal); E,far=x["_edges"],x["_far"]; path=[s]
    while not goal(path[-1]): path.append(min((t for _,t in E[path[-1]]),key=far.get))
    dec=sum(sum(far.get(t,99)>=far[p] for _,t in E[p])>=2 for p in path[:-1])
    print("\n%s: shortest %d slides, %d positions, %.1f choices each, %d dead ends, %d shortest solutions, farthest position %d slides away"%(name,x["shortest"],x["states"],x["branching"],x["dead"],x["shortest_solutions"],x["hardest"]))
    print("  steps with at least two moves that do not help:",dec,"| random play, median slides:",careless(s,moves,goal,tries=60))
    print("  slides needed with one light block taken out:",[explore(tuple(b for b in s if b is not q),moves,goal)["shortest"] for q in s if q[0]!="G"])
    def down(s):      # shove the heart down whenever it can go, otherwise play at random
        import random; r=random.Random(5); res=[]
        for _ in range(60):
            c,n=s,0
            while not goal(c) and n<20000:
                o=E[c]; g=[t for (k,p,q),t in o if k=="G" and q[1]>p[1]]; c=r.choice(g or [t for _,t in o]); n+=1
            res.append(n)
        return sorted(res)[30]
    print("  always push the heart down when it can move down, else random, median slides:",down(s))
    if body:
        W=[(goal(u),)+body.weight(u)[1:] for u in E]; g=[w for w in W if w[0]]; n=[w for w in W if not w[0]]
        import math; L=sorted(math.degrees(math.atan2(abs(w[1]),-w[2])) for w in g)
        print("  centre of weight against the centre of the round bottom: solved %.1f to %.1f mm (below), all %d other positions %.1f to %.1f mm (above)"%(min(w[2] for w in g),max(w[2] for w in g),len(n),min(w[2] for w in n),max(w[2] for w in n)))
        print("  lean when solved: median %.0f, worst %.0f degrees. Resting angles of 200 unsolved positions:"%(L[len(L)//2],L[-1]),sorted({round(a) for u in list(E)[::max(1,len(E)//200)] if not goal(u) for a in body.rests(u)}))
    return path
if __name__=="__main__":
    import body
    print("body without blocks %.0f g, heart block %.0f g, light block %.1f g"%(body.FIX[0],body.BC["G"][0],body.BC["h"][0]))
    for k,v in LEVELS.items():
        p=report(k,read(v),body)
        if k=="main":
            for a,b in zip(p,p[1:]):
                (t,q),=set(a)-set(b); (_,w),=set(b)-set(a); print("   ",{"G":"heart","h":"lying block","v":"standing block"}[t],"column %d row %d"%(q[0]+1,q[1]+1),"to column %d row %d"%(w[0]+1,w[1]+1))
            print("    end:"," / ".join(show(p[-1])), "centre %.1f %.1f"%body.weight(p[-1])[1:],"rests at",body.rests(p[-1]),"| start rests at",body.rests(p[0]))
