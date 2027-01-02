"""Shy Turtle: four legs in four slot mazes, one shared distance out. Run: python3 -B solve.py"""
import sys, random; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")))
from sketch import explore, careless
from collections import deque
import heapq
C,L,E=4,3,5      # maze columns 0..3, maze rows 0..3, straight lane = column 4, rows 0..5 (5 = fully out)
NAMES=["front left","front right","back left","back right"]
def leg(start,v,s):
    f=lambda t:{tuple(map(int,x.split(","))) for x in t.split()}
    return dict(start=start,v=f(v),s=f(s))     # v: slot from row l to l+1 in column c; s: slot from column c to c+1 in row l
BOARDS={
 "A":[leg(2,"2,0 3,0","2,1"),leg(1,"2,0 2,1 2,2 3,0 3,1 3,2","1,0 1,1 2,3"),leg(1,"0,0 0,1 0,2 2,1 3,0","0,0 0,2 1,2 2,1"),leg(2,"1,0 2,1 3,0 3,1 3,2","1,0 1,1 2,2")],
 "B":[leg(0,"2,0 3,0","0,0 1,0 2,1"),leg(1,"2,0 2,1 3,0 3,1","1,0 1,1 2,2"),leg(1,"2,0 2,1 3,0","1,0 1,1 2,1"),leg(2,"1,0 2,1 2,2 3,0 3,1 3,2","1,0 1,1 2,3")],
 "C":[leg(0,"1,0 2,0 2,1 3,0 3,1","0,0 1,1 1,2 2,0"),leg(2,"1,0 1,1 2,1 3,0","1,0 1,2 2,1 2,2"),leg(0,"1,0 2,1 2,2 3,0 3,1 3,2","0,0 1,1 2,3"),leg(1,"1,0 2,0 3,0","0,0 1,0 2,1")],
}
def rules(B):
    up=lambda i,c,h: h<E if c==C else (c,h) in B[i]["v"]
    side=lambda i,c,h: h==0 if c==C-1 and h==0 else (c,h) in B[i]["s"]
    def moves(s):
        h,c=s[0],s[1:]; k=h
        while k<E and all(up(i,x,k) for i,x in enumerate(c)): k+=1; yield ("all out to %d"%k,(k,)+c)
        k=h
        while k>0 and all(up(i,x,k-1) for i,x in enumerate(c)): k-=1; yield ("all in to %d"%k,(k,)+c)
        for i,x in enumerate(c):
            y=x
            while y<C and side(i,y,h): y+=1; yield ("%s to column %d"%(NAMES[i],y),s[:i+1]+(y,)+s[i+2:])
            y=x
            while y>0 and side(i,y-1,h): y-=1; yield ("%s to column %d"%(NAMES[i],y),s[:i+1]+(y,)+s[i+2:])
    return moves
goal=lambda s: s[0]==E
def start(B,free=()): return (0,)+tuple(C if i in free else g["start"] for i,g in enumerate(B))
def breaths(s0,mv):
    """fewest sweeps, then fewest sidesteps"""
    D={s0:(0,0)}; q=[((0,0),s0)]
    while q:
        d,s=heapq.heappop(q)
        if d>D[s]: continue
        if goal(s): return d
        for lab,t in mv(s):
            w=(d[0]+lab.startswith("all"),d[1]+(not lab.startswith("all")))
            if t not in D or w<D[t]: D[t]=w; heapq.heappush(q,(w,t))
def greedy(B,tries=300,cap=5000):
    """sends a leg to its lane whenever it can, never takes it out again, otherwise wanders"""
    mv=rules(B); r=[]
    for k in range(tries):
        rnd=random.Random(k); s=start(B); last=None; n=0
        while not goal(s) and n<cap:
            o=[t for _,t in mv(s) if all(not(a==C and b!=C) for a,b in zip(s[1:],t[1:]))]
            win=[t for t in o if sum(x==C for x in t[1:])>sum(x==C for x in s[1:]) or goal(t)]
            o=win or [t for t in o if t!=last] or o; last,s=s,rnd.choice(o); n+=1
        r.append(n)
    return sorted(r)[tries//2]
if __name__=="__main__":
    for name in (sys.argv[1:] or BOARDS):
        B=BOARDS[name]; mv=rules(B); s0=start(B); r=explore(s0,mv,goal)
        print("== board",name,{k:r[k] for k in("states","shortest","branching","deepest","dead","hardest","shortest_solutions")})
        print("  fewest sweeps, sidesteps:",breaths(s0,mv)," random play:",careless(s0,mv,goal)," lane-first play:",greedy(B))
        print("  without one leg:",[breaths(start(B,(i,)),mv) for i in range(4)]," one leg alone:",[breaths(start(B,set(range(4))-{i}),mv) for i in range(4)])
        far=r["_far"]; s=s0; dec=0
        for lab in r["route"]:
            n=[t for _,t in mv(s)]; bad=sum(far.get(t,99)>=far[s] for t in n); dec+=bad>=2; s=dict(mv(s))[lab]
        print("  steps of the route with two or more wrong moves on offer:",dec,"of",len(r["route"]))
        tucked=sorted(((far[s],s[1:]) for s in far if s[0]==0 and C not in s[1:]),reverse=True)
        print("  tucked starts:",len(tucked),"hardest",tucked[:4],"at least 12 moves:",sum(a>=12 for a,_ in tucked))
        print("  route:","; ".join(r["route"]))
