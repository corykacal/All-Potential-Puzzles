import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"..")))
import solve; from solve import *
def test(k,a,b,full=True):
    bd=Board(k,a,b); st,n,dist=bd.hardest(); f=explore(st,bd.moves,won)
    if not full: return f["shortest"],len(dist)
    def only(da,db): return explore(st,lambda s:[(m,y) for m,y in bd.moves(s) if m[0]=="claw" or (m[2]>0)==((da,db)[m[0]=="B"]>0)],won)["shortest"]
    s=f["shortest"]
    lazy=careless(st,bd.moves,won,tries=100)
    print(k,a,b,"short",s,"pos",f["states"],"branch",f["branching"],"ways",f["shortest_solutions"],"goals",f["goals"],"oneway",[only(x,y) for x in(1,-1) for y in (1,-1)],"careless",lazy,flush=True)
for k,a,b in (((0,0,1,0,1),(100,),(44,48)),((0,0,1,0,1),(74,90),(54,)),((0,0,1,0,1),(74,90),(70,)),((0,0,0,1,1),(44,48),(104,)),((0,0,0,1,1),(90,60),(60,24)),((0,1,0,1,1),(44,44),(90,30))):
    test(k,a,b)
    print([test(k,tuple(x+d for x in a),tuple(x+e for x in b),False) for d in (-4,0,4) for e in (-4,0,4)],flush=True)
