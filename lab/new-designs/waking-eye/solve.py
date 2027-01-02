"""Waking Eye: the rule, its numbers, the swappable lids, and (with "real") a test of the true solids one degree at a time.
python3 solve.py [real]"""
import sys; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"../kit")))
from sketch import explore, careless
import random, subprocess, os
# A half lid is ten bits. Bits 0-3: slot along the knob's way, step a (0,1) at outer stop b (0,1). Bits 4-9: slot across, row a (0-2), step b (0,1).
LID={"A":(0x179,0x18d),"B":(0x13b,0x345),"C":(0x179,0x349),"D":(0x071,0x0e1)}      # upper half, lower half, as a left lid
def board(left,right): a,b=LID[left],LID[right]; return [a[0],a[1],b[1],b[0]]      # a right lid is a left lid turned half round
along=lambda m,a,b: b==2 or m>>(a*2+b)&1
across=lambda m,a,b: m>>(4+a*2+b)&1
NAME=("upper","lower","left","right")
def mover(M,off=(),push=True):
    """state: upper, lower, left, right, each 0 shut, 1 half, 2 open. off: pairs of lids that ignore each other"""
    def ok(s,k,lo):
        if k<2: return all((k,2+o) in off or along(M[k+2*o],lo,s[2+o]) for o in (0,1))
        return all((i,k) in off or across(M[i+2*(k-2)],s[i],lo) for i in (0,1))
    def moves(s):
        for k in range(4):
            for e in (-1,1):
                t=list(s)
                while 0<=t[k]+e<=2 and ok(t,k,min(t[k],t[k]+e)):
                    t[k]+=e; yield "%s %s %d"%(NAME[k],"opens to" if e>0 else "closes to",t[k]),tuple(t)
                    if not push: break
    return moves
S,G=(0,)*4,(2,)*4; goal=lambda s:s==G
if __name__=="__main__":
    M=board("A","B"); mv=mover(M); r=explore(S,mv,goal); one=explore(S,mover(M,push=False),goal)
    print("pushes",r["shortest"],"positions",r["states"],"of 81, dead ends",r["dead"],"shortest solutions",r["shortest_solutions"],"| single steps",one["shortest"],"choices per position (steps)",one["branching"])
    print("route:"); s=S; back=0; dec=0; last=None; far=r["_far"]
    for lab in r["route"]:
        opts={l.split()[0] for l,t in mv(s)}; good={l.split()[0] for l,t in mv(s) if far[t]==far[s]-1}
        w=opts-good-{last}; dec+=bool(w); back+="closes" in lab; print("  ",lab,"  (also free to move: %s)"%(", ".join(sorted(w)) or "nothing new")); last=lab.split()[0]; s=dict(mv(s))[lab]
    print("places with a tempting wrong lid",dec,"| pushes that close a lid",back)
    print("careless play, middle number of single steps:",careless(S,mover(M,push=False),goal,400))
    rnd=random.Random(1); win=0
    for _ in range(500):
        s=S
        for n in range(60):
            m=list(mv(s)); op=[t for l,t in m if "opens" in l] or [t for l,t in m]; s=rnd.choice(op)
            if goal(s): win+=1; break
    print("always pushing something open when possible wins within 60 pushes: %d of 500"%win)
    for i in (0,1):
        for k in (2,3): q=explore(S,mover(M,{(i,k)}),goal); print("without the contact %s-%s: %d pushes"%(NAME[i],NAME[k],q["shortest"]))
    print("other lid pairs:")
    for a,b in ("AA","AB","AC","AD","BB","BC","BD","CC","CD","DD"):
        q=explore(S,mover(board(a,b)),goal); print("  %s%s %s"%(a,b,q["shortest"]),end="")
    far=r["_far"]; print("\nstarts on the main lids by distance:",{d:sum(v==d for v in far.values()) for d in range(1,max(far.values())+1)})
    if "real" in sys.argv:
        from sketch_it import *
        import numpy as np
        U=join(stud(ROW[0],-AZ),stud(ROW[0],AZ)); D=U.rotate((0,0,180)); L,R=lids()[2:]; nu,nl=47,51
        A=[[rx(U,k) for k in range(nu)],[rx(D,-k) for k in range(nu)]]; B=[[ry(L,-k) for k in range(nl)],[ry(R,k) for k in range(nl)]]
        F=np.array([[[clash(A[q%2][i],B[q//2][j])<.3 for j in range(nl)] for i in range(nu)] for q in range(4)],np.uint8); F.tofile("/tmp/free13.bin")
        here=os.path.dirname(os.path.abspath(__file__)); subprocess.run(["g++","-O2","-o","/tmp/real13",here+"/real.cpp"],check=True); subprocess.run(["/tmp/real13","/tmp/free13.bin"],check=True)
        full=lids(); print("upper against lower shut: %.2f, left against right shut: %.2f, inner against outer shells: %.2f mm3"%(clash(full[0],full[1]),clash(full[2],full[3]),clash(full[0],full[2])))
        f=join([m for m,_ in frame()]); print("lids against the frame, worst overlap over the full swing: %.2f mm3"%max(max(clash(rx(full[0],k),f),clash(rx(full[1],-k),f)) for k in range(0,47,2)),"and %.2f"%max(max(clash(ry(full[2],-k),f),clash(ry(full[3],k),f)) for k in range(0,51,2)))
