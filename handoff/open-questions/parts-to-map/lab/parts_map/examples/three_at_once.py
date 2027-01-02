"""Part C carries the two plates and is held still, so parts cannot leave as one group.
Three flat parts that come apart only if all three move at once, with two blocked variants. Writes parts files.
An affine picture of the hexagon of rods and holes: directions (1,0), (0,1), (-1,-1). Peg k points along v(k+1)-v(k). Usage: three_at_once.py OUTDIR"""
import json, sys
from fractions import Fraction as F
T=lambda p:(-p[1],p[0]-p[1])
def clip(P,a,b,c):                       # keep a x + b y <= c
    out=[]
    for i in range(len(P)):
        p,q=P[i],P[(i+1)%len(P)]; u=a*p[0]+b*p[1]-c; v=a*q[0]+b*q[1]-c
        if u<=0: out.append(p)
        if u*v<0: t=F(u)/(u-v); out.append((p[0]+t*(q[0]-p[0]),p[1]+t*(q[1]-p[1])))
    r=[]
    for p in out:
        if not r or p!=r[-1]: r.append(p)
    return r[:-1] if len(r)>1 and r[0]==r[-1] else r
sector=[(0,0),(0,-30),(30,0),(30,30)]
def cut(poly,slots,low,high):            # slots: list of (s0,s1,d0,d1) in coordinates s=-y+x/2, d=x/2, sorted by depth
    s=lambda P,lo,hi:clip(clip(P,F(1,2),-1,hi),F(-1,2),1,-lo); d=lambda P,lo,hi:clip(clip(P,F(1,2),0,hi),F(-1,2),0,-lo)
    out=[]; D=0
    for s0,s1,d0,d1 in slots:
        L=d(poly,d0,d1); out+=[s(L,-999,s0),s(L,s1,999)]; D=d1
    out.append(d(poly,D,999)); return [p for p in out if len(p)>2]
def peg(slots):                          # the same slots as shapes on the other side of that edge, seen from part 3
    return [[(2*b,b-a) for a,b in ((s0,d0),(s1,d0),(s1,d1),(s0,d1))] for s0,s1,d0,d1 in slots]
plain=[(10,18,0,6)]; barb=[(10,18,0,3),(8,20,3,6)]
def build(slot3):
    t=lambda P,k:[t(x,k-1) for x in [[T(p) for p in Q] for Q in P]] if k else P
    def tk(P,k):
        for _ in range(k): P=[[T(p) for p in Q] for Q in P]
        return P
    A=cut(sector,slot3,0,0)+tk(peg(plain),1)     # notch for the peg of C, and its own peg into B
    B=tk(cut(sector,plain,0,0)+tk(peg(plain),1),1)
    C=tk(cut(sector,plain,0,0),2)+peg(slot3)
    return A,B,C
U=2000
def solid(P): return [[round(x*U),round(y*U),z] for z in (0,20000) for x,y in P]
def main(out):
    plates=[[-400000,-400000,-20000,400000,400000,0],[-400000,-400000,20000,400000,400000,40000]]
    for name,slot3,fuse,ok,why in (("three_at_once",plain,False,True,"all three parts must slide at once at equal speed until the pegs leave"),
        ("three_at_once_two_hands",plain,True,False,"two of the three parts are glued, so the needed motion is gone"),
        ("three_at_once_barb",barb,False,False,"one peg has a wide head, so no part can move at all")):
        A,B,C=build(slot3)
        box=lambda b:[[x,y,z] for x in (b[0],b[3]) for y in (b[1],b[4]) for z in (b[2],b[5])]
        held=[box(b) for b in plates]+[solid(p) for p in C]+([solid(p) for p in B] if fuse else [])
        parts=[{"name":"C","fixed":True,"pieces":held},{"name":"A","pieces":[solid(p) for p in A]}]
        if not fuse: parts.append({"name":"B","pieces":[solid(p) for p in B]})
        json.dump({"name":name,"unit":"um","note":"Flat puzzle between two plates: "+why+".","parts":parts,"start":{},"goal":{"out":["A"]},
          "expect":{"mode":"slide","solvable":ok,"source":"by hand, after the rods and holes hexagon of Bell, Bridges 2024, https://archive.bridgesmathart.org/2024/bridges2024-187.pdf"}},open(f"{out}/{name}.json","w"),indent=1)
if __name__=="__main__": main(sys.argv[1])
