"""Contacts in the true parts. Overlap in cubic mm, 0 = free."""
from sketch_it import *
F=[finger(i).translate([0,0,Z0]) for i in range(4)]; F0=[finger(i) for i in range(4)]
b,c,rr=hand(); cmb=comb_at(); sw=[m.translate([0,-C[0],Z0+C[1]]) for m in sword()]; fixed={"hand":b,"comb":cmb,"thumb":thumb(),"grip":sw[0],"guard":sw[1]}
def fin(i,g,a): return turn(F0[i],a).translate([lane(i,g),0,Z0])
if __name__=="__main__":
    print("finger against the fixed parts, each finger in its left (g=4) and right (g=0) lane: degrees that hit")
    for i in range(4):
        for g,n in((4,"left"),(0,"right")):
            for k,f in fixed.items():
                hit=[a for a in range(0,151,3) if clash(fin(i,g,a),f)>1]
                if hit: print(" finger",i+1,n,"hits",k,"from",hit[0],"to",hit[-1])
    print("neighbours touching, second finger turned by:",{d:round(clash(fin(0,4,0),fin(1,4,d)),1) for d in(0,5,10,15,20,25,30,60,90)})
    print("gap between them, turned by 15:",round(clash(fin(0,1,0),fin(1,1,15)),2),"half the gap:",round(clash(fin(0,4,0).translate([0,0,0]),fin(1,4,15).translate([2.5,0,0])),2))
    H=sw[0]+sw[1]
    for a in(0,30,34,60,90,150):                           # can the hilt leave? small moves forward, up, down and tilts, four fingers at angle a
        S=[fin(i,2,a) for i in range(4)]+[b,c,cmb]; 
        from collections import deque
        g2=sw[0]; seen={(0,0)}; q=deque([(0,0)]); out=False
        while q:
            x,z=q.popleft()
            if x>=44: out=True; break
            for dx,dz in((2,0),(-2,0),(0,2),(0,-2)):
                t=(x+dx,z+dz)
                if t in seen or abs(t[1])>40 or t[0]<-10: continue
                if all(clash(g2.translate([0,-t[0],t[1]]),s)<=1 for s in S): seen.add(t); q.append(t)
        print("fingers at",a,"hilt leaves" if out else "hilt held")
    for j in range(4):
        S=[fin(i,2,34 if i==j else 150) for i in range(4)]+[b,cmb]
        seen={(0,0)}; q=deque([(0,0)]); out=False
        while q:
            x,z=q.popleft()
            if x>=44: out=True; break
            for dx,dz in((2,0),(-2,0),(0,2),(0,-2)):
                t=(x+dx,z+dz)
                if t in seen or abs(t[1])>40 or t[0]<-10: continue
                if all(clash(sw[0].translate([0,-t[0],t[1]]),s)<=1 for s in S): seen.add(t); q.append(t)
        print("only finger",j+1,"down:","hilt leaves" if out else "hilt held (moving straight)")
