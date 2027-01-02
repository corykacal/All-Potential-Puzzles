import sys,re,time; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"..")))
import solve; from solve import *
solve.N=120; solve.U=24; solve.W=6
T=time.time(); rows={}
for f in ('rob3.txt','rob.txt'):
  for l in open(f):
    m=re.match(r"(\d+) states (\d+) goals (\d+) bits (.*?) arcs \[(.*?) \] \[(.*?) \]",l)
    k=tuple(0 if x=="0101" else 1 for x in m[4].split()); rows.setdefault((int(m[1]),int(m[2]),int(m[3]),k),[]).append((tuple(map(int,m[5].split())),tuple(map(int,m[6].split()))))
out=[]
for key,v in rows.items():
    if time.time()-T>200: break
    a,b=v[len(v)//2]; 
    bd=Board(key[3],a,b); st,n,dist=bd.hardest()
    def only(da,db):
        return explore(st,lambda s:[(m,y) for m,y in bd.moves(s) if m[0]=="claw" or (m[2]>0)==((da,db)[m[0]=="B"]>0)],won)["shortest"]
    one=[only(x,y) for x in (1,-1) for y in (1,-1)]
    oneshut=explore(st,lambda s:[(m,y) for m,y in bd.moves(s) if m[0]!="claw" or sum(y[0])>sum(s[0])],won)["shortest"]
    out.append((sum(x is not None for x in one),-(oneshut is None),-n,len(dist),key[2],key[3],a,b,"one way",one,"never shut",oneshut,"same",len(v)))
for o in sorted(out)[:40]: print(o)
