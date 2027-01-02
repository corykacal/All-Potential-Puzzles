import sys,re; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"..")))
import solve; from solve import *
solve.N=120; solve.U=24; solve.W=6
import time; T=time.time(); rows={}
for l in open('rob.txt'):
    m=re.match(r"(\d+) states (\d+) goals (\d+) bits (.*?) arcs \[(.*?) \] \[(.*?) \]",l)
    k=tuple(0 if x=="0101" else 1 for x in m[4].split()); rows.setdefault((int(m[1]),int(m[2]),int(m[3]),k),[]).append((tuple(map(int,m[5].split())),tuple(map(int,m[6].split()))))
print(len(rows)); out=[]
for key,v in rows.items():
    if time.time()-T>75: break
    a,b=v[len(v)//2]; bd=Board(key[3],a,b); st,n,dist=bd.hardest()
    s=st; back=turn=0; last={}; wrong=0; two=0; wait=0
    prev=None
    while dist[s]:
        o=bd.moves(s); g=[(m,y) for m,y in o if dist[y]<dist[s]]
        bad=[y for m,y in o if dist[y]>dist[s]and y!=prev]; wrong+=len(bad); two+=len({m[:2] for m,y in o})>=3
        m,y=g[0]
        if m[0]=="claw":
            if m[2]<s[0][m[1]]: back+=1
        else:
            kk=m[:2]
            if last.get(kk,m[2])!=m[2]: turn+=1
            last[kk]=m[2]
        prev,s=s,y
    far=sum(1 for d in dist.values() if d>n)
    out.append((back*2+turn+wrong/n,n,len(dist),key[2],key[3],a,b,"back",back,"turn",turn,"wrong",round(wrong/n,1),"max",max(dist.values()),"same",len(v)))
for o in sorted(out,reverse=True,key=lambda o:o[0])[:25]: print(o)
