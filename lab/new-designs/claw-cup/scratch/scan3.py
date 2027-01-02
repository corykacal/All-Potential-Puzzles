import sys,re; sys.path.insert(0,__import__("os").path.abspath(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"..")))
import solve; from solve import *
solve.N=120; solve.U=24; solve.W=6
rows={}
for l in open('rob3.txt'):
    m=re.match(r"(\d+) states (\d+) goals (\d+) bits (.*?) arcs \[(.*?) \] \[(.*?) \]",l)
    k=tuple(0 if x=="0101" else 1 for x in m[4].split()); rows.setdefault((int(m[1]),int(m[2]),int(m[3]),k),[]).append((tuple(map(int,m[5].split())),tuple(map(int,m[6].split()))))
print(len(rows)); out=[]
for key,v in rows.items():
    a,b=v[len(v)//2]; bd=Board(key[3],a,b); st,n,dist=bd.hardest()
    s=st; back=turn=0; last={}; wrong=0; prev=None
    while dist[s]:
        o=bd.moves(s); g=[(m,y) for m,y in o if dist[y]<dist[s]]
        wrong+=len([y for m,y in o if dist[y]>=dist[s] and y!=prev and dist.get(prev,99)!=dist[y]]); m,y=g[0]
        if m[0]=="claw": back+=m[2]<s[0][m[1]]
        else:
            kk=m[:2]; turn+=last.get(kk,m[2])!=m[2]; last[kk]=m[2]
        prev,s=s,y
    need=[]
    L=[a,b]; 
    for r in (0,1):
        for i in range(len(L[r])):
            q=[list(a),list(b)]; q[r].pop(i); c=[list(st[1][0]),list(st[1][1])]; c[r].pop(i)
            need.append(explore((st[0],(tuple(c[0]),tuple(c[1]))),Board(key[3],*map(tuple,q)).moves,won)["shortest"])
    out.append((back*2+turn+wrong/n,n,len(dist),key[2],key[3],a,b,"back",back,"turn",turn,"wrong",round(wrong/n,1),"need",need,"max",max(dist.values()),"same",len(v)))
for o in sorted(out,reverse=True,key=lambda o:o[0])[:24]: print(o)
