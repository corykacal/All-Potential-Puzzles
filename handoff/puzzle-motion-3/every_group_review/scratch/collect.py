# collect the least slots for every nonabelian group found, with the table of smallest longest length at that size
import re
names={}
def name(n,e):
    e=tuple(sorted(e.items()))
    d={(6,((1,1),(2,3),(3,2))):'S3',(8,((1,1),(2,5),(4,2))):'D4',(8,((1,1),(2,1),(4,6))):'Q8',(10,((1,1),(2,5),(5,4))):'D5',
    (12,((1,1),(2,1),(3,2),(4,6),(6,2))):'Dic3',(12,((1,1),(2,7),(3,2),(6,2))):'D6',(12,((1,1),(2,3),(3,8))):'A4',(14,((1,1),(2,7),(7,6))):'D7',
    (16,((1,1),(2,7),(4,8))):'C2^2:C4',(18,((1,1),(2,9),(3,2),(9,6))):'D9',(20,((1,1),(2,11),(5,4),(10,4))):'D10',(20,((1,1),(2,5),(4,10),(5,4))):'C5:C4',
    (21,((1,1),(3,14),(7,6))):'C7:C3',(30,((1,1),(2,5),(3,2),(5,4),(6,10),(15,8))):'C3xD5'}
    return d.get((n,e),(n,e))
best={}
for f,N in [('t%d.out'%n,n) for n in range(3,9)]+[('t9a.out',9),('t9b.out',9)]:
    for l in open(f):
        m=re.match(r'order (\d+), element orders((?: \d+:\d+)+) hits (\d+) longest (\d+) X((?: \d+)+) Y((?: \d+)+) lengths((?: \d+)+)',l)
        if not m: continue
        e={int(a):int(b) for a,b in (p.split(':') for p in m[2].split())}
        k=name(int(m[1]),e); v=(N,int(m[4]),m[5].split(),m[6].split(),m[7].split())
        if k not in best or (v[0],v[1])<(best[k][0],best[k][1]): best[k]=v
def cyc(p):
    p=[int(a) for a in p]; seen=set(); out=''
    for i in range(1,len(p)+1):
        if i in seen: continue
        c=[i]; seen.add(i); j=p[i-1]
        while j!=i: c.append(j); seen.add(j); j=p[j-1]
        if len(c)>1: out+='('+' '.join(map(str,c))+')'
    return out
for k,v in sorted(best.items(),key=lambda kv:(kv[1][0],kv[1][1])): print(k,v[0],v[1],cyc(v[2]),cyc(v[3]),' '.join(v[4]))
