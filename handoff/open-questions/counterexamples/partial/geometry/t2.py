import sys, time; sys.path.insert(0,'handoff/open-questions/counterexamples/partial/geometry')
from selector import *
n=3
lits=[(i,s) for i in range(n) for s in (1,-1)]
clauses=[]
for d in (1,2,3):
    for bars in it.combinations(range(n),d):
        for signs in it.product((1,-1),repeat=d):
            clauses.append(list(zip(bars,signs)))
print(len(clauses))
t=time.time(); bad=0; cnt=0
for c1 in clauses:
    f,cl=continuous(n,[c1]); fr,clr=continuous(n,[c1],reduced=True); g,ck=cubical(n,[c1])
    a,b_,c_=betti(f,cl),betti(fr,clr),betti(g,ck); cnt+=1
    if not (a==b_==c_): bad+=1; print('MISMATCH',c1,a,b_,c_)
print('singles',cnt,bad,time.time()-t)
t=time.time()
for c1,c2 in it.combinations_with_replacement(clauses,2):
    if len(c1)+len(c2)>5: continue
    pl=[c1,c2]
    f,cl=continuous(n,pl); fr,clr=continuous(n,pl,reduced=True); g,ck=cubical(n,pl)
    a,b_,c_=betti(f,cl),betti(fr,clr),betti(g,ck); cnt+=1
    if not (a==b_==c_): bad+=1; print('MISMATCH',pl,a,b_,c_)
print('pairs (not two triangles)',cnt,bad,time.time()-t)
