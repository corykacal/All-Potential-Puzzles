import pickle,random
from collections import Counter,defaultdict
rows=pickle.load(open('/tmp/w/work_G/rows.pkl','rb'))
def cell(f):
    return ('R' if f['reversible'] else 'T' if f['dead_ends'] else 'O',
            f['solutions']==1, f['two_colour'], f['loops']>0, f['comebacks']>0, f['behind']<f['ahead'])
c=defaultdict(list)
for f in rows: c[cell(f)].append(f['name'])
print(len(rows),len(c),'occupied')
for k,v in sorted(c.items(),key=lambda x:-len(x[1])): print(k,len(v),v[:4])
import itertools
allc=[(u,s,b,l,cb,w) for u in 'ROT' for s in (0,1) for b in (0,1) for l in (0,1) for cb in (0,1) for w in (0,1)]
poss=[x for x in allc if x[2] or x[3]]
holes=[x for x in poss if x not in c]
print(len(allc),len(poss),len(holes))
for h in holes: print(h)
cols=list(zip(*[cell(f) for f in rows]))
rnd=random.Random(1); res=[]
for _ in range(2000):
    cs=[rnd.sample(x,len(x)) for x in cols]
    res.append(len(set(zip(*cs))))
print('shuffled occupied mean',sum(res)/len(res),min(res),max(res))
print([Counter(x) for x in cols])
