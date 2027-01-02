import sys,time,pickle
sys.path.insert(0,'/tmp/w/work_G/lab')
import raw_types as R, raw_types_puzzles as P
rows=pickle.load(open('/tmp/w/work_G/rows.pkl','rb'))
t=time.time()
graphs=[R.Graph(p) for p in P.sample()]
c=R.coincidences(rows,graphs)
pickle.dump(c,open('/tmp/w/work_G/same.pkl','wb'))
for level,groups in c.items():
    print(f"\n== {level}: {len(groups)} different among {sum(map(len,groups))}")
    for g in groups:
        if len(g)>1: print("  -", " | ".join(rows[i]['name'] for i in g))
print(time.time()-t)
