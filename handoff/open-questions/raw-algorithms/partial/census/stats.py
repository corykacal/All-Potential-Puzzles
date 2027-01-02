import sys,csv,random; sys.path.insert(0,'/tmp/w/work_G/lab')
from collections import Counter,defaultdict
import raw_types_holes as H
r=list(csv.DictReader(open('/tmp/w/work_G/lab/raw_types.csv')))
print(len(r),'families',Counter(x['family'] for x in r))
print('reversible',sum(x['reversible']=='1' for x in r))
cor=[x for x in r if x['corridor']=='1']; print('corridor',len(cor),Counter(x['family'] for x in cor),'reversible single?',sum(x['reversible']=='1' for x in r))
print('distinct corridor lengths',sorted({int(x['fair']) for x in cor}), 'pairs',len({(x['fair'],x['shortest']) for x in cor}))
print('fair = positions',sum(x['fair']==x['positions'] for x in r))
print('several parts',[ (x['name'],x['parts']) for x in r if int(x['part_count'])>1])
print('greedy enough',[x['name'] for x in r if x['greedy_enough']=='1'])
print('greedy true but not enough',sum(x['greedy_true']=='1' and x['greedy_enough']=='0' for x in r),'greedy false',sum(x['greedy_true']=='0' for x in r),'undefined',sum(x['greedy_true']=='' for x in r))
print('back narrower',sum(int(x['behind'])<int(x['ahead']) for x in r),'equal',sum(x['behind']==x['ahead'] for x in r),'wider',[x['name'] for x in r if int(x['behind'])>int(x['ahead'])])
print('commute',[x['name'] for x in r if x['commute']=='1'])
print('loops 0', sum(x['loops']=='0' for x in r), 'raw 0',sum(x['loops_raw']=='0' for x in r))
print('biggest narrowing',sorted(((int(x['ahead'])/int(x['behind'])),x['name']) for x in r if x['behind']!='0')[-6:])
seen={}; 
for x in r: seen.setdefault((x['counting_key']),x)
u=list(seen.values())
for data,label in ((r,'all'),(u,'one of each twin')):
    ks=[H.kind(x) for x in data]; occ=len(set(ks)); cols=list(zip(*ks)); rnd=random.Random(1); c=[]
    for _ in range(3000):
        c.append(len({k for k in zip(*[rnd.sample(a,len(a)) for a in cols]) if H.possible(k)}))
    print(label,len(data),occ,sum(c)/len(c),min(c),max(c), 'top5',sum(n for _,n in Counter(ks).most_common(5)))
# same fair form from another start
import raw_types as R, raw_types_puzzles as P
d=defaultdict(list)
for p in P.sample():
    g=R.Graph(p)
    if g.n>3000: continue
    s,goal,rows=R.fair_form(g); d[R.digest((goal,rows))].append((p.name,s,len(rows)))
for k,v in d.items():
    if len(v)>1: print(v[0][2],[f"{a}@{b}" for a,b,_ in v])
