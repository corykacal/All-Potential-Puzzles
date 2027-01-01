# lines "shape[,shape2..] TURNS" on stdin -> catalog.json
import json,subprocess,sys,os
L=os.path.dirname(os.path.abspath(__file__))+'/'; B=os.environ.get('SNAKE_SEARCH',L+'search')  # built from search.cpp
sh={s['id']:s for s in json.load(open(L+'shapes.json'))}
def run(m,s,t): return [json.loads(x) for x in subprocess.run([B,m,L+'shapes.json',s,t],capture_output=True,text=True).stdout.split('\n') if x]
def grade(s,t):
    g=run('grade',s,t); assert all(x['complete'] for x in g); return min(x['deadEnds'] for x in g), min(x['nodes'] for x in g)
out=[];seen={}
for line in sys.stdin:
    if not line.strip(): continue
    ids,t=line.split(); ids=ids.split(',')
    c={s:run('count',s,t)[0] for s in ids+['brick']}; main=ids[0]; key='-'.join(ids); seen[key]=seen.get(key,0)+1
    d,n=grade(main,t); bd,bn=grade('brick',t)
    e=dict(id=key+'-'+str(seen[key]),name=' + '.join(sh[s]['name'] for s in ids),shape=main,turns=t,target=c[main]['fold'],brick=c['brick']['fold'],
      targetFolds=c[main]['folds'],brickFolds=c['brick']['folds'],targetFoldsRot=c[main]['foldsRot'],brickFoldsRot=c['brick']['foldsRot'],
      deadEnds=d,brickDeadEnds=bd,searchNodes=n,straights=t.count('S'))
    if len(ids)>1: e['also']=[dict(shape=s,name=sh[s]['name'],fold=c[s]['fold'],folds=c[s]['folds'],foldsRot=c[s]['foldsRot'],deadEnds=grade(s,t)[0]) for s in ids[1:]]
    out.append(e)
tmp=L+'catalog.json.tmp'
open(tmp,'w').write('[\n'+',\n'.join(json.dumps(e,separators=(',',':')) for e in out)+'\n]\n'); os.replace(tmp,L+'catalog.json')
for e in out: print(e['id'],e['targetFolds'],e['targetFoldsRot'],e['brickFolds'],e['brickFoldsRot'],e['deadEnds'],e['brickDeadEnds'],[ (a['shape'],a['folds'],a['foldsRot'],a['deadEnds']) for a in e.get('also',[])])
