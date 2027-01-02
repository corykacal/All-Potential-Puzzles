import sys,json,time; sys.path.insert(0,'/root/work/flatturns/lab/parts_map')
from flat_turns import *
def gear_model(d,doors=False,eps=.08,layers=('flange','stem'),per=8):
    lay=d['layout']; G=lay['gears']; L=d['rule']['L']/360; cuts=d['cuts']; pu=None
    fixed=[]; disc=[[] for _ in G]; puck=[]; n=0
    for z,h in enumerate(layers):
        for l in cuts['Tray '+h]:
            # walls only: loops that are not a post or a bore (small)
            xs=[p[0] for p in l]
            if max(xs)-min(xs)<30: continue
            q,e=thin_region(l,eps)
            fixed+=[dict(layer=z,poly=p,eps=e) for p in convex_pieces(q)]
        for k,g in enumerate(G):
            l=cuts['Disc %d %s'%(g['t'],h)][0]; l=[[x-g['x'],y-g['y']] for x,y in l]
            q,e=thin_region(l,eps); disc[k]+=[dict(layer=z,poly=p,eps=e) for p in convex_pieces(q)]
        l=cuts['Puck '+h][0]; cx=sum(p[0] for p in l)/len(l); cy=sum(p[1] for p in l)/len(l); q,e=thin([[x-cx,y-cy] for x,y in l],eps); puck.append(dict(layer=z,poly=q,eps=e))
        for dr in (lay['enter'],lay['door']):
            g=G[dr['g']]; R=1.5*g['t']+6+(11.5 if doors else 0); a=math.radians(dr['angle'])
            fixed.append(dict(layer=z,poly=moved([[R,-7],[R+30,-7],[R+30,7],[R,7]],g['x'],g['y'],a)))
    pts=sorted(tuple(p) for l in cuts['Tray flange'] for p in l); hull=[]
    for seq in (pts,pts[::-1]):
        h=[]
        for p in seq:
            while len(h)>1 and (h[-1][0]-h[-2][0])*(p[1]-h[-2][1])-(h[-1][1]-h[-2][1])*(p[0]-h[-2][0])<=1e-9: h.pop()
            h.append(p)
        hull+=h[:-1]
    if not doors:
        for z in range(len(layers)): fixed+=[dict(layer=z,poly=p) for p in outside(thin(hull,2.5)[0],60)]
    xs=[p[0] for p in cuts['Tray flange'][0]+cuts['Tray flange'][1]]; ys=[p[1] for p in cuts['Tray flange'][0]+cuts['Tray flange'][1]]
    m=dict(name='gears',unit='mm',freedoms=[dict(name='x',kind='shift',range=[min(xs),max(xs)]),dict(name='y',kind='shift',range=[min(ys),max(ys)]),dict(name='s',kind='turn',range=[0,L],cyclic=True,cells=int(L*per))],
      parts=[dict(name='Tray',flat=fixed)]+[dict(name='Disc%d'%g['t'],at=[g['x'],g['y']],turn={'s':g['dir']*2*math.pi/g['t']},flat=disc[k]) for k,g in enumerate(G)]+[dict(name='Puck',at=['x','y'],flat=puck)])
    def at(k,i,s): g=G[k]; U=g['pockets'][i]+g['dir']*s; a=math.radians(U/g['t']); R=1.5*g['t']; return dict(x=g['x']+R*math.cos(a),y=g['y']+R*math.sin(a),s=(s/360)%L)
    m['places']={}
    for a in d['rule']['arcs']:
        mid=(a['lo']+a['hi'])/2 if a['lo'] is not None and a['hi'] is not None else (a['openings'][0]['s'] if a['openings'] else 0)
        m['places'][str(a['id'])]=at(a['g'],a['i'],mid)
    return m
def rule_classes(d):
    A=d['rule']['arcs']; c=list(range(len(A)))
    def f(i):
        while c[i]!=i: i=c[i]
        return i
    for a in A:
        for o in a['openings']: c[f(a['id'])]=f(o['arc'])
    out={}
    for a in A: out.setdefault(f(a['id']),[]).append(a['id'])
    return sorted(out.values())
def compare(d,r):
    got={int(q['name']):(tuple(q['outer']),tuple(q['inner'])) for q in r['places']}; by={}
    for k,v in got.items(): by.setdefault(v,[]).append(k)
    ok=all(len(a)==1 and len(b)==1 for a,b in by) and len({a for a,b in by})==len(by) and sorted(map(sorted,by.values()))==rule_classes(d)
    return ok,by
if __name__=='__main__':
    d=json.load(open(sys.argv[1])); print(rule_classes(d)); m=gear_model(d,layers=tuple(sys.argv[2].split(',')),per=int(sys.argv[3])); print([len(p['flat']) for p in m['parts']],max(q.get('eps',0) for p in m['parts'] for q in p['flat']),flush=True)
    r=run(m,mode=1,minarc=.02,maxsec=900,verbose=1); ok,by=compare(d,r); print(ok,by)
    for k,c in enumerate(r['components']): print(k,c['rooms'],c['unproved_rooms'],[[round(v,2) for v in e] for e in c['extent']],c['loops'],[(i['rooms'],i['loops'],round(i['clearance'],3)) for i in c['inner']])
    print({k:v for k,v in r.items() if k not in('components','places')})
