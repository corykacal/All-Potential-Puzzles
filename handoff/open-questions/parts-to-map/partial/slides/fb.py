import sys,json,time; sys.path.insert(0,'/root/work/flatturns/lab/parts_map')
import warnings; warnings.filterwarnings('ignore')
from flat_turns import *
d=json.load(open('/tmp/fb.json')); W=d['size']['W']; pl=d['rule']['places']
def bed(hedges=(),parked=(),eps=.1,cells=32):
    flat=[dict(poly=p) for p in outside(d['cuts']['board'][1])]
    for i in (-27,27):
        for j in (-27,27): flat.append(dict(poly=moved(clean(d['cuts']['block'][0]),i,j)))
    h,eh=thin(d['cuts']['hedge'][0],.05)
    for k in hedges:
        s=d['rule']['streets'][k]; flat.append(dict(poly=moved(h,(s['x']-3)*W,(s['y']-3)*W,0 if s['across'] else math.pi/2),eps=eh))
    q,e=thin(d['cuts']['petal'][0],eps)
    for p in parked: flat.append(dict(poly=moved(q,pl[p]['hinge'][0]*W,pl[p]['hinge'][1]*W,pl[p]['turn']),eps=e))
    return dict(name='bed',unit='mm',freedoms=[dict(name='x',kind='shift',range=[-64,64]),dict(name='y',kind='shift',range=[-64,64]),dict(name='a',kind='turn',range=[-math.pi,math.pi],cyclic=True,cells=cells)],
      parts=[dict(name='Board',flat=flat),dict(name='Petal',at=['x','y'],turn={'a':1},flat=[dict(poly=q,eps=e)])],
      places={str(i):dict(x=p['hinge'][0]*W,y=p['hinge'][1]*W,a=(p['turn']+math.pi)%(2*math.pi)-math.pi) for i,p in enumerate(pl)})
if __name__=='__main__':
    m=bed(eps=float(sys.argv[1]) if len(sys.argv)>1 else .1); print(len(m['parts'][0]['flat']),len(m['parts'][1]['flat'][0]['poly']),m['parts'][1]['flat'][0]['eps'])
    r=run(m,mode=1,verbose=1,minarc=.02,maxsec=300)
    for c in r['components']: print(c['rooms'],c['unproved_rooms'],[[round(v,2) for v in e] for e in c['extent']],c['loops'],[(i['rooms'],i['loops'],[round(v,2) for v in i['deepest']],i['clearance']) for i in c['inner']])
    o={}
    for p in r['places']: o.setdefault((tuple(p['outer']),tuple(p['inner'])),[]).append(p['name'])
    print(o); print({k:v for k,v in r.items() if k not in('components','places')})
