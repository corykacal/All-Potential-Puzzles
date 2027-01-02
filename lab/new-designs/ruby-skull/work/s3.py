from s2 import M,base,op,si
from s1 import *
from sketch import explore,careless
def board(m):
    ed=[]
    for e in base+[e for k,e in enumerate(op) if m>>k&1]: ed+= [e,M(e)]
    return adj(ed+[e for k,e in enumerate(si) if m>>(10+k)&1])
def rep(m):
    A=board(m); S,far=full(A)
    print('=====',m,'nodes',len(A))
    for p in [('bl','br'),('BL','BR'),('L','R'),('TL','TR'),('EL','bl'),('ER','bl'),('EL','BL'),('ER','BL'),('BL','bl'),('oL','oR'),('ubl','ubr'),('cBL','cBR')]:
        if all(x in A for x in p):
            print(p,{b:far.get((tuple(sorted(p)),b)) for b in itertools.product((0,1),repeat=2)})
    top=max(far,key=far.get)
    for st in [top]:
        r=explore(st,lambda s:moves(s,A),lambda s:s[0]==('EL','ER'))
        print(st,{k:v for k,v in r.items() if k[0]!='_' and k!='route'})
        # compress
        rt=[]; 
        for (u,v) in r['route']:
            if rt and rt[-1][-1]==u: rt[-1].append(v)
            else: rt.append([u,v])
        print(len(rt),' | '.join('-'.join(x) for x in rt))
        print('careless',careless(st,lambda s:moves(s,A),lambda s:s[0]==('EL','ER'),tries=100))
if __name__=="__main__":
    for m in map(int,sys.argv[1:]): rep(m)
