import sys,random,time
sys.path.insert(0,'/tmp/w/work_G/lab')
import raw_types as R, raw_types_puzzles as P
def info(p):
    g=R.Graph(p); goals=[i for i in range(g.n) if g.goal[i]]
    a=R.spread(g.out,[0]); b=R.spread(g.into,goals); return g,a,b
def grow(rnd,w,h,k,fill):
    lab={}
    seeds=rnd.sample([(x,y) for x in range(w) for y in range(h)],k)
    for i,s in enumerate(seeds): lab[s]=i
    target=int(w*h*fill)
    while len(lab)<target:
        c=rnd.choice(list(lab)); dx,dy=rnd.choice(list(P.NESW.values())); q=c[0]+dx,c[1]+dy
        if 0<=q[0]<w and 0<=q[1]<h and q not in lab: lab[q]=lab[c]
    return lab
def burr(k,w,h,fill,secs,seed,minback=0):
    rnd=random.Random(seed); best=None; t=time.time(); score=0
    while time.time()-t<secs:
        lab=grow(rnd,w,h,k,fill)
        pieces=[{c for c in lab if lab[c]==i} for i in range(k)]
        rows=[''.join('ABCDE'[lab[x,y]] if (x,y) in lab else '.' for x in range(w)) for y in range(h)]
        try: p=P.voxels('x',rows,limit=800); g,a,b=info(p)
        except ValueError: continue
        if b[0] is None: continue
        ch,back=R.best_solution(g,a,b)
        # length until the first piece is out
        s=back*3+ch+b[0]*.5
        if s>score:
            score=s; rows=[''.join('ABCDE'[lab[x,y]] if (x,y) in lab else '.' for x in range(w)) for y in range(h)]
            best=(rows,g.n,b[0],ch,back); print(k,best,flush=True)
burr(2,7,6,.8,40,1)
burr(3,6,6,.8,50,2)
burr(3,7,6,.75,50,3)
