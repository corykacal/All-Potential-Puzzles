import sys,random
sys.path.insert(0,'/tmp/w/work_G/lab')
import raw_types as R, raw_types_puzzles as P
def L(p):
    g=R.Graph(p); goals=[i for i in range(g.n) if g.goal[i]]
    b=R.spread(g.into,goals); return g,b
rnd=random.Random(5)
def best(make,tries,score):
    top=None
    for _ in range(tries):
        x=make()
        if x is None: continue
        p,desc=x
        g,b=L(p)
        if b[0] is None: continue
        s=score(g,b)
        if top is None or s>top[0]: top=(s,desc,g.n,b[0],sum(v is None for v in b))
    print(top,flush=True)
def rows(w,h,d): return [''.join('#' if rnd.random()<d else '.' for _ in range(w)) for _ in range(h)]
def mark(r,**m):
    r=[list(x) for x in r]
    for c,(x,y) in m.items(): r[y][x]=c
    return [''.join(x) for x in r]
# tilt 1 ball, 2 balls
def t1():
    r=rows(6,6,.2); r=mark(r,**{'.':(0,0)}); r=mark(r,**{'.':(5,4)})
    return P.tilt('t',r,[(0,0)],[(5,4)]),r
best(t1,3000,lambda g,b:b[0])
def t2():
    r=rows(5,5,.2); c=rnd.sample([(x,y) for x in range(5) for y in range(5) if r[y][x]=='.'],4)
    return P.tilt('t',r,c[:2],c[2:]),(r,c)
best(t2,4000,lambda g,b:b[0]-g.n/200)
def tw():
    a,b=rows(4,4,.25),rows(4,4,.25); rc=lambda:(rnd.randrange(4),rnd.randrange(4))
    c=[rc() for _ in range(4)]
    if c[0]==c[1] or c[2]==c[3]: return
    a=mark(a,S=c[0],G=c[1]); b=mark(b,S=c[2],G=c[3])
    return P.twin_maze('t',a,b),(a,b)
best(tw,3000,lambda g,b:b[0])
def nl():
    r=rows(5,5,.3); r=mark(r,**{'.':(0,4)}); r=mark(r,G=(4,0)) ; r=mark(r,**{'.':(0,4)})
    return P.no_left_turn(r),r
def th():
    r=rows(5,5,.25); r=mark(r,**{'.':(0,2)}); r=mark(r,**{'.':(4,2)}); r=mark(r,G=(4,4))
    return P.theseus(r),r
import inspect
src=open('/tmp/w/work_G/lab/raw_types_puzzles.py').read()
if 'def no_left_turn(rows' in src:
    best(nl,4000,lambda g,b:b[0]); best(th,6000,lambda g,b:b[0])
def tree():
    w=h=4
    seen={(0,0)}; st=[(0,0)]; op=set()
    while st:
        x,y=st[-1]; n=[(x+a,y+b) for a,b in P.NESW.values() if 0<=x+a<w and 0<=y+b<h and (x+a,y+b) not in seen]
        if not n: st.pop(); continue
        q=rnd.choice(n); op.add((x+q[0],y+q[1])); seen.add(q); st.append(q)
    r=[['.' if (i%2==0 and j%2==0) or (i,j) in op else '#' for i in range(7)] for j in range(7)]
    r[0][0]='S'; r[6][6]='G'; r=[''.join(x) for x in r]
    return P.maze('m',r),r
best(tree,300,lambda g,b:b[0]-abs(b[0]-22))
