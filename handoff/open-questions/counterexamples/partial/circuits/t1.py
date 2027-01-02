from comp import *
import sys,time
def D1(cg,co,n):
    """Theorem 1 circuit: D(y,z)=C(y) and C(z) and differ in at most one place; C given on wires ('x',k),('g',j)"""
    c=Circ(); outs=[]
    for s in 'yz':
        off=len(c.g)
        mp=lambda t:(s,t[1]) if t[0]=='x' else (('g',t[1]+off) if t[0]=='g' else t)
        for fn,ws in cg: c.add(fn,*[mp(t) for t in ws])
        outs.append(mp(co))
    o=c.add(AND,outs[0],outs[1])
    if n>1:
        df=[c.add(XOR,('y',k),('z',k)) for k in range(n)]
        for i,j in it.combinations(range(n),2): o=c.add(AND,o,c.add(NAND,df[i],df[j]))
    return c.g,o
x=('x',0); g0=('g',0); g1=('g',1)
circs={'id (0 gates, output=input)':([],x),'NOT':([(NOT,(x,))],g0),'const1 wire':([],('c',1)),'const0 wire':([],('c',0)),
 'const1 gate':([(ONE,())],g0),'const0 gate':([(ZERO,())],g0),'AND(x,x)':([(AND,(x,x))],g0),'OR(x,x)':([(OR,(x,x))],g0),
 'XOR(x,x)=0':([(XOR,(x,x))],g0),'NAND(x,x)':([(NAND,(x,x))],g0),'unused gate':([(NOT,(x,))],x),'OR(x,1)':([(OR,(x,('c',1)))],g0),'NOT NOT':([(NOT,(x,)),(NOT,(g0,))],g1)}
for minimal in (True,False):
  for order in range(4):
    for nm,(cg,co) in circs.items():
        g,o=D1(cg,co,1); R=[r for r in (0,1) if evalc([(f,tuple(('y',t[1]) if t[0]=='x' else t for t in w)) for f,w in cg],('y',co[1]) if co[0]=='x' else co,(r,),(r,))]
        C,N,b=machine(1,2,g,o,order=order,minimal=minimal)
        if N>31: print(nm,'N',N,'skip'); continue
        t=time.time(); q=[[]]+[[(0,r)] for r in (0,1)]
        res=run(C,N,q,lim=int(sys.argv[1]))
        print(f"min={minimal} ord={order} {nm}: R={R} N={N} raw={b} {time.time()-t:.1f}s"); [print('    ',r) for r in res]; sys.stdout.flush()
