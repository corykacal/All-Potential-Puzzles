"""Checks for research/tilt/three_exits.md. Needs python-sat; the larger lists need g++."""
import itertools, os, random, shutil, subprocess, sys, tempfile
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
import three_exits as T
from three_exits_degrees import seqs
def masks(n,arcs): return [sum(1<<j for i,j in arcs if i==v) for v in range(n)]
def arcs_of(n,R): return [(i,j) for i in range(n) for j in range(n) if R[i]>>j&1]
def best(n,arcs):
    for k in range(13):
        c=T.search(n,arcs,free=k>0,maxfree=k or None)
        if c: assert T.table(n,arcs,c) and T.good(n,arcs,c)[0]; return k
def pattern(n,R):
    """three pads joined both ways in pairs with a common exit, or five pads closed under fifteen arcs"""
    if any(all(i==j or R[i]>>j&1 for i in t for j in t) and R[t[0]]&R[t[1]]&R[t[2]] for t in itertools.combinations(range(n),3)): return True
    return any(all(bin(R[i]).count('1')==3 and not R[i]&~sum(1<<j for j in s) for i in s) for s in itertools.combinations(range(n),5))
def main():
    five=[(i,(i+d)%5) for i in range(5) for d in (1,2,3)]; p=[1,2,0,4,3]
    second=[(i,j) for i in range(5) for j in range(5) if i!=j and p[i]!=j]
    four=[(i,j) for i in range(4) for j in range(4) if i!=j]
    assert [best(5,five),best(5,second),best(4,four)]==[1,1,4]
    # every labelled digraph on four pads, and the exact pattern for straight routes
    S=T.Straight(4); pairs=four; tot=0
    for m in range(1<<12):
        a=[e for t,e in enumerate(pairs) if m>>t&1]; c=S.solve(a); tot+=1
        assert (c is None)==pattern(4,masks(4,a))
        if c: assert T.table(4,a,c)
        else: assert best(4,a)
    # negative control: a certificate with one side flipped fails the cell check
    c=S.solve(four[:5]); bad=(c[0],c[1],[list(r) for r in c[2]],c[3]); w=c[3][0,1][3]; bad[2][w]=[-r for r in bad[2][w]]; bad[2][0][0]=bad[2][0][1]
    try: ok=T.table(4,four[:5],bad) and T.good(4,four[:5],bad)[0]
    except AssertionError: ok=False
    assert not ok
    # dropping arcs from a certificate keeps it correct
    rng=random.Random(4)
    for a,n in ((five,5),(second,5),(four,4)):
        k=next(k for k in range(1,9) if T.search(n,a,maxfree=k)); c=T.search(n,a,maxfree=k)
        for _ in range(12):
            b=[e for e in a if rng.random()<.6]; d=(c[0],c[1],c[2],{e:c[3][e] for e in b}); assert T.table(n,b,d) and T.good(n,b,d)[0]
    print('four and five pads',tot)
    if not shutil.which('g++'): print('no g++, larger lists skipped'); return
    with tempfile.TemporaryDirectory() as D:
        for f in ('list','check'): subprocess.run(['g++','-O2','-std=c++17','-o',f'{D}/{f}',f'{HERE}/three_exits_{f}.cpp'],check=True)
        for n,count in ((5,2),(6,23),(7,415)):
            r=subprocess.run([f'{D}/list',str(n),'3'*n,'3'*n],capture_output=True,text=True); assert 'complete' in r.stderr and 'INCOMPLETE' not in r.stderr
            L=r.stdout; assert len(L.splitlines())==count
            if n<7:
                for s in seqs(n):
                    r=subprocess.run([f'{D}/list',str(n),''.join(str(a) for a,b in s),''.join(str(b) for a,b in s),'m'],capture_output=True,text=True)
                    assert 'INCOMPLETE' not in r.stderr; L+=r.stdout
            G=[tuple(map(int,l.split())) for l in L.splitlines()]; S=T.Straight(n); out=[]; hard=0
            for R in G:
                a=arcs_of(n,R); c=S.solve(a); assert (c is None)==pattern(n,R)
                if c is None:
                    hard+=1; k=1; c=T.search(n,a,maxfree=1)
                    while c is None: k+=1; c=T.search(n,a,maxfree=k)
                out.append(T.line(n,R,c))
            r=subprocess.run([f'{D}/check'],input='\n'.join(out)+'\n',capture_output=True,text=True).stdout; assert 'failed 0' in r,r
            print(n,'pads:',len(G),'arc-maximal or regular graphs,',hard,'need an in-plane route')
if __name__=="__main__": main()
