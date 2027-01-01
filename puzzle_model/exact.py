"""Additional checks independent of the motion sampler. Requires z3-solver.
Model assumes rigid, ideal, flat-backed tubes as specified in THEORY.md.
Checks both selected frames and a geometric counterexample with the same graphs.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import json
from z3 import And, Or, Real, Reals, SolverFor, unsat, Q
from search import Model

def refute(*args):
    solver=SolverFor('QF_NRA')
    solver.add(*args)
    result=solver.check()
    if result!=unsat: raise AssertionError(str(result))

def small_gaps():
    # Virtual line segments of length 9 mm intersect. Pick the closer endpoint
    # of the first. Its squared distance to the crossing is r2 <= (9/2)^2.
    # p is its signed projection onto the other segment's unit direction.
    r2,p,t=Reals('r2 p t')
    left=r2+t*t+2*p*t
    right=r2+(9-t)*(9-t)-2*p*(9-t)
    refute(r2>=0,r2<=Q(81,4),p*p<=r2,t>=0,t<=9,left>=49,right>=49)
    return 'UNSAT for intersecting 9 mm chords with all tip centers at least 7 mm apart'

def motion_lemmas():
    # For nominal 12.8 mm chords and 22/33 mm ring radii.
    h=Q(32,5)
    L,b=Reals('L b')
    refute(Or(L==22,L==33),b>=0,b*b==L*L-h*h,Or(L-b<=0,L-b>=1))
    # The two critical clearances are in perpendicular directions.
    # Require strictly greater than 9.05 mm between tube axes.
    assert 2*F(32,5)**2>F(905,100)**2
    # Squared distance along the open circular arc is affine in cosine.
    m,c,x,u,v=Reals('slope constant x u v')
    refute(u<=x,x<=v,m*u+c>0,m*v+c>0,m*x+c<=0)
    return 'UNSAT for a sagitta outside (0,1) or an interior affine dip below both endpoints'

def cuts(folder):
    obj=json.loads((folder/'design.json').read_text())
    m=Model(**obj['model'])
    assert m.sectors==4 and m.rails in [2,3] and m.pitch==22 and m.gap==4.8 and m.d==8 and m.base==3.5
    E=list(m.edges()); holes=obj['cuts']; start=m.periphery; end=m.end
    assert len(set(holes))==len(holes)==end
    assert set(obj['gate_order'])==set(holes) and len(obj['gate_order'])==len(holes)
    assert obj['cells'][0]==start and obj['cells'][-1]==end
    assert len(obj['cells'])==len(holes)+1
    for a,b,g in zip(obj['cells'],obj['cells'][1:],obj['gate_order']):
        assert set(E[g][:2])=={a,b}
    # For each required gate exhibit a set of bounded cells containing start
    # whose boundary contains exactly that one open gate.
    proofs={}
    for g in holes:
        S={start}
        for _ in range(end):
            for e in holes:
                u,v=E[e][:2]
                if e!=g and (u in S or v in S): S.update([u,v])
        assert end not in S
        crossing=[i for i in holes if (E[i][0] in S)!=(E[i][1] in S)]
        assert crossing==[g]
        proofs[str(g)]=sorted(S)
    # Independent parity check. At most one occurrence per gate suffices
    # when searching for parity solutions. Repetitions modulo two cancel.
    wanted=(1<<start)^(1<<end)
    vectors=[(1<<E[i][0])^(1<<E[i][1]) for i in holes]
    support=[]
    for x in range(1<<len(holes)):
        vector=0
        for j,v in enumerate(vectors):
            if x>>j&1: vector^=v
        if vector==wanted: support.append(x)
    assert support==[(1<<len(holes))-1]
    return dict(boundary_cells_by_gate=proofs,subsets_checked=1<<len(holes),
                minimum=len(holes),parity_supports=support)

if __name__=='__main__':
    res={name:cuts(Path(name)) for name in ('Relay','Switchback')}
    res.update(narrow=small_gaps(),motion=motion_lemmas())
    Path('exact.json').write_text(json.dumps(res,indent=2)+'\n')
    print(res)
