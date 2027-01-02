"""Flat clasp + planar census tests."""
import sys
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__file__), '..', '..', 'lab', 'apart'))
from first_moves import *
def clasp(labels):
    """p comes from below at (0..,-4), q from above. labels subset of {'p>x','q>x','p>y','q>y'}:
    'p>x' : p pushes q in +x ; 'q>x': q pushes p in +x ..."""
    p={(x,-2) for x in range(-2,5)}|{(-2,y) for y in (-1,0)}|{(4,y) for y in (-1,0,1)}|{(3,1),(2,1)} if 'q>y' in labels else {(x,-2) for x in range(-2,5)}|{(-2,y) for y in (-1,0)}|{(4,y) for y in (-1,0,1)}
    p|={(0,-3)}
    q={(0,y) for y in range(0,4)}|{(1,0),(2,0)}
    if 'p>x' in labels: p.add((-1,0))
    if 'q>x' in labels: p.add((3,0))
    if 'p>y' in labels: p.add((0,-1))
    return [p,q]
for k in range(16):
    L=[l for i,l in enumerate(('p>x','q>x','p>y','q>y')) if k>>i&1]
    P=clasp(L)
    assert owners(P) and all(connected(s) for s in P)
    want=[set(),set()]
    if 'p>x' in L: want[0].add((0,1))
    if 'q>x' in L: want[0].add((1,0))
    if 'p>y' in L: want[1].add((0,1))
    if 'q>y' in L: want[1].add((1,0))
    assert arrows(P)==want,(L,arrows(P))
print('clasp ok')
