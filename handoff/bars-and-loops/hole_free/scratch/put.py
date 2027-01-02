import pickle,sys
sys.path.insert(0,'/home/user/swarm/hole_free/scratch')
from glue import *
def rows(T,f):
    s=size(T);return tuple(''.join('o' if (a,b) in T[f] else '#' for b in range(s[f[1]])) for a in range(s[f[0]]))
b=pickle.load(open('/home/user/swarm/hole_free/scratch/best0.pkl','rb'))
k=[t for t in b if t[0]==3 and len(t[1])==4 and t[2]==(2,)*6][0]
K4=[rows(b[k][2],f) for f in ((0,1),(0,2),(1,2))]
th=pickle.load(open('/home/user/swarm/hole_free/scratch/thetas.pkl','rb'))
TH=[rows(dict(min(th,key=lambda q:th[q][0][0]*th[q][0][1]*th[q][0][2])),f) for f in ((0,1),(0,2),(1,2))]
def lit(c,ind):
    out=[]
    for f in c:
        out.append('('+(',\n'+' '*(ind+1)).join(', '.join('"%s"'%r for r in f[i:i+4]) for i in range(0,len(f),4))+')')
    return '('+(',\n'+' '*ind).join(out)+')'
p='/home/user/swarm/hole_free/lab/test_hole_free_small.py';s=open(p).read()
a=s.index('    def test_two_loops_from_three_corridor_mazes');e=s.index('@unittest.skipUnless')
cells=lambda c:tuple(sum(r.count('o') for r in f) for f in c)
s=s[:a]+'''    def test_two_loops_from_three_corridor_mazes(self):
        cube = %s
        *single, large = self.corridors(cube, %s)
        self.assertEqual(([len(s) for s in single], len(large)), ([1]*6, 93))
        self.assertEqual(core_graph(large)[0], 2)
        self.assertEqual(loops(large), 2)

    def test_k4_from_three_corridor_mazes(self):
        cube = %s
        *single, large = self.corridors(cube, %s)
        self.assertEqual(([len(s) for s in single], len(large)), ([1]*14, 192))
        self.assertEqual(core_graph(large),
                         (4, {e: 1 for e in combinations(range(4), 2)}))


'''%(lit(TH,16),cells(TH),lit(K4,16),cells(K4))+s[e:]
open(p,'w').write(s)
p='/home/user/swarm/hole_free/research/hole_free_small.md';s=open(p).read()
old='''Gluing it to a turned copy of itself gives three corridor faces with $8\\times9$, $8\\times9$ and $9\\times9$ cells and three routes between two places. The drawings are in the [checker](../lab/test_hole_free_small.py). Whether every finite graph has corridor-only faces is open.'''
assert s.count(old)==1
w=max(len(f) for f in K4)
pic='\n'.join('   '.join((f[i] if i<len(f) else ' '*len(f[0])) for f in K4).rstrip() for i in range(w))
new='''Turned copies of this ring can be glued together. Two copies give three corridor faces in a $7\\times9\\times9$ box with three routes between two places. **Three copies give the complete graph $K_4$.** Its box has $13\\times11\\times13$ positions.

~~~
x down, y right   x down, z right   y down, z right
'''+'\n'.join('   '.join((f[i] if i<len(f) else '').ljust(15) for f in K4).rstrip() for i in range(w))+'''
~~~

One part has 192 legal positions. Remove its dead ends and it is $K_4$ with subdivided edges. Fourteen more positions are isolated. The third copy starts and ends on two routes that meet at a branch place, and it passes that place without touching it. We do not claim that the box is the smallest, and we do not know whether every finite graph has corridor-only faces.'''
s=s.replace(old,new)
open(p,'w').write(s)
