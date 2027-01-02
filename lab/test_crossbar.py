"""Independent geometric and graph audit of the four-slider puzzle."""
from fractions import Fraction
from itertools import product
from random import Random
import unittest

if __package__:
    from .crossbar import DEMO, layout, solve
else:
    from crossbar import DEMO, layout, solve


class CrossbarTests(unittest.TestCase):
    def test_geometry(self):
        fields = layout(DEMO)["fields"]
        legal = set()
        for v in product(range(5),repeat=4):
            # Recompute from global coordinates, including unintended cross contacts.
            lower = [(x+v[f["row"]], y) for f in fields for x,y in f["lower_studs"]]
            upper = [(f["upper_probe"][0], f["upper_probe"][1]+v[2+f["column"]]) for f in fields]
            if set(lower).isdisjoint(upper):
                legal.add(v)
        self.assertEqual(len(legal),139)
        adj = {v:[w for w in legal if sum(abs(a-b) for a,b in zip(v,w))==1] for v in legal}
        self.assertEqual(sum(map(len,adj.values())),356)
        far = []
        for s in legal:
            dist, todo = {s:0}, [s]
            for u in todo:
                for v in adj[u]:
                    if v not in dist:
                        dist[v]=dist[u]+1
                        todo.append(v)
            self.assertEqual(len(dist),139)
            far.extend((s,w,d) for w,d in dist.items() if s<w and d>=78)
        self.assertEqual(far,[(tuple(DEMO["start"]),tuple(DEMO["goal"]),78)])

    def test_deletions(self):
        for i,(d,ways) in enumerate([(78,1),(8,16),(10,3),(6,15),(10,4)]):
            board = dict(DEMO,crossings=[v for j,v in enumerate(DEMO["crossings"]) if j!=i-1])
            ans=solve(board)
            self.assertEqual((ans["distance"],ans["grid_paths"]),(str(d),ways))
            self.assertEqual(len(ans["path"]),d+1)

    def test_continuous_travel(self):
        for width in [Fraction(2,3), Fraction(3,4), Fraction(4,5)]:
            ans=solve(DEMO,width)
            q=ans["ticks_per_unit"]
            p=width.numerator
            self.assertEqual(Fraction(ans["distance"]),8+70*width)
            path=ans["path"]
            self.assertEqual(list(path[0]),[q*i for i in DEMO["start"]])
            self.assertEqual(list(path[-1]),[q*i for i in DEMO["goal"]])
            length=0
            for a,b in zip(path,path[1:]):
                self.assertEqual(sum(x!=y for x,y in zip(a,b)),1)
                length+=sum(abs(x-y) for x,y in zip(a,b))
                for r,c,forbidden in DEMO["crossings"]:
                    for i,j in forbidden:
                        # A whole axis-aligned segment must miss each forbidden interior.
                        def gap(axis,t):
                            return max(0,min(a[axis],b[axis])-t*q,t*q-max(a[axis],b[axis]))
                        self.assertGreaterEqual(max(gap(r,i),gap(2+c,j)),p)
            self.assertEqual(length, q*(8+70*width))

    def test_wheels(self):
        """Lines and circles mixed: whole steps keep the components and the Euler number."""
        rng = Random(1)
        def compare(axes, patterns, radius):
            # Eight ticks per step. Even ticks carry every contact, odd ticks lie between.
            size = [8*n if ring else 8*n-7 for n,ring in axes]
            def far(v, ticks):
                for p in patterns:
                    gaps = [(abs(v[a]-8*q),a) for a,q in p.items()]
                    if all(min(d,size[a]-d if axes[a][1] else d)<ticks for d,a in gaps):
                        return False
                return True
            def parts(points, step):
                part = {}
                for s in points:
                    if s in part:
                        continue
                    part[s], todo = s, [s]
                    for v in todo:
                        for a,(_,ring) in enumerate(axes):
                            for x in (v[a]-step,v[a]+step):
                                w = v[:a]+(x%size[a] if ring else x,)+v[a+1:]
                                if w in points and w not in part:
                                    part[w] = s
                                    todo.append(w)
                return part
            free = {v for v in product(*map(range,size)) if far(v,radius)}
            whole = {v for v in product(*(range(0,s,8) for s in size)) if far(v,1)}
            fine, coarse = parts(free,1), parts(whole,8)
            pairs = {(fine[v],coarse[v]) for v in whole}
            same = len(pairs)==len(set(fine.values()))==len(set(coarse.values()))
            cubes = 0
            for v in product(*(range(0,s,4) for s in size)):
                ends = [(x,) if x%8==0 else (x-4,(x+4)%size[a]) for a,x in enumerate(v)]
                if all(w in whole for w in product(*ends)):
                    cubes += (-1)**sum(x%8!=0 for x in v)
            return same, sum((-1)**sum(x%2 for x in v) for v in free)==cubes
        for axes in ([(2,True),(3,False)],[(5,True),(4,True)],[(2,True),(3,True),(3,False)]):
            loose = 0
            for _ in range(25):
                patterns = [{a:rng.randrange(axes[a][0]) for a in rng.sample(range(len(axes)),2)}
                            for _ in range(rng.randint(2,9))]
                self.assertEqual(compare(axes,patterns,6),(True,True),(axes,patterns))
                loose += compare(axes,patterns,4)!=(True,True)
            self.assertGreater(loose,0)  # A radius of half a step is not enough.

    def test_boundaries(self):
        for width in ("1/2","1","2"):
            with self.assertRaises(ValueError):
                solve(DEMO,width)
        with self.assertRaises(ValueError):
            solve(DEMO,limit=20)
        with self.assertRaises(ValueError):
            solve(dict(DEMO,start=[0]*4))
        locked=dict(sizes=[2,2],rows=1,start=[0,0],goal=[1,1],
                    crossings=[[0,0,[[0,1],[1,0]]]])
        self.assertIsNone(solve(locked,"3/4")["distance"])


if __name__=="__main__":
    unittest.main()
