"""Independent geometric and graph audit of the four-slider puzzle."""
from fractions import Fraction
from itertools import product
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
