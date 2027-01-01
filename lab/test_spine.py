"""Independent word and reversible route checks for the minimum-copy compiler."""
import unittest
from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random

if __package__:
    from .spine import synthesize, EXAMPLE
else:
    from spine import synthesize, EXAMPLE


def source_records(g):
    todo = [(g["start"], (), (g["start"],), 0)]
    while todo:
        u,word,nodes,price = todo.pop()
        if u == g["goal"]:
            yield word,nodes,price
            continue
        # A finite successful family cannot repeat a (vertex, spent) pair.
        # A dead branch may still spin forever on a free loop.
        if len(nodes) >= g["vertices"]*(g["budget"]+1):
            continue
        for i,(a,b,w) in enumerate(g["edges"]):
            if a == u and price+w <= g["budget"]:
                todo.append((b,word+(i,),nodes+(b,),price+w))


def shortest(words):
    @lru_cache(None)
    def rec(suffixes):
        if not suffixes:
            return 0
        def advance(x):
            rest = (s[1:] if s[0] == x else s for s in suffixes)
            return frozenset(r for r in rest if r)
        return 1 + min(rec(advance(x)) for x in {w[0] for w in suffixes})
    return rec(frozenset(words))


def physical_records(g, board):
    """Try both directions, including turns and duplicate labels, without pruning by rank."""
    adj = [[] for _ in board["stations"]]
    for r in board["rows"]:
        a,b,i = r["start"],r["end"],r["source_arc"]
        assert list(g["edges"][i][:2]) == [board["stations"][a],board["stations"][b]]
        adj[a].append((b,r["price"],i))
        adj[b].append((a,r["price"],-1-i))
    # Independent Bellman relaxation on the undirected physical board.
    # Prune only prefixes which cannot finish even with the cheapest walk.
    lower = [board["cap"]+1]*len(adj)
    lower[board["goal"]] = 0
    for _ in range(len(adj)-1):
        lower = [min([lower[u]]+[w+lower[v] for v,w,_ in arcs]) for u,arcs in enumerate(adj)]
    todo = [(board["start"],(),0)]
    while todo:
        u,word,c = todo.pop()
        if u == board["goal"]:
            yield word,c-board["offset"]
            continue
        for v,w,i in adj[u]:
            if c+w+lower[v] <= board["cap"]:
                todo.append((v,word+(i,),c+w))


class SpineTests(unittest.TestCase):
    def check_one(self,g):
        records=list(source_records(g))
        if not records:
            with self.assertRaisesRegex(ValueError,"No successful"):
                synthesize(g)
            return
        board=synthesize(g)
        self.assertEqual(len(board["stations"]), shortest(r[1] for r in records))
        self.assertEqual(Counter((w,c) for w,_,c in records),Counter(physical_records(g,board)))

    def test_opposite_orders(self):
        self.check_one(EXAMPLE)
        board=synthesize(EXAMPLE)
        self.assertEqual(board["stations"],[0,1,2,1,3])
        self.assertEqual((board["offset"],board["cap"]),(8,11))

    def test_parallel_arcs_free_edges_and_return_to_start(self):
        self.check_one(dict(vertices=3,start=0,goal=2,budget=3,
            edges=[(0,1,0),(0,1,1),(0,1,1),(1,0,2),(1,2,0),(2,0,0)]))
        self.check_one(dict(vertices=3,start=0,goal=2,budget=0,
            edges=[(0,1,0),(1,2,0),(1,0,1)]))

    def test_small_weighted(self):
        rng=Random(817)
        for _ in range(250):
            g=dict(vertices=3,start=0,goal=2,budget=rng.randrange(5),
                   edges=[(i,j,rng.randint(1,3)) for i in range(2) for j in range(3)
                          if rng.randrange(4)])
            self.check_one(g)

    def test_boundaries(self):
        with self.assertRaisesRegex(ValueError,"zero-cost cycle"):
            synthesize(dict(EXAMPLE, edges=[(0,1,1),(1,2,0),(2,1,0),(2,3,2)]))
        with self.assertRaisesRegex(RuntimeError,"No optimum"):
            synthesize(EXAMPLE, limit=2)
        with self.assertRaises(ValueError):
            synthesize(dict(EXAMPLE, edges=[[0,3,-1]]))
        self.check_one(dict(EXAMPLE,edges=[(0,3,2),(0,1,3),(1,1,0),(1,3,1)]))

    def test_exhaustive_four_stations(self):
        hist=Counter()
        pairs=list(product(range(3),range(4)))
        for bits in range(1<<len(pairs)):
            g=dict(vertices=4,start=0,goal=3,budget=5,
                   edges=[(a,b,1) for i,(a,b) in enumerate(pairs) if bits>>i&1])
            try:
                n=len(synthesize(g)["stations"])
            except ValueError as err:
                self.assertIn("No successful",str(err))
                n=0
            hist[n]+=1
        self.assertEqual(hist[0],1024)
        self.assertEqual([hist[n] for n in range(2,15)],
                         [352,88,20,56,664,324,380,408,378,204,126,56,16])


if __name__ == "__main__":
    unittest.main()
