"""Independent checks for the effect of an upper occupancy limit on Exchange."""
from math import comb
import unittest


def bounded_words(h):
    """All walk counts from a to b in a+b steps, by the interval adjacency rule."""
    for a in range(1,h+1):
        row=[int(t==a) for t in range(h+2)]
        for step in range(1,a+h+1):
            row=[0]+[row[t-1]+row[t+1] for t in range(1,h+1)]+[0]
            if step>a:
                yield a,step-a,row[step-a]


def completions(vertices):
    """Propagate over the six-dimensional cube, toggling every digit just once."""
    counts={7:1}
    for _ in range(6):
        nxt={}
        for u,n in counts.items():
            for bit in (1,2,4,8,16,32):
                if not ((u^7)&bit) and (v:=u^bit) in vertices:
                    nxt[v]=nxt.get(v,0)+n
        counts=nxt
    return counts.get(56,0)


class CapacityTests(unittest.TestCase):
    def test_interleavings(self):
        total=0
        for h in range(2,61):
            for a,b,count in bounded_words(h):
                self.assertEqual(count,comb(a+b,a)-comb(a+b,h+1)-1)
                total+=1
        self.assertEqual(total,73809)

    def test_three_against_three(self):
        # Fixed endpoint triples imply all edges internal to each group.
        # Only the nine possible edges between the two groups are variable.
        required={v:sum(1<<(3*i+j) for i in range(3) for j in range(3)
                        if v&(1<<i) and v&(8<<j)) for v in range(1,64)}
        winners={h:[] for h in range(3,7)}
        for graph in range(1,512):
            full={v for v,need in required.items() if not need & ~graph}
            sparse={v for v in full if v<=7 or v&7==0 or v.bit_count()==2}
            low=completions(sparse)
            self.assertEqual(low,4*graph.bit_count())
            for h,target in [(3,4),(4,13),(5,18),(6,19)]:
                high=completions({v for v in full if v.bit_count()<=h})
                self.assertLessEqual(high,low*target)
                if high==low*target:
                    winners[h].append(graph)
        self.assertEqual(winners,{h:[511] for h in range(3,7)})

    def test_saturation(self):
        for h in range(2,21):
            ceiling=comb(2*h,h)//(h+1)-1
            sizes=range(2,2*h+1)
            w={tuple(sorted((a,b))):n for a,b,n in bounded_words(h)}
            for size in sizes:
                best=max(n for pair,n in w.items() if sum(pair)<=size)
                self.assertEqual(best==ceiling,size>=2*h-2)
                self.assertEqual(best,comb(size,size//2)-comb(size,h+1)-1)


if __name__=="__main__":
    unittest.main()
