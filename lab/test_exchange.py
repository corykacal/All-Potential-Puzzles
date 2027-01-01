"""Read the three Exchange configurations back from their contact profiles."""
from collections import defaultdict, deque
from itertools import permutations
import unittest

if __package__:
    from . import exchange
    from .test_triangle_selector import tip_solid,pad_solid,overlap
else:
    import exchange
    from test_triangle_selector import tip_solid,pad_solid,overlap


def available(model, height):
    """Which settled bar positions admit at least one corner on every plate?"""
    # Each bit of "states" is one of 2^15 assignments of the uncoupled bars.
    rows=[k for k in range(1,model["bar_count"]+1) if k not in model["coupled_rows"]]
    states=(1<<(1<<len(rows)))-1
    all_states=states
    high={}
    for j,r in enumerate(rows):
        block=1<<j
        # Repeated runs of 0 then 1 across all the physical words.
        high[r]=((all_states//((1<<(2*block))-1)) * (((1<<block)-1)<<block))
    for plate in model["selectors"]:
        admitted=0
        pads=[p for p in model["pads"] if p["plate"]==plate["plate"]]
        for seat in plate["translation_hull"]:
            clear=all_states
            for tip in plate["tips"]:
                solid=tip_solid(tip,[seat])
                for pad in pads:
                    row=pad["bar"]
                    tests=[(0,all_states^high[row]),(24,high[row])] if row in high else [(height,all_states)]
                    for q,pattern in tests:
                        if overlap(solid,pad_solid(pad,[q]))>0:
                            clear &= ~pattern
            admitted |= clear
        states &= admitted
    groups=defaultdict(set)
    while states:
        low=states & -states
        word=low.bit_length()-1
        groups[word & 63].add(word>>6)
        states-=low
    return groups


def distances(vertices,start):
    todo=deque([start])
    d={start:0}
    while todo:
        u=todo.popleft()
        for j in range(6):
            v=u^(1<<j)
            if v in vertices and v not in d:
                todo.append(v)
                d[v]=d[u]+1
    return d


class ExchangeTests(unittest.TestCase):
    def test_geometry_fibers_and_counts(self):
        model=exchange.layout()
        self.assertEqual((model["bar_count"],len(model["selectors"])),(17,21))
        common=None
        for mode,n,want in [("bridge",23,36),("shell",62,648),("open",63,684)]:
            groups=available(model,exchange.MODES[mode])
            self.assertEqual(len(groups),n)
            self.assertEqual(set(groups),{v for v in range(64) if exchange.allowed(v,mode)})
            # Hidden bar settings at each visible face are connected by single flips.
            for v,fiber in groups.items():
                seen={next(iter(fiber))}
                queue=list(seen)
                for a in queue:
                    for bit in range(9):
                        b=a^(1<<bit)
                        if b in fiber and b not in seen:
                            seen.add(b)
                            queue.append(b)
                self.assertEqual(seen,fiber)
                for k in range(6):
                    other=v^(1<<k)
                    if other in groups:
                        self.assertTrue(fiber & groups[other])
            # Compare distances on all pairs of previously available states.
            current={(v,w):d for v in groups for w,d in distances(groups,v).items()}
            if common is not None:
                self.assertTrue(common.items()<=current.items())
            common=current
            # Six compulsory flips. Test all orders without using the route solver.
            count=0
            for permutation in permutations(range(1,7)):
                v=7
                for i in permutation:
                    v ^= 1<<(i-1)
                    if v not in groups:
                        break
                else:
                    count+=1
                    p=exchange.lift(mode,permutation)
                    self.assertEqual((p["score"],p["final_visible"]),(6,56))
            self.assertEqual(count,want)
            self.assertEqual(count,exchange.audit(mode)["shortest"])

    def test_continuous_demonstrations(self):
        model=exchange.layout()
        for mode,order in exchange.DEMOS.items():
            program=exchange.lift(mode,order)
            pos=list(program["initial_mm"])
            xy=list(program["initial_xy"])
            for event in program["moves"]:
                oldpos,oldxy=pos[:],xy[:]
                if "bar" in event:
                    self.assertNotIn(event["bar"],(7,8))
                    pos[event["bar"]-1]=event["height"]
                else:
                    xy[event["plate"]-1]=event["xy"]
                for plate in model["selectors"]:
                    c=plate["plate"]
                    # Only the moved body can create a new collision.
                    for pad in model["pads"]:
                        if pad["plate"]!=c or not (c==event.get("plate") or pad["bar"]==event.get("bar")):
                            continue
                        i=pad["bar"]-1
                        mask=pad_solid(pad,[oldpos[i],pos[i]])
                        for tip in plate["tips"]:
                            self.assertLessEqual(overlap(tip_solid(tip,[oldxy[c-1],xy[c-1]]),mask),0)
            self.assertEqual(pos[:6],[0,0,0,24,24,24])

    def test_invalid_transition(self):
        with self.assertRaises(ValueError):
            exchange.lift("bridge",[4])
        with self.assertRaises(ValueError):
            exchange.lift("shell",[4,5,6])


if __name__=="__main__":
    unittest.main()
