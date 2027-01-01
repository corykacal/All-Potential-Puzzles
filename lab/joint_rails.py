"""Classify and realize compatible rail prices on one box mechanism with many meters."""
from fractions import Fraction as Q
from functools import lru_cache

if __package__:
    from .rail_range import construct, infer
else:
    from rail_range import construct, infer


def joint(k, measure, positive=True):
    """Query each word once. Return the joint region, or reject inconsistent bills."""
    @lru_cache(None)
    def sample(w):
        row = tuple(measure(w))
        if w != (0,) and len(row) != len(sample((0,))):
            raise ValueError("Meter count changed during the trial")
        return row

    m = len(sample((0,)))
    if m == 0:
        raise ValueError("Supply at least one meter")
    limits = [infer(k, lambda w: sample(w)[j], positive) for j in range(m)]
    sample.cache_clear()
    return JointRange(limits)


class JointRange:
    """An open product of scalar intervals with optional two opposite corners,
    or a single point. A singleton is recorded by equal ends and both flags.
    """
    def __init__(self, limits):
        self.limits = limits
        self.low = tuple(s.low for s in limits)
        self.high = tuple(s.high for s in limits)
        self.interior = all(x < y for x, y in zip(self.low, self.high))
        if self.interior:
            middle = tuple((x+y)/2 for x, y in zip(self.low, self.high))
            self._weights(middle)
        elif self.low != self.high:
            raise ValueError("A forced price cannot share a device with a variable price")
        self.left = all(s.left for s in limits) and self._compatible(self.low)
        self.right = all(s.right for s in limits) and self._compatible(self.high)
        if not self.interior and not self.left:
            raise ValueError("Incompatible forced prices")

    def __contains__(self, point):
        point = tuple(point)
        return ((self.left and point == self.low) or (self.right and point == self.high)
                or (len(point) == len(self.limits)
                    and all(a < v < b for a, v, b in zip(self.low, point, self.high))))

    def _weights(self, point):
        tables = [s.bands(p, largest=True) for s, p in zip(self.limits, point, strict=True)]
        if any(d.keys() != tables[0].keys() for d in tables[1:]):
            raise ValueError("No common support for these prices")
        return {node: tuple(d[node] for d in tables) for node in sorted(tables[0])}

    def _compatible(self, point):
        try:
            self._weights(point)
        except ValueError:
            return False
        return True

    def realize(self, point):
        """Return a single list of boxes plus one positive price row per meter."""
        point = tuple(map(Q, point))
        if point not in self:
            raise ValueError("Prices are outside the joint region")
        weights = self._weights(point)
        k = self.limits[0].k
        m = len(self.limits)
        eps = min(min(v)/sum(v) for v in weights.values())/2
        factor = eps/(1+m*eps)
        prices = [[] for _ in range(m)]
        boxes = [[] for _ in range(k)]
        for j in range(m):
            parts = {node: v[j]-factor*sum(v) for node, v in weights.items()}
            bank = construct(k, parts, self.limits[0].positive)
            for box, intervals in zip(boxes, bank):
                box.extend(intervals)
            for i, row in enumerate(prices):
                row.extend([eps+int(i == j)]*len(bank[0]))
        return boxes, prices
