"""One vertical travel limit, with a continuous cube of explicit solution paths."""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, pairwise

HALF = F(1, 2)


def variation(path):
    return sum(abs(q[2]-p[2]) for p, q in pairwise(path))


@dataclass(frozen=True)
class Rooms:
    heights: tuple

    def __post_init__(self):
        if not self.heights or any(type(h) is not int or h < 1 for h in self.heights):
            raise ValueError('Use at least one post and positive integer heights')

    @property
    def depth(self):
        return 12*(2+sum(self.heights))

    @property
    def baseline(self):
        return 2*self.depth*len(self.heights)

    def boxes(self, *, housing=False):
        """Closed center cells, or the housing for the box with half-width 1/8."""
        r = F(1, 8) if housing else 0
        d = self.depth
        for i, h in enumerate(self.heights):
            def cell(a, b, c, e, lo, hi):
                return (10*i+a-r, c-r, lo-r), (10*i+b+r, e+r, hi+r)

            for a, b in [(-4, -1), (1, 4)]:
                yield cell(a, b, -4, 4, 0, h)
                yield cell(-1, 1, a, b, 0, h)
            yield cell(-4, 4, -4, 4, h, h+1)
            for x in (-3, 3):
                yield cell(x-HALF, x+HALF, -HALF, HALF, -d, 0)
            if i:
                yield cell(-7-HALF, -3+HALF, -HALF, HALF, -d-1, -d)

    def faces(self, cap):
        """Direction sets of translated unit cells. None exist below baseline."""
        if cap > self.baseline+2*(1+sum(self.heights)):
            raise ValueError('Outside the proved budget range')
        for k in range(len(self.heights)+1):
            for s in combinations(range(len(self.heights)), k):
                if self.baseline+2*sum(self.heights[i] for i in s) <= cap:
                    yield s

    def path(self, parameters):
        """Trace the cube of switches from the lower to the upper side of each post."""
        if len(parameters) != len(self.heights) or any(not 0 <= t <= 1 for t in parameters):
            raise ValueError('Use one point of the unit interval per post')
        out = []
        for i, (t, h) in enumerate(zip(map(F, parameters), self.heights)):
            x = 10*i
            y = max(-1, min(1, 4*t-2))
            z = h*min(1, 4*t, 4*(1-t))
            out.extend(((x-3, 0, -self.depth), (x-3, 0, z), (x-3, y, z),
                        (x+3, y, z), (x+3, 0, z), (x+3, 0, -self.depth)))
        return out


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('heights', nargs='+', type=int)
    p.add_argument('--cap', required=True, type=F)
    p.add_argument('--sample', type=F, nargs='+')
    args = p.parse_args()
    model = Rooms(tuple(args.heights))
    print('boxes', sum(1 for _ in model.boxes()), 'baseline', model.baseline)
    print('grid directions (from zero)', list(model.faces(args.cap)))
    if args.sample:
        cost = variation(model.path(args.sample))
        print('sample travel', cost, 'legal' if cost <= args.cap else 'above cap')
