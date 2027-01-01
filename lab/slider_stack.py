"""Compile overlapping solution intervals into one ideal charged slider.

Examples in the paper use preset 3/4 and a unit entrance track.
All prices below are extra above the five-unit optimum. Use ratios or
decimals, for example --at 1/2. No files are created.
"""
from argparse import ArgumentParser
from bisect import bisect_left
from fractions import Fraction as Q
import json


def example():
    return [
        ('loop', '0', '1', [(0, 1), (1, 2), (0, 2)]),
        ('two points', '1/4', '3/4', [(0,), (1,)]),
        ('sphere', '1/2', '5/4', [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]),
        ('second loop', '1/2', '5/4', [(0, 1), (1, 2), (0, 2)]),
    ]


class Slider:
    """Each base has consecutive vertex IDs from zero, with zero on the spine."""
    def __init__(self, preset, requests):
        self.theta = Q(preset)
        if not 0 <= self.theta <= 1:
            raise ValueError('Preset must be between zero and one.')
        self.parts = {}
        marks = {Q(0), Q(1), self.theta}
        for name, start, stop, base in requests:
            a = self.theta - Q(start)/2
            b = self.theta - Q(stop)/2
            if name in self.parts or not 0 <= b < a <= self.theta:
                raise ValueError('Use unique names and 0 <= start < stop <= twice the preset.')
            faces = [tuple(f) for f in base]
            ids = set().union(*faces)
            if not ids or ids != set(range(len(ids))) or any(
                    not f or len(f) != len(set(f)) for f in faces):
                raise ValueError('Each base needs nonempty simplices on labels 0 through m-1.')
            self.parts[name] = b, a, faces, len(ids)
            marks.update((a, b))
        self.spine = sorted(marks)
        self.heights = list(self.spine)
        self.facets = [(i, i+1) for i in range(len(self.spine)-1)]
        self.ids = {}
        for name, (b, a, faces, size) in self.parts.items():
            left, right = self.spine.index(b), self.spine.index(a)
            first = len(self.heights)
            self.heights.extend([a]*(size-1))
            private = list(range(first, first+size-1))
            self.ids[name] = [right] + private
            for f in faces:
                side = tuple(self.ids[name][v] for v in f if v)
                if 0 in f:
                    self.facets.extend((i, i+1) + side for i in range(left, right))
                else:
                    self.facets.append((left,) + side)

    def active(self, extra):
        if Q(extra) < 0:
            raise ValueError('Extra travel cannot be negative.')
        level = self.theta - Q(extra)/2
        return [name for name, (b, a, _, _) in self.parts.items() if b < level <= a]

    def vertex(self, i):
        return tuple(Q(j == i) for j in range(len(self.heights)))

    def point(self, name, level, weights):
        """Lift old cone weights through the actual edge subdivision."""
        b, a, faces, size = self.parts[name]
        v = tuple(map(Q, weights))
        level = Q(level)
        support = {i for i, x in enumerate(v) if x}
        if (not b <= level <= a or len(v) != size or min(v) < 0 or
                sum(v) != 1 or not any(support.issubset(f) for f in faces)):
            raise ValueError('A valid base point and a level in its cone are required.')
        t = (level-b)/(a-b)
        u = [Q(0)] * len(self.heights)
        for i, x in zip(self.ids[name][1:], v[1:]):
            u[i] = t*x
        mass = 1-t+t*v[0]
        if mass:
            h = b + (a-b)*t*v[0]/mass
            hi = bisect_left(self.spine, h)
            if h == self.spine[hi]:
                u[hi] = mass
            else:
                lo = hi-1
                u[hi] = mass*(h-self.spine[lo])/(self.spine[hi]-self.spine[lo])
                u[lo] = mass-u[hi]
        return tuple(u)

    def project(self, name, u):
        """Apply the linear map B of one cone, before normalization."""
        b, a, _, _ = self.parts[name]
        private = self.ids[name][1:]
        total = sum(x * max(0, min(1, (h-b)/(a-b))) for x, h in zip(u, self.heights))
        other = tuple(u[i] for i in private)
        return (total-sum(other),) + other

    def mechanism(self, extra):
        return {'preset': str(self.theta), 'extra': str(Q(extra)),
                'active': self.active(extra), 'spine_vertices': len(self.spine),
                'reading_by_vertex': list(map(str, self.heights)),
                'base_vertices': self.ids, 'generating_simplices': self.facets}


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--at', default='1/2')
    parser.add_argument('--preset', default='3/4')
    parser.add_argument('--requests', help='JSON array of [name, start, stop, simplices] rows')
    args = parser.parse_args()
    rows = example() if args.requests is None else json.loads(args.requests, parse_float=Q)
    print(json.dumps(Slider(args.preset, rows).mechanism(args.at), indent=2))
