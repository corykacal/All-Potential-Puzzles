"""One point, three coordinates and global projection travel limits."""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, pairwise

if __package__:
    from .filtration import compile_board, parse, square, turns
else:
    from filtration import compile_board, parse, square, turns


@dataclass(frozen=True)
class Surface:
    n: int
    groups: tuple

    def __post_init__(self):
        if self.n < 1 or not self.groups or any(
                i not in range(self.n) for group in self.groups for i in group):
            raise ValueError('Use at least one stage and slot with valid indices')

    @property
    def slopes(self):
        return tuple(3*j for j in range(1, len(self.groups)+1))

    @property
    def width(self):
        return 2*sum(self.slopes)

    @property
    def height(self):
        return 3+2*len(self.groups)

    @property
    def threshold(self):
        return F(1, self.n+1)

    def limits(self, allowances):
        if len(allowances) != len(self.groups):
            raise ValueError('Each slot needs a bound')
        n, slopes = self.n, self.slopes
        x = n*(self.width+4)-4
        tilt = tuple(x-n*self.width+n*(3*s+2*sum(abs(k-s) for k in slopes))+2*b
                     for s, b in zip(slopes, allowances))
        return (x, 2, n*self.height)+tilt

    def signed_readings(self, point):
        x, y, z = point
        return (x, y, z)+tuple(x-s*z for s in self.slopes)

    def bill(self, path):
        out = [0]*(len(self.groups)+3)
        for p, q in pairwise(map(self.signed_readings, path)):
            for i, (a, b) in enumerate(zip(p, q)):
                out[i] += abs(b-a)
        return tuple(out)

    def canonical(self, shares):
        """Unnormalized inputs are allowed for failure tests."""
        if len(shares) != self.n or any(not 0 <= u <= 1 for u in shares):
            raise ValueError('One setting in the unit interval per stage')
        path = [(0, 0, 0)]
        for i, u in enumerate(map(F, shares)):
            x, z = i*self.width, i*self.height
            path.extend(((x+1-u, u, z), (x+1-u, u, z+1), (x, u, z+1)))
            z += 1
            for s, group in zip(self.slopes, self.groups):
                a = min(1, u/self.threshold) if i in group else 0
                for t in sorted({a, 2-a, 2}):
                    path.append((x+s*t+min(a, t, 2-t), u, z+t))
                x, z = x+2*s, z+2
            path.extend(((x+1-u, u, z), (x+1-u, u, z+1),
                         (x, 0, z+1), (x, 0, z+2)))
        return path

    def panels(self):
        """The surface is a union of convex hulls, including the connectors."""
        for i in range(self.n):
            for end in (False, True):
                x = (i+end)*self.width
                z = i*self.height+end*(self.height-2)
                for h in (z, z+1):
                    yield ((x, 0, h), (x+1, 0, h), (x, 1, h))
                yield ((x+1, 0, z), (x, 1, z), (x, 1, z+1), (x+1, 0, z+1))
            yield ((x, 0, z+1), (x, 0, z+2))

            x, z = i*self.width, i*self.height+1
            for s, group in zip(self.slopes, self.groups):
                a, b = (x, 0, z), (x+2*s, 0, z+2)
                c, d = (x, 1, z), (x+2*s, 1, z+2)
                if i in group:
                    peak = (x+s+1, self.threshold, z+1)
                    top = (x+s+1, 1, z+1)
                    yield (a, b, peak)
                    yield (a, peak, top, c)
                    yield (peak, b, d, top)
                else:
                    yield (a, b, d, c)
                x, z = x+2*s, z+2


def trim(weights):
    if not weights or min(weights) < 0 or sum(weights) != 1:
        raise ValueError('Use exact simplex weights')
    delta = F(1, len(weights)+1)
    cleaned = [max(0, x-delta) for x in weights]
    return tuple(x/sum(cleaned) for x in cleaned)


def diagram(data):
    """From a finite simplicial diagram to a single surface and a budget per grade."""
    if not any(faces for _, faces in data['levels']):
        levels, _ = parse(data, allow_empty=True)
        model = Surface(1, ((0,),))
        return model, {g: model.limits([0]) for g in levels}
    board = compile_board(data)
    grades = [x['grade'] for x in board['controls']]
    n = len(grades)
    allowed = set(board['allowed_pairs'])
    excluded = [pair for pair in combinations(range(n), 2) if pair not in allowed]
    tests = []
    for j, column in enumerate(zip(*grades)):
        for value in sorted(set(column)):
            indices = tuple(i for i, x in enumerate(column) if x >= value)
            tests.append((j, value, indices))
    surface = Surface(n, tuple(excluded+[ids for _, _, ids in tests]))
    bounds = {}
    for raw, _ in data['levels']:
        caps = [1]*len(excluded)+[len(ids) if raw[j] >= value else 0 for j, value, ids in tests]
        bounds[tuple(raw)] = surface.limits(caps)
    return surface, bounds


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--example', choices=['sphere', 'square', 'degree'], default='sphere')
    parser.add_argument('--stages', type=int, default=5)
    args = parser.parse_args()
    if args.example == 'sphere':
        n = args.stages
        if n < 2:
            parser.error('For spheres use at least two stages')
        model = Surface(n, (tuple(range(n)),))
        print('sphere dimension', n-2)
        print('limits for sphere', *model.limits([n-1]))
        print('limits for filled simplex', *model.limits([n]))
    else:
        model, levels = diagram(square() if args.example == 'square' else turns('++'))
        print('number of grades', len(levels))
    print('stages', model.n, 'meters', len(model.groups)+3,
          'panels and connectors', sum(1 for _ in model.panels()))
