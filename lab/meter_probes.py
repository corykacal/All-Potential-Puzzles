"""Recover a two-meter frontier from exact optimal bill readings alone."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from itertools import pairwise
import json


def recover(oracle, max_depth=None):
    """Return active bill pairs in order of increasing first-meter weight.

    The oracle returns the minimum of t*A + (1-t)*B for 0 <= t <= 1.
    Termination is guaranteed on a finite piecewise-linear frontier with
    exact rational arithmetic. A depth limit stops an uncertified run.
    """
    @lru_cache(None)
    def read(t):
        return Q(oracle(t))

    pending = [(Q(0), Q(1))]
    slopes = {}
    depth = 0
    while pending:
        if max_depth is not None and depth > max_depth:
            raise ValueError("The bill frontier is still uncertified at this depth")
        later = []
        for a, b in pending:
            mid = (a+b)/2
            fa, fb, fm = read(a), read(b), read(mid)
            if 2*fm < fa+fb:
                raise ValueError("Readings violate concavity")
            if 2*fm == fa+fb:
                slope = (fb-fa)/(b-a)
                slopes[slope] = fa-a*slope
            else:
                later.extend([(a, mid), (mid, b)])
        lines = sorted(slopes.items(), reverse=True)
        if lines and lines[0][1] == read(Q(0)) and sum(lines[-1]) == read(Q(1)):
            # Adjacent true affine pieces meet in sorted order. Missing pieces
            # can only lower their envelope. Test the envelope's vertices.
            ends = [Q(0)]
            for (m, c), (n, d) in pairwise(lines):
                t = (d-c)/(m-n)
                if not ends[-1] < t < 1:
                    raise ValueError("Incompatible supporting lines")
                if read(t) != m*t+c:
                    break
                ends.append(t)
            else:
                return tuple((m+c, c) for m, c in lines)
        pending = later
        depth += 1
    raise ValueError("Incompatible bill data")


def hidden_corner(r, t):
    """Unit rail, triangular slot and positive slider prices (r+1,2), (1,2)."""
    return min(5+2*r*t, 7)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("r", type=Q, nargs="?", default=Q(32))
    args = cli.parse_args()
    if args.r <= 1:
        cli.error("Use a rate above one for a genuine corner")
    probes = {}

    def trial(t):
        probes[t] = hidden_corner(args.r, t)
        return probes[t]

    frontier = recover(trial)
    print(json.dumps(dict(queries=len(probes), bills=frontier), default=str))
