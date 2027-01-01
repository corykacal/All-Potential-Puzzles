"""Recover post heights from the first and last transitions in solution homology."""
from collections import Counter
from itertools import combinations, pairwise

if __package__:
    from .roof_gates import Rooms
else:
    from roof_gates import Rooms


def from_onsets(starts, death):
    """Construct a room instance from desired first appearances and top death."""
    starts = tuple(starts)
    if not starts or starts[0] != 0 or any(type(b) is not int for b in starts+(death,)):
        raise ValueError('Use integer extra budgets starting at zero')
    heights = (death-starts[-1],)+tuple(b-a for a, b in pairwise(starts))
    if heights != tuple(sorted(heights)):
        raise ValueError('These first appearances and final death are incompatible')
    return Rooms(heights)


def intervals(heights, radius=1):
    """Reduced degree, birth and death with finite-box multiplicities."""
    h = sorted(Rooms(tuple(heights)).heights)
    if type(radius) is not int or radius < 1:
        raise ValueError('Use a positive integer grid radius')
    bars = Counter()
    for i, price in enumerate(h):
        later = h[i+1:]
        for q in range(len(later)+1):
            copies = (2*radius)**(q+1)*(2*radius+1)**(len(later)-q)
            for axes in combinations(later, q):
                birth = sum(axes)
                bars[q, birth, birth+price] += copies
    return bars


def contraction_threshold(heights, b):
    """Largest supported price after adding an earlier axis."""
    h = sorted(heights)
    return max(x+sum(s) for i, x in enumerate(h) for q in range(len(h)-i)
               for s in combinations(h[i+1:], q) if sum(s) <= b)
